package pku;

import pascal.taie.World;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.BinaryExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.language.classes.JMethod;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.exp.ConditionExp;
import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.Map;
import java.util.ArrayList;
import java.util.List;

public class InterSignAnalysis {
	private static final boolean[][] T_LT = {
    	{true,  true,  true },
    	{false, false, true },
 	   	{false, false, true },
	};
	private static final boolean[][] T_LE = {
    	{true,  true,  true },
    	{false, true,  true },
   		{false, false, true },
	};
	private static final boolean[][] T_EQ = {
        {true,  false, false},
    	{false, true,  false},
  		{false, false, true },
	};
    private static final boolean[][] T_NE = {
        {true,  true, true},
        {true, false,  true},
        {true, true, true },
    };
    private static boolean[][] transpose(boolean[][] t) {
    	boolean[][] r = new boolean[3][3];
    	for (int i = 0; i < 3; i++)
        	for (int j = 0; j < 3; j++)
            	r[i][j] = t[j][i];
    	return r;
	}
    private static boolean[][] tableOf(ConditionExp.Op op, boolean negate) {
    	if (negate) op = switch (op) {
        	case LT -> ConditionExp.Op.GE;
        	case LE -> ConditionExp.Op.GT;
    	    case EQ -> ConditionExp.Op.NE;
	        case GT -> ConditionExp.Op.LE;
        	case GE -> ConditionExp.Op.LT;
        	case NE -> ConditionExp.Op.EQ;
    	};
        return switch (op) {
        	case LT -> T_LT;
	        case LE -> T_LE;
    	    case EQ -> T_EQ;
        	case NE -> T_NE;
        	case GT -> transpose(T_LT);
        	case GE -> transpose(T_LE);
    	};
	}
    public record Ctx (List<Invoke> sites) {
		public Ctx insert(Invoke site) {
            var Sites = new ArrayList<>(sites);
			Sites.add(site);
			if(Sites.size()>3) Sites.remove(0);
			return new Ctx(List.copyOf(Sites));
		}
	}
	public record Key (Ctx ctx, Stmt stmt) {}
    private final Map<Key, Map<Var, Sign>> inFacts = new HashMap<>();
    private final Map<Key, Map<Var, Sign>> outFacts = new HashMap<>();
    private final CourseResult result = new CourseResult();
    private final List<Invoke> queries = new ArrayList<>();
    private final Map<Stmt, CFG<Stmt>> cfgCache = new HashMap<>();
	private final Map<JMethod, CFG<Stmt>> cfgByMethod = new HashMap<>();
	private final Map<Ctx,Key> From=new HashMap<>();
	private final Map<Key,Sign> Ret=new HashMap<>();
	private final Map<Key,Map<Var, Sign>> funIn=new HashMap<>();
	private final Map<If, Stmt> trueSucc=new HashMap<>();
	private String show(Ctx c) {
    	return "[" + c.sites().stream()
    	        .map(x -> x.getMethodRef().getName() + "@" + x.getLineNumber())
    	        .reduce((a, b) -> a + "," + b).orElse("") + "]";
	}
	private void buildAllCFGs() {
    	World.get().getClassHierarchy().applicationClasses().forEach(c -> {
        	if (c.getName().equals("benchmark.internal.Benchmark")) return;
	        for (JMethod m : c.getDeclaredMethods()) {
    	        if (m.isAbstract() || m.isNative()) continue;
        	    IR ir = m.getIR();
            	CFG<Stmt> cfg = new CFGBuilder(AnalysisConfig.of("cfg", "exception", null, "dump", false)).analyze(ir);
   	            cfgByMethod.put(m, cfg);
    	        for (Stmt s : cfg) {
					cfgCache.put(s, cfg);
					if (s instanceof Invoke call 
						&& call.getInvokeExp().getMethodRef().getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                        && call.getInvokeExp().getMethodRef().getName().equals("testSign")) queries.add(call);
					if (s instanceof If ifs) {
                        trueSucc.put(ifs, ifs.getTarget());
                    }
				}
        	}
  	  });
	}
	private Map<Var, Sign> getInFacts(Key k) {
        return inFacts.computeIfAbsent(k, x -> new HashMap<>());
    }
    private Map<Var, Sign> getOutFacts(Key k) {
        return outFacts.computeIfAbsent(k, x -> new HashMap<>());
    }
	private Map<Var, Sign> getFunIn(Key k) {
        return funIn.computeIfAbsent(k, x -> new HashMap<>());
    }

	private java.util.Optional<Map<Var, Sign>> compress(
 	       If ifs, boolean trueBranch, Map<Var, Sign> env) {
	    ConditionExp cond = ifs.getCondition();
    	Var x =cond.getOperand1();
		Var y = cond.getOperand2();
 	    Sign xs = env.getOrDefault(x, Sign.UNINIT);
    	Sign ys = env.getOrDefault(y, Sign.UNINIT);

   		boolean[][] tab = tableOf(cond.getOperator(), !trueBranch); 
    	Sign[] xa=xs.expand();
    	Sign[] ya=ys.expand();
    	boolean[] xok = new boolean[3], yok = new boolean[3];
   		for (Sign a : xa) 
			for (Sign b : ya)    
			    if (tab[a.idx()][b.idx()]) { xok[a.idx()] = true; yok[b.idx()] = true; }

  		var xNew =(xs == Sign.UNINIT)?java.util.Optional.of(Sign.UNINIT): Sign.of(xok[0], xok[1], xok[2]);
        var yNew =(ys == Sign.UNINIT)?java.util.Optional.of(Sign.UNINIT): Sign.of(yok[0], yok[1], yok[2]);

    	if (xNew.isEmpty() || yNew.isEmpty()) return java.util.Optional.empty();
    	Map<Var, Sign> r = new HashMap<>(env);
    	r.put(x, xNew.get());
    	if (y != null) r.put(y, yNew.get());
   		return java.util.Optional.of(r);
	}
    public CourseResult solve() {
		buildAllCFGs();
        CFG<Stmt> cfg = cfgByMethod.get(World.get().getMainMethod());
        Deque<Key> worklist = new ArrayDeque<>();
		Ctx mainCtx = new Ctx(List.of());
        for (Stmt s : cfg) {
			Key k=new Key(mainCtx,s);
            inFacts.put(k, new HashMap<>());
            outFacts.put(k, new HashMap<>());
            worklist.offer(k);
        }

        while (!worklist.isEmpty()) {
			Key k=worklist.poll();
            Stmt s=k.stmt();
			Ctx c=k.ctx();
            Map<Var, Sign> in = new HashMap<>();
            for (Stmt pre : cfgCache.get(s).getPredsOf(s)) {
				Map<Var, Sign> env = getOutFacts(new Key(c, pre));
                if (pre instanceof If ifs)
                    env = compress(ifs, s == trueSucc.get(ifs), env).orElse(null); 
                if (env == null) continue;
                for (Map.Entry<Var, Sign> e : env.entrySet()) {
                    in.merge(e.getKey(), e.getValue(), Sign::join);
                }
            }
			Map<Var, Sign> funin = funIn.get(k);
            if (funin != null) {
                for (Map.Entry<Var, Sign> e : funin.entrySet()) {
                    in.merge(e.getKey(), e.getValue(), Sign::join);
				}
			}
            inFacts.put(k, in);

            Map<Var, Sign> out = new HashMap<>(in);
            if (s instanceof AssignStmt<?, ?> assign && assign.getLValue() instanceof Var v) {
                out.put(v, eval(assign.getRValue(), in));
            }
			if (s instanceof Invoke call) {
                var ref = call.getInvokeExp().getMethodRef();
				if (!ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) {
					JMethod callee = ref.resolve();
                    IR calleeIR = callee.getIR();
					Ctx c1 = c.insert(call);
					Key k1 = new Key(c1,cfgByMethod.get(callee).getEntry());
					From.put(c1,k);
					var args=call.getInvokeExp().getArgs();
                    var params=calleeIR.getParams();
					Map<Var, Sign> FunIn=getFunIn(k1);
					boolean updated=false;
					for(int i=0;i<args.size();i++) {
						Sign old = FunIn.getOrDefault(params.get(i), Sign.UNINIT);
						Sign delta=in.getOrDefault(args.get(i), Sign.UNINIT);
						Sign New = old.join(delta);
						if(!New.equals(old)) {
							FunIn.put(params.get(i),New);
							updated=true;
						}
					}
					if(updated) {
						worklist.offer(k1);
					}
					Var r=call.getResult();
                    if (r!=null) out.put(r,Ret.getOrDefault(k, Sign.UNINIT));
				}
			}
			if (s instanceof Return ret) { 
				Key k1=From.get(c); 
				if(k1 != null) {
                    Sign old=Ret.getOrDefault(k1, Sign.UNINIT);
					Var rvVar = ret.getValue();
                    Sign delta =(rvVar!= null)?in.getOrDefault(rvVar,Sign.UNINIT):Sign.UNINIT;
                    Sign New = old.join(delta);
                    if(!New.equals(old)) {
						Ret.put(k1,New);
						worklist.offer(k1);
					}
				}
			}
            if (!out.equals(getOutFacts(k))) {
                outFacts.put(k, out);
                for (Stmt succ : cfgCache.get(s).getSuccsOf(s)) {
					worklist.offer(new Key(c,succ));
				}
            }
        }

        /*for (Stmt s : cfg) if (s instanceof Invoke call) {
            var ref = call.getInvokeExp().getMethodRef();
            if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                    && ref.getName().equals("testSign")) {
                int id = ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
                Var x = (Var) call.getInvokeExp().getArg(1);
                result.sign(id, inFacts.get(s).getOrDefault(x, Sign.TOP).text);
            }
        }*/

        for (Invoke call : queries) {
			int id = ((IntLiteral) call.getInvokeExp().getArg(0).getConstValue()).getValue();
            Var x = (Var) call.getInvokeExp().getArg(1);
            Sign acc = null;
            for (Map.Entry<Key, Map<Var, Sign>> e : inFacts.entrySet())
                if (e.getKey().stmt() == call)
                    acc = (acc == null)?e.getValue().getOrDefault(x, Sign.UNINIT):acc.join(e.getValue().getOrDefault(x, Sign.UNINIT));
            if(acc==null||acc==Sign.UNINIT) acc=Sign.TOP;
			result.sign(id, acc.text);
        }
        return result;
    }

    private Sign eval(Object rv, Map<Var, Sign> in) {
        if (rv instanceof IntLiteral lit) return Sign.vsign(lit.getValue());
        if (rv instanceof Var var) return in.getOrDefault(var, Sign.UNINIT);
        if (rv instanceof NegExp neg)      
            return in.getOrDefault(neg.getOperand(), Sign.UNINIT).neg();
        if (rv instanceof ArrayLengthExp) return Sign.NONNEG; 
        if (rv instanceof BinaryExp b && b.getOperator() instanceof ArithmeticExp.Op op) {
            Sign l = in.getOrDefault(b.getOperand1(), Sign.UNINIT);
            Sign r = in.getOrDefault(b.getOperand2(), Sign.UNINIT);
            return switch (op) {
                case ADD -> l.add(r);
                case SUB -> l.sub(r);
                case MUL -> l.mul(r);
                case DIV -> l.div(r);
                case REM -> l.rem(r);
            };
        }
        return Sign.UNINIT;  
    }
}