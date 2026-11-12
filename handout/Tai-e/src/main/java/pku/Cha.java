package pku;

import pascal.taie.World;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import java.util.*;

public class Cha {
    public static Set<JMethod> targets(InvokeInstanceExp iie) {
        JClass declared = ((ClassType) iie.getBase().getType()).getJClass();
	    Subsignature sub = iie.getMethodRef().getSubsignature();
    	Set<JMethod> targets = new HashSet<>();
    	for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
        	if (cls.isAbstract() || !assignable(cls, declared)) continue;
   		    for (JClass k = cls; k != null; k = k.getSuperClass()) {
        		JMethod mm = k.getDeclaredMethod(sub);
            	if (mm != null) {
                	if (!mm.isAbstract()) targets.add(mm);
                	break;
            	}
        	}
    	}
    	return targets;
	}

    private static boolean assignable(JClass c, JClass d) {
		Deque<JClass> q = new ArrayDeque<>();
		q.offer(c);
		while(!q.isEmpty()) {
			JClass x=q.poll();
			if(x == d) return true;
			if(x.getSuperClass() != null) q.offer(x.getSuperClass());
			q.addAll(x.getInterfaces());
		}
		return false;
	}
}