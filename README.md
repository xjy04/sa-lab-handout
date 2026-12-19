# HeapSE：指针分析增强的符号执行

**软件分析课程项目报告**

## 1. 项目简介

在 B1（符号执行）和 B2（数组符号执行）的基础上，本项目实现了一个支持对象字段、数组和虚调用的符号执行引擎 HeapSE，并复用 A4 的指针分析结果来提升两处精度：虚调用目标筛选（dispatch）和调用深度截断处的返回值恢复。
**代码导航**：

| 内容 | 路径 |
| --- | --- |
| 符号执行引擎（堆模型、PTA hook、witness 生成、NPE 报告） | [handout/Tai-e/src/main/java/pku/heapse/](handout/Tai-e/src/main/java/pku/heapse/) |
| 指针分析（A4 实现，本项目增加入口注入与不动点修复） | [handout/Tai-e/src/main/java/pku/InterPointerAnalysis.java](handout/Tai-e/src/main/java/pku/InterPointerAnalysis.java) |
| 23 个自建语义测试（含判别性测试，与第 3 节一一对应） | [handout/tests/heapse/](handout/tests/heapse/) |

## 2. 实现要点

整体结构：worklist 驱动的符号执行，加一个启动时运行一次的指针分析提供查询服务。

**1）堆模型与对象身份。** 堆用四张表表示：实例字段 `(Obj, Field) → 值`、静态字段、数组内容 `Obj → ArrayFormula`、数组长度 `Obj → 公式`。每个对象的身份是 `(分配点, 类型, 序号)`，序号在每次执行 `new` 时递增，因此同一行代码的两次 `new` 得到不同对象，字段（含静态字段，逐路径独立）和数组的强更新都是精确的。经典 allocSite 抽象（同一行 `new` 共享一个身份）是为终止性设计的，但项目设置了符号执行的探索上限（循环展开 64、调用深度 4），直接区分每次分配更准。

**2）数组符号化。** 数组内容用 Z3 的 Array 理论（select/store）建模，支持符号下标；长度单独建模。入口数组参数符号化为长度 0~20、元素 [-10000,10000]。每次读写数组时检查 `0 ≤ 下标 < 长度`，越界的路径直接剪枝。

**3）witness 的生成。** 只在入口方法 return 时用完整路径约束求解输入，保证给出的 witness 确实能让程序走到标记点并正常返回。当所有标记点都已有 witness 时可安全提早退出——每个 id 只需要一个证据，继续探索不会改变任何可达性判定。

**4）指针分析增强（核心增量）。** 符号执行有深度上限，截断处的返回值本来是盲区；指针分析没有深度概念，可以补上。具体做两个 hook：

- **hook A**：解引用的变量指向集为空**且来源未知**时（如调进 JDK 的返回值），查 PTA 结果恢复候选对象；程序中显式写出的 null 是确定的空，直接判 must-NPE，不做恢复；
- **hook B**：调用因深度超限被截断时，查 PTA 恢复返回值可能指向的对象（字段按"值未知"填符号变量），而不是简单放弃这条路径。

两个功能各有开关（`PTA_DEPTH_RECOVERY`、`SE_CHA_DISPATCH`），用于对照实验。

**5）NPE 报告。** 除 reach witness 外，引擎在每次解引用时做空指针检查并输出 NPE 报告：确定为 null 的解引用报 **must-NPE**，可能为 null 报 **may-NPE**，并附上触发它的具体输入。must-NPE 的路径按异常语义在解引用处终止，may-NPE 报告后继续沿非 null 分支探索。报告枚举的是已探索路径上的解引用：默认配置在集齐全部 witness 后提早退出（对可达性判定无影响，见 3)），此后路径上的 NPE 不再报告；设 `SE_FULL_EXPLORATION=true` 可关闭提早退出、强制完全探索，用于 NPE 审计（判别性测试：EarlyExitNpe，见 3.1）。

## 3. 实验

### 3.1 NPE 检测

四个专门的测试验证 NPE 相关路径处理的正确性，实际输出如下：

| 测试 | 场景 | 实际输出 | 判定 |
| --- | --- | --- | --- |
| NullNpe | 确定为 null 的解引用 | `1: unreachable`，`2: unreachable`，报出 must-NPE | 路径在解引用处终止，两个标记点均不可达 ✓ |
| MaybeNpe | 可能为 null 的解引用 | `1: 1`，`2: unreachable`，报出 may-NPE | 非 null 分支继续探索，标记点正常可达 ✓ |
| JoinNpe | 分支内静态字段被置 null（每条路径独立的堆） | `1: unreachable`，`2: 0`，报出 must-NPE | 静态字段强更新：x>0 路径在确定 NPE 处终止，id 2 的 witness（x=0）可真实重放 ✓ |
| EarlyExitNpe | 全部 id 在快速路径上，NPE 在被推迟的分支上 | 默认：`1: 1`，无 NPE 报告；完全探索：`1: 1` 不变，补报 must-NPE `[0]` | 提早退出对可达性判定精确，对 NPE 枚举不完整；`SE_FULL_EXPLORATION` 开关补齐 ✓ |

NPE 报告原文（含触发输入；NullNpe 的两行对应两条到达同一解引用的路径）：

```javascript
NullNpe:      [must-NPE] r = b.<heapse.NullNpe$Box: int v> | inputs: [6]
              [must-NPE] r = b.<heapse.NullNpe$Box: int v> | inputs: [0]
MaybeNpe:     [may-NPE]  r = b.<heapse.MaybeNpe$Box: int v> | inputs: [0]
JoinNpe:      [must-NPE] r = p.<heapse.JoinNpe$Box: int v> | inputs: [1]
DeepChainNpe: [may-NPE]  r = b.<heapse.DeepChainNpe$Box: int v> | inputs: [0]
```

must/may 的区分与场景设计一致：确定为 null 报 must-NPE（NullNpe、JoinNpe），可能为 null 报 may-NPE（MaybeNpe、DeepChainNpe），且每条报告都附有可触发该解引用的具体输入。

### 3.2 指针分析增强的消融实验

两个判别性测试：

- **DeepChainNpe**：6 层静态调用链（无虚调用，只依赖恢复机制），深度上限 4 下必然截断；`x > 10000` 在输入域内恒假。真值：b 恒为 null，任意输入必现 NPE，id 1、2 均不可达。

```java
static class Box { int v; }

static Box make1(int x) {
    if (x > 10000) {          // 输入域 x ∈ [-10000,10000]，该分支恒假
        Box b = new Box();
        b.v = 1;
        return b;
    }
    return null;              // 实际执行必走此路
}
static Box make2(int x) { return make1(x); }
// make3~make5 为同构的一层转发，从略
static Box make6(int x) { return make5(x); }

public static void DeepChainNpe(int x) {
    Box b = make6(x);         
    int r = b.v;              // b 恒为 null ，必 NPE
    if (r == 0) Benchmark.reach(1);
    if (r == 1) Benchmark.reach(2);
}
```

- **VirtualDeep**：同样6层调用链，返回对象必须经 hook B 恢复才能流回入口，返回链最底层产生 `Circle`。真值：id 1、3 可达，id 2 不可达。

```java
interface Shape { int area(); }

class Circle implements Shape {
    public int area() { Benchmark.reach(1); return 1; }
}
class Square implements Shape {
    public int area() { Benchmark.reach(2); return 2; }  // id 2 只能经 Square 到达
}

static Shape make1(int x) { return new Circle(); }       // 返回链上只产生 Circle
// make2~make5 为同构的一层转发，从略
static Shape make6(int x) { return make5(x); }
static Shape unused() { return new Square(); }           // 从不被调用，唯一作用是使 Square 被加载

public static void VirtualDeep(int x) {
    Shape s = make6(x);      // 6 层链在深度上限处截断，s 经 hook B 恢复为 Circle
    int r = s.area();        // PTA 派发到 Circle.area()；CHA 还会额外派发到 Square.area()
    if (r == 1) Benchmark.reach(3);
}
```

`unused()` 中的 `new Square()` 从不执行，但使 Square 类被加载——这同时是 id 2 能被收集到（`reach(2)` 位于 `Square.area()` 内）和 CHA 将 Square 纳入 dispatch 候选的前提。

| 配置 | DeepChainNpe（id 1 / 2 / NPE） | VirtualDeep（id 1 / 2 / 3） |
| --- | --- | --- |
| 完整方案（默认） | 可达△ / 可达△ / **may-NPE 报出 ✓** | 可达 / **不可达 ✓** / 可达 |
| CHA dispatch（`SE_CHA_DISPATCH=true`） | 可达△ / 可达△ / may-NPE报出 | 可达 / 可达（误报 ✗）/ 可达 |
| 恢复关（`PTA_DEPTH_RECOVERY=false`） | 不可达 ✗ / 不可达 / **漏报 ✗** | 不可达 ✗ / 不可达 / 不可达 ✗ |

（△ 表示相对真值的虚警：恢复对象的字段按"值未知"处理，两个 id 被保守地报为可达，见第 4 节。）

对该表按行分析：

- **截断恢复的作用（第三行）**：关闭恢复后，由于超出调用深度，两个测试均出现假阴性，涉及的标记点都不可达。
- **dispatch 策略的作用（第二行）**：仅VirtualDeep 的 id 2 由不可达变为可达——Square 从未流经接收者，但 CHA 按类层次仍将其纳入候选；DeepChainNpe 无虚调用，不受影响。
- **完整方案的残余误差（第一行，△）**：DeepChainNpe 的两个标记点被保守报为可达（真值均不可达），来源于恢复对象字段的上近似（见第 4 节）。

### 3.3 回归与开销

b1、b2 在集成 PTA 增强后仍保持满分，未出现回退；23 个自建测试在最终配置下全部通过。PTA 只在启动时运行一次，开销为毫秒级，不影响单次分析耗时。

## 4. 已知局限

- 截断恢复只恢复对象身份，其余属性均为保守近似：字段按"值未知"处理（3.2 中 △ 虚警的来源）、一律标 mayNull；因此恢复路径上的 witness 不一定能真实重放（该路径在实际执行中可能不可行）。
- 超出展开/深度上限的行为不作保证。

## 5. 总结

本项目把符号执行（有界但精确）和指针分析（无界但近似）做了单向组合：PTA 启动时跑一次，为符号执行提供 dispatch 目标和截断恢复。实验表明这一组合以可忽略的代价消除了两类问题——虚调用的幽灵目标（更准）和深度截断的静默漏报（更全）；对象按次分配的身份设计则让字段和数组的强更新全部精确。b1/b2 满分和 23 个自建测试验证了实现的正确性。