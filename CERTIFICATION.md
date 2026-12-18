# IMPA Lv72/Lv73 无解证明与全 80 关卡严格审计

> **2026-12-18 更正（重要）**：本文件里关于 Lv72/Lv73「无解」的结论**已撤回**。根因是 `solver.py` 的 MoveBlock 规则 bug（奇 parity 点击 MoveBlock 自己时错误地用了 S0 而不是 S1）。修正后 Lv72 最短 17 步、Lv73 最短 23 步（详见 `CORRECTION_2026-12-18.md`）。本文件仅作历史记录保留，不可再作为结论引用。


日期：2026-12-16  
模型基准：`solver.py` 的 `Level.apply`（当前仓库代码即规范）

## 1. 结论

- **Lv72**：不存在任何有限长度的合法通关序列（无长度上限预设）。
- **Lv73**：不存在任何有限长度的合法通关序列（无长度上限预设）。
- **其余 78 关**：`solutions.json` 中保存的 78 条序列全部逐点击重放通过：每个点击有效（`checked=true`）、首次 `win` 出现在最后一步且终态满足目标；并且全部 78 条均已证明最短（OPTIMAL，见第 6 节）。

这 78 条解均已存在且已更新为最短解；Lv72/73 无解可存，所以 `verify_all.py` 输出
`solutions: 78 / bad: [] / missing: [72, 73]`。

## 2. 奇偶感知空间递归合同（`spatial_parity_proj.py`）

### 2.1 叶合同

先把互配 Link 合并成共享状态分量（`merged_graph`；不要求 `T0==T1`）。对每个分量 `i`：

- 状态集合 `{0,1,2}`；
- 事件字母表 `(action_component, parity)`，只列会影响 `i` 的事件；
- 事件若同时影响区域外分量，作为可见接口标签保留；否则映射成私有奇偶标记 `(-1,p)`；
- 转移严格按 `Level.apply`：自身点击 `s -> s-1`（`s>0` 才可点），邻居 boost `s -> min(2,s+1)`；
- 接受态按最终全局奇偶取 `T0[i]` 或 `T1[i]`（`T0!=T1` 的 16 关分两个终局奇偶分支分别检查）。

`audit_leaves_all.py` 对全部 80 关、两个终局奇偶，逐个分量/状态/事件，用完整
`Level.apply` 在 stub 全状态上重放，核对叶 NFA 转移和接受集合完全一致：**全部通过**。

### 2.2 空间合并与投影

树按紧凑轴对齐切分构建（优先减小跨切分事件/字母表）。合并两个子合同：

- 共享可见原子事件：双方转移必须同步；
- 仅属一边的可见事件：单边转移，另一边状态不变；
- 子合同的私有奇偶标记 `(-1,p)`：彼此不同步，可作为任一边内部事件独立推进，从而保留所有交错；
- 父接口看不到的可见事件：映射为 `(-1,lab_parity)`，保留全局奇偶序列；
- 接受态 = 两个子接受态的交集。

这精确保持“区域事件语言投影到接口事件 + 隐藏事件奇偶序列”。单独实现的
`test_combine_semantics.py` 对 200 组随机 NFA、70,758 个词逐词对比同步/私有隐藏
语义，全部一致。

### 2.3 合同压缩与包含方向

节点压缩按大小选择：

1. 确定性 NFA 且小：确定性部分 DFA 最小化（语言不变）；
2. NFA 较小：子集构造确定性化 + 最小化（语言不变）；
3. 否则：颜色细化/带预算划分的商 NFA（**过近似**，只会增加路径/接受词，不会删除真实路径）。

严格审计模式 `STRICT_AUDIT=True` 在每次变换时当场检查语言包含证书：

- **trim**：原 NFA 每条可接受路径的每个可达/活状态转移都映射到新图；
- **determinize**：对每个确定化子集状态及其中每个原状态，原转移的目标仍属于确定化目标子集；接受状态包含关系成立；
- **minimize**：原 start/accept 映射到新 start/accept；原状态每个转移映射到新 DFA 对应转移；
- **quotient**：原 accept 状态映射接受块；原每条边映射到商图对应边；
- （根节点压缩关闭，改用直接根乘积交替 BFS。）

因此任何真实全局运行词都沿各级变换映射到根合同中的交替奇偶路径。

## 3. 无解证明（Lv72 / Lv73）

### Lv72

`prove_lv72_parity.py`（严格审计断言开启）：

```text
depth=4, color_cap/exact_cap/minimize_cap=800,
large_min_size=15, large_cap=1400, large_depth=8,
root_children=True, root_project via root_product_alternating(require_parity=None)
```

结果：

- 顶层两个子合同各 1400 状态；构建约 21s；
- 根直接乘积 + 交替奇偶 BFS 探索 **1,642,316** 个 `(pair_state, expected_parity)` 状态；
- 未找到任何满足目标的接受路径：`result=empty`；
- 总耗时约 50s；**全变换 strict 断言通过**。
- 独立参数组 `large_cap=1600` 严格模式同样 `empty`（1,835,331 状态，约
  53.6s，`parity_proof72_strict_1600.log`）。

因为每个真实解词都在根过近似语言中，而根交替语言为空，所以不存在任何有限长度解。

### Lv73

`spatial_parity_proj.py depth=1, color_cap=3000, exact_cap=3000` 根合同直接为空
（约 3–5s；strict 通过）；另有独立事件顺序抽象（`local_global_proof.py`）同样
`INFEASIBLE_PROOF`。

## 4. 全 80 关运行审计

### 4.1 解法有效性

`audit_all_levels.py` 内对 `solutions.json` 全部 78 条解逐点击执行：

- 所有点击 `apply` 返回 checked=True；
- 至少出现一次 win；
- 终态 `is_goal` 为真。
结果：OK，无坏解。

### 4.2 证明引擎在所有关卡上的方向性检查

对全部 80 关运行奇偶投影合同引擎（统一较粗审计配置 `depth=1, cap=120`，严格模式
`STRICT_AUDIT=True`，含全部包含断言），对 `T0!=T1` 的 16 关分别跑最终奇偶 0 和 1：

- 全部 78 个可解关卡：至少一个终局奇偶分支返回 `nonempty`（因为真实解词必在过近似语言中）；
  **没有任何一个可解关卡被误报 `empty`**；
- `cap/error` 为 0；
- `violations=[]`；
- 总耗时约 143 秒（`audit_all_levels_strict2.log`）。

注意：粗配置下 Lv72/73 也会返回 `nonempty`（过近似较松，是预期行为）；无解结论来自
第 3 节的高精度严格运行。

#### T0 != T1 关卡的奇偶分支鲁棒性示例

- Lv37：终局奇偶 0 为 nonempty，奇偶 1 为 empty（保存解长度 8 最终奇偶 0）；
- Lv60：奇偶 0 nonempty，奇偶 1 empty；
- Lv64：奇偶 0 empty，奇偶 1 nonempty（保存解长度 31 最终奇偶 1）；
- 其余 13 个 `T0!=T1` 关两分支粗抽象均 nonempty。
这说明按终局奇偶分支的检查是必需的，并且没有把可解关卡误证否。

### 4.3 其他回归测试

- `test_spatial_parity_proj.py`：Lv1–14 最短投影词长度与 BFS 最优逐一相等；
  随机 NFA 商过近似包含性；未压缩 witness 重放；Lv73 根空；
- `test_combine_semantics.py`：70,758 词逐词一致；
- `test_root_product_semantics.py`：200 组随机 NFA 直接根乘积 BFS 与
  combine+trim+root 检查差分一致；
- `audit_leaves_all.py`：80 关两套目标叶合同与完整 `Level.apply` 完全一致；
- `verify_all.py`：78 solutions, bad=[], missing=[72,73]。

## 5. Lean 4 形式化证明（2026-12-16 完成）

在 `C:\Users\16694\Projects\sandbox\impa\lean_proof` 中建立了 Lean 4.37.0
形式化工程（无 Mathlib，直接 Lake/Lean 4）：

| 文件 | 内容 |
| --- | --- |
| `Core.lean` | `solver.py:Level.apply` 的 `LevelData` 转写；`MergedData`、`MergedValid`/可执行 `mergedOK` 及 `mergedOK_sound`；逐点击模拟定理 `apply_sim`；`VerifyRun → MergedSteps` 桥接 `verify_to_merged` |
| `Automata.lean` | 奇偶投影合同的 NFA 语义、`RawPath` 原始同步/私有乘积边、`VisMaskValid`、`ValidNode`/`ValidTop`、压缩关系证书 `RelTableValid`、根不变量 `RootInvariant`；语义包含证明 `rawPath_of_trace_paths`、`rawPath_lift`、`validNode_accepts_run`、`rootInvariant_no_accept_path`、`validTop_blocks_run` |
| `Checker.lean` | 证书 token 解析器、可执行检查器 (`checkNode`/`checkRel`/`checkRoot`/`checkTop`/`checkString`) 及可靠性 `checkTop_sound`/`checkString_valid` |
| `Levels.lean` | 由 `solver.py` 的 `Level(72/73)` 数据与 `merged_graph` 生成的 `level72Data`/`level73Data`、`merged72Data`/`merged73Data` 字面量 |
| `Main.lean` | `mergedValid72/73`、`targetsEqual72/73`、`check72/73`，以及最终定理 `level72_no_verified_seq`、`level73_no_verified_seq` |

证明链在 Lean 中闭合：

1. `verified_seq_impossible`：任何按 `solver.py:verify` 语义（重复完整
   `Level.apply`，含未生效点击）到达 `is_goal` 的序列，只要动作编号
   `< N`，都会通过 `apply_sim` 映射为 `MergedSteps` 中实际的 merged
   动作串；未生效点击被合并状态吸收，最终目标转成 merged 目标。
2. `validTop_blocks_run`：若 `ValidTop` 树证书、`RelTableValid` 关系、
   `RootInvariant` 位集不变量且 `mergedOK` 成立，则任何到达目标的
   merged 动作串都会产生根投影乘积接受路径，与根不变量封闭性矛盾。
3. `checkString_valid`：`checkString = true` 给出 `ValidTop` +
   `RootInvariant`；`check72`/`check73` 由 Lean `native_decide` 对实际
   证书文件 `lean_cert/lv72.cert`、`lean_cert/lv73.cert` 执行可执行检查器。

证书文件：

- `lean_cert/lv72.cert`，4,082,829 bytes，SHA-256
  `baec230bd71310d1cae9fbde87f400613585855317fe3bc7892e4f58e104995b`
- `lean_cert/lv73.cert`，1,799,583 bytes，SHA-256
  `672cd545d84801bf2cec510c1be38424f48d0ea4d7ae5cbbbc68e423b3b3312d`

复现命令：

```powershell
cd C:\Users\16694\Projects\sandbox\impa\lean_proof
& "$env:USERPROFILE\.elan\bin\lake.exe" build Main
```

或：

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" env lean Main.lean
```

最终定理（无 `sorry`）：

- `level72_no_verified_seq : ∀ seq, (∀ i∈seq, i < N) → VerifyRun ... 终态非目标`
- `level73_no_verified_seq : ∀ seq, (∀ i∈seq, i < N) → VerifyRun ... 终态非目标`

说明：通用语义定理（`verified_seq_impossible`、`validTop_blocks_run`、
`checkString_valid` 等）是 Lean 内核证明；两个具体证书检查
`check72`/`check73` 使用 `native_decide` 触发 Lean 原生代码执行有限布尔
检查器（其可信基础为 Lean 的 native evaluation 机制，不使用 `sorry`）。
`#print axioms` 的可复现输出见 `lean_proof/AXIOMS.txt`：最终定理依赖
标准公理 `propext`、`Classical.choice`、`Quot.sound`，以及 `native_decide`
为有限布尔求值引入的局部公理（例如
`check72._native.native_decide.ax_1_1`、`mergedValid72._native.native_decide.ax_1_1`、
`targetsEqual72._native.native_decide.ax_1_1`）；无 `sorryAx`。

现有 Python 严格审计（第 4 节）保留为独立交叉检查；它与 Lean 证明共用
同一 `Level.apply` 转写和同一套证书生成器。

## 6. 全部 78 个可解关卡的最短性审计（2026-12-17）

2026-12-17 已将 `solutions.json` 更新为全部 78 个可解关卡的当前最短解（`optimal_progress.json` 中 78 条记录均为 `optimal=true`）。逐点击严格复验：所有 78 条序列每一步 `Level.apply` 均返回 `checked=true`，首次 `win` 恰好出现在最后一步，终态 `is_goal`，长度与记录一致；`verify_all.py` 输出 `solutions: 78 / bad: [] / missing: [72, 73]`。

最终最短长度（Lv72、Lv73 为无解）：

```text
1:1   2:2   3:2   4:2   5:2   6:3   7:2   8:3   9:2   10:3
11:2  12:3  13:3  14:7  15:4  16:3  17:5  18:4  19:4  20:4
21:4  22:7  23:7  24:6  25:4  26:7  27:12 28:11 29:9  30:6
31:7  32:8  33:6  34:4  35:8  36:7  37:8  38:6  39:9  40:11
41:8  42:11 43:14 44:17 45:16 46:21 47:20 48:23 49:10 50:12
51:10 52:11 53:24 54:22 55:13 56:11 57:20 58:20 59:15 60:22
61:19 62:21 63:18 64:25 65:8  66:9  67:11 68:18 69:10 70:12
71:16 72:无解 73:无解 74:25 75:24 76:20 77:31 78:26 79:23 80:26
```

总解长 870 步（旧版 939 步）。`optimal_progress.json` 的 `log` 字段保存了逐关求解/证明记录。

### 6.1 精确有界模型证明

前面多数关卡由合并 Link 状态（`M=N-1`）+ CP-SAT/SAT 时间步精确模型在 `H=当前长度-1`（带 active 前缀以覆盖所有 ≤H 长度）返回 `INFEASIBLE`/`UNSAT` 证明；例如 Lv47 由 `sat_trace.py`（CaDiCaL 1.9.5）在 H=19 返回 UNSAT（约 8.3s），Lv53/64 等由 `opt_imp2.py`/`opt_trace.py`/`opt_flow.py` 证明。合并模型与 `solver.Level.apply` 的随机可达状态差分测试一致（bad=0）。

### 6.2 必要条件顺序/后缀下界模型证明

对最后 6 关采用必要条件下界抽象；抽象约束均为任何真实解的必然性质，因此在长度上限 `H` 下 `INFEASIBLE` 即证明不存在 ≤H 的合法序列：

- `compact_bound.py` / `compact_lb.py`：按（动作, 奇偶）记录精确事件计数、首末位置与同事件间隔；零初值块的首次点击必须晚于至少一次入向 boost；`T<2` 块最后一次点击之后的入向 boost 数量受限（且同一事件重复次数受倒数第二次位置限制）；每块满足 boost/点击/封顶浪费守恒，且出现浪费则点击数不少于 `2-T`。所有保留事件位置在 `compact_lb2.py`/`compact_lb3.py` 中再加 AllDifferent 加强。
- `compact_lb3.py`：在以上基础上保留每个事件最后 `K=4` 次出现位置，并对 `T<2` 的分量反向模拟最后 `K` 个局部事件（自身点击 `post=pre-1`；入向 boost `post=min(2,pre+1)`），从而排除“最后一次点击前已封顶、最后一次点击后又有 boost 导致超目标”等仅靠计数无法排除的情形。

本次最终 6 关的 `H=最优长度-1` 证明结果（全部 `INFEASIBLE`）：

| 关卡 | 当前最优长度 | 尝试上限 H | 模型 | 结果 | 用时 |
|---|---:|---:|---|---|---:|
| Lv74 | 25 | 24 | `compact_bound` | INFEASIBLE | 2.36s |
| Lv75 | 24 | 23 | `compact_lb3` (K=4, local suffix) | INFEASIBLE | 5.04s |
| Lv77 | 31 | 30 | `compact_bound` | INFEASIBLE | 0.57s |
| Lv78 | 26 | 25 | `compact_bound` | INFEASIBLE | 1.30s |
| Lv79 | 23 | 22 | `compact_bound` | INFEASIBLE | 0.42s |
| Lv80 | 26 | 25 | `compact_lb3` (K=4, local suffix) | INFEASIBLE | 7.22s |

以上 6 关加上 Lv47 的精确 SAT 证明补齐了全部 78 关；其余 71 关已在 `optimal_progress.json` 中记录为 `optimal=true`（由精确时间步模型 `H=len-1` INFEASIBLE 证明）。

### 6.3 抽象模型可靠性交叉检查

- `compact_lb.py` 对全部 `T0==T1` 关卡当前保存的 62 条真实解以 `cap=len(seq)` 运行，均未出现 INFEASIBLE，且不给出高于实际解长的下界。
- `validate_compact3.py` 直接按 `compact_lb3` 的全部抽象约束（含 K=4 尾部位置、AllDifferent 与局部后缀状态回放存在性）逐条检查全部 62 条 `T0==T1` 的真实序列，`bad=[]`。
- `check_abstract.py` 对全部真实序列逐步检查 `compact_bound` 的计数/首末/守恒/后缀约束，`bad=[]`。
- 因此最后 6 关的抽象下界与精确模型独立性可靠；旧版固定 T 枚举结论不再作为最短性依据。

复现入口：

```powershell
cd C:\Users\16694\Projects\sandbox\impa
& 'C:\Users\16694\.pyenv\pyenv-win\versions\3.9.13\python.exe' -X utf8 verify_all.py
& 'C:\Users\16694\.pyenv\pyenv-win\versions\3.9.13\python.exe' -X utf8 confirm_lb.py
& 'C:\Users\16694\.pyenv\pyenv-win\versions\3.9.13\python.exe' -X utf8 validate_compact3.py
```
