# IMPA Lv72/Lv73 结论更正（2026-12-18）

## 1. 结论

- 之前所有“Lv72、Lv73 无解”的结论（`CERTIFICATION.md`、`RANK_AUDIT.md`、`FINAL_STATUS.md`、`PROOF_ATTEMPTS.md`、
  `LOCAL_GLOBAL.md`、`SPATIAL_SOLVER_STATUS.md`、`lean_proof/`、`lean_cert/`、TapTap 的“无解副帖”、
  路线 3 动画、循环依赖动画、01/03/04/05/06/10/11 号配图）**全部作废**。
- Lv72、Lv73 都**可解**。旧结论来自 `solver.py` 里 MoveBlock 规则的一处实现 bug，而不是游戏数据或关卡本身。

## 2. 直接证据：B 站视频 BV1164y1v75U

- `https://www.bilibili.com/video/BV1164y1v75U/`（UP：沫梓竽，2021-04-11，分 P “65–72 / 73–80”）。
- P9 261.0s–286.6s 是 Lv72：初始盘面与 `levels.json` 的 Lv72 完全一致（38 块、洞位、MoveBlock 位置、初始 statu 全部吻合）；
  玩家 21 次点击后通关，286.6s 后进入 Lv73 加载画面。
- P10 0–43s 是 Lv73：43s 通关进入 Lv74。
- 将 P9 的 21 次点击按块编号还原为
  `[26, 21, 4, 17, 23, 24, 25, 31, 37, 36, 16, 5, 0, 1, 2, 7, 3, 8, 3, 7, 8]`（0-based），
  在修正后的模型下逐步验证：21 步全部 `checked=true`，第 21 步首次 `win=true`，终局 = 目标状态；
  且 22 个盘面快照（初始 + 每步后）与修正后模拟逐格一致。

## 3. 根因：`solver.py` 的 MoveBlock 自身 boost 列表没有随 parity 翻转

反编译 `decompiled/Assembly-CSharp.decompiled.cs`：

- `BlockSet.CheckSuccess()` → `BlockChange()` 每次有效点击都会对每个 `MoveBlock` 调用 `MoveChange()`；
- `MoveChange()` 交换 `BlockList ↔ TagetBlockList`（并同步增删邻居列表中对该 MoveBlock 的引用）；
- 因此点击 MoveBlock 自己时，其生效的 boost 列表在偶/奇 parity 下应分别为 `S0`(blocklist) / `S1`(targetlist)。

旧 `solver.py` 的 `Level.__init__` 里，`eff[p][j]` 对 `j ∈ moves` 始终保留 `base[j]`（= S0），
即**在奇 parity 点击 MoveBlock 自己时错误地用了 S0 而不是 S1**。别的方块列表里对该 MoveBlock 的增删逻辑是对的，
所以 64 个不含 MoveBlock 的关卡不受影响；只有“奇 parity 点击 MoveBlock 自己”的路径被错误剪掉。
Lv72/Lv73 无解结论正是因为这个 bug：旧模型下这两关的根乘积 BFS / 投影 / Lean 证书都建立在这套错误的转移上。
（`MODEL_VALIDATION.md` 中 Lv72 前 5 步前缀 `[14,19,25,31,37]`、MoveBlock 17 手工测试等都没有覆盖“奇 parity 点击 MoveBlock 自己”的情形。）

## 4. 修正后的结果（持续收紧）

- `solver.py`：`eff[p][j]` 对 `j ∈ moves` 取 `S0[j]`（p=0）/ `S1[j]`（p=1）。旧版备份为 `solver_buggy_backup.py`；
  `impa-solutions/tools/solver.py` 同步修正。
- 全部 80 关解已更新：`solutions.json`、`solutions_fixed.json`、`optimal_progress.json`、`impa-solutions/data/*`。
  每关逐步验证：`checked=true`、首次 `win` 在最后一步、终态命中目标（`verify_all.py`：solutions 80 / bad [] / missing []）。
- **总步数 903；修正后模型下 80 关全部已证明最短**（Lv1–39 用 BFS 重跑；不含 MoveBlock 的关卡模型未变；
  51、52、67、68、69、70 用 SAT 编码检验 H−1 UNSAT；71（H=15）、72（H=16）、73（H=22）、76（H=19）由 CP-SAT 精确模型检验 INFEASIBLE；
  75、77、78、79、80 由必要条件下界模型 `compact_lb` / `compact_lb3` 检验 H−1 INFEASIBLE；74 由 `compact_lb3`（K=6）检验 H=24 INFEASIBLE；其余非 MoveBlock 关卡沿用旧证明）。
- 含 MoveBlock 的 16 关变化：
  - 变短：Lv51 10→7、Lv52 10→9、Lv77 31→28（先降到 30，进一步找到 28 步解；已证最短：H=27 INFEASIBLE）、Lv78 26→25；
  - 旧解失效已重算并验证：Lv67 11（已证最短）、Lv70 12（已证最短）、Lv74 25、Lv75 24（已证最短）、Lv76 20、Lv79 25；
  - Lv72：新解 **17 步（已证最短：H=16 INFEASIBLE）** `[14, 4, 5, 6, 12, 19, 16, 7, 30, 21, 36, 17, 14, 26, 9, 7, 8]`；视频 21 步解也验证通过；
  - Lv73：新解 **23 步（已证最短：H=22 INFEASIBLE）** `[36, 42, 41, 18, 39, 17, 1, 38, 39, 0, 1, 34, 10, 34, 9, 8, 14, 40, 2, 11, 15, 19, 16]`；
  - Lv68 18、Lv69 10（原解仍有效，已证最短）；Lv71 16、Lv80 26（原解仍有效，且已在修正后模型下证明最短）。
  - Lv79：新解 25 步，已由 `compact_lb3` 验证 H=24 INFEASIBLE（已证最短）。
  - Lv74：25 步解，已由 `compact_lb3`（K=6，保留末 6 次事件位置并反向模拟）验证 H=24 INFEASIBLE（25 步最短）。

## 5. 仍需注意

- B 站 P10 的 Lv73 录像中，18.4s–19.1s 处出现一次“多个方块同时 -1、只 boost 一个方块”的跳变（34/39/41 同步下降，40 上升），
  单步顺序点击模型无法复现（≤7 步 IDA* 与 3/4 步暴力枚举均无解），推测视频该处有剪辑或模拟器多键同时触发；
  不影响 Lv72/Lv73 可解的结论，也不影响修正后模型对 Lv72 全 21 步、Lv73 前后段点击的逐格复现。
- 旧的无解证明资产（`lean_proof/`、`lean_cert/`、`parity_proof72*.log`、`spatial_*` 证明、无解副帖、路线 3/循环依赖动画）
  仅保留作历史记录，不可再作为结论引用。
