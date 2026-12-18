# IMPA Solutions · Lv1–80 逐步解法与回放

IMPA 第 1–80 关的解题步骤整理与展示：可交互回放的静态网页、每关点击过程 GIF、全部 80 关点击序列与验证/最短性记录。

## 在线查看

- **交互式回放网站**：https://carykd.github.io/impa-solutions/
- **GIF 步骤总览**：https://carykd.github.io/impa-solutions/gifs.html
- **GitHub 仓库**：https://github.com/Carykd/impa-solutions

## 2026-12-18 重要更正

此前的“Lv72、Lv73 无解”结论**已撤回**。根因是 `tools/solver.py` 里 MoveBlock 规则的一处实现 bug：
每次有效点击都会交换 MoveBlock 的 `BlockList ↔ TagetBlockList`，但旧代码在“奇 parity 点击 MoveBlock 自己”时仍使用 `S0` 而不是 `S1`，
等于少了一半 boost，导致 Lv72/Lv73 的可解路径被错误剪掉；基于该错误转移的根乘积 BFS、空间投影合同、Lean 4 证书、事件顺序必要条件证明全部作废。
详见 [`CORRECTION_2026-12-18.md`](CORRECTION_2026-12-18.md)。

- B 站视频 `BV1164y1v75U` 的 P9（Lv72）与 P10（Lv73）给出了真实通关过程；P9 的 21 步序列在修正后的模型下逐步验证通过（22 个盘面快照逐格一致）。
- 修正后重新求解并持续收紧：**Lv72 = 17 步（已证最短）**、**Lv73 = 23 步（已证最短）**；另外 Lv51（10→7）、Lv52（10→9）、Lv77（31→28，已证最短）、Lv78（26→25）也找到了更短解。
- 旧解失效的 Lv67/70/74/75/76/79 已重算。

## 实机验证（2026-12-18）

- 在真实运行的 MuMu 模拟器（包 `com.funpull.funcube`，1440×2560）中，按修正模型后的 `data/solutions.json` 逐关点击，**Lv1–80 全部 80 关实机通关**（累计 903 步，与求解序列完全一致）；Lv80 通关后方块破裂消散并自动返回标题页。逐关截图与 `results.json` 保存在工作区 `sandbox/impa/device_verify_2026-12-18/`，完整记录见 [`DEVICE_VERIFY_2026-12-18.md`](DEVICE_VERIFY_2026-12-18.md)。
- 实机发现 3 处**仅初始外观与逻辑值不一致**的方块：Lv14 idx4（逻辑 mid=1、外观 big=2）、Lv51 idx6（逻辑 mid=1、外观 small=0）、Lv62 idx10（逻辑 mid=1、外观 small=0）；单击/重置测试确认其逻辑初值均与 `data/levels.json` 一致，无需修改模型或数据。
- 实机确认 MoveBlock 的视觉/点击位置随奇偶位每次有效点击沿 `toward` 移动一格（下一次移回），验证脚本已按奇偶位计算坐标；含 MoveBlock 的 Lv51、Lv52、Lv67–80 终态校验全部通过。

## 结果摘要（修正后）

- **全部 80 关可解**：`data/solutions.json` 保存 80 条点击序列；每一步 `Level.apply` 均为 `checked=true`，
  首次 `win` 出现在最后一步，终态命中目标；累计 **903 步**。
- **最短性**：80 关已在修正后的模型下证明最短（`optimal=true`）：
  - Lv1–39 用 BFS 重新确认最短；
  - 不含 MoveBlock 的关卡（Lv1–50、Lv53–66）转移模型未变，沿用原最短性结果；
  - Lv51/52/67/68/69/70 用 SAT 精确编码验证 `H=长度-1` UNSAT；Lv71（H=15）、Lv72（H=16）、Lv73（H=22）、Lv76（H=19）
    由 CP-SAT 在修正后的精确模型下验证 INFEASIBLE；Lv75/77/78/79/80 由必要条件下界模型（`compact_lb` / `compact_lb3`）验证 `H=长度-1` INFEASIBLE；
    Lv74 由 `compact_lb3`（K=6）验证 `H=24` INFEASIBLE（25 步最短）。
- **全部 80 关均已证明最短**（`optimal=true`），没有“已验证但未证最短”的关卡。
- **无解关卡**：0。旧 `lean_proof/`、`lean_cert/` 仅作历史记录保留，**不可再引用**。

## GIF 演示

每关一张自动循环 GIF（`gifs/lv01.gif` … `gifs/lv80.gif`）：

- 初始状态停帧 → 逐步播放每次点击；
- 当前点击方块白色描边；
- 状态升高的方块绿色描边并显示 `+1`，状态降低的方块红色描边并显示 `-1`；
- 顶部显示步数、parity 与进度条，终局显示 `WIN`；
- 已证最短关卡页眉为 `最短解 · N 步 · 已证明最短（OPTIMAL）`，其余关卡页眉为 `已验证解 · N 步 · 逐步模拟通过`；
- Lv72.gif（17 步）、Lv73.gif（23 步）、Lv77.gif（28 步）等已重绘为真实解题步骤。

在线总览页：https://carykd.github.io/impa-solutions/gifs.html

## 仓库结构

```text
.
├── index.html / app.js / styles.css / data.js   # 静态回放网站（GitHub Pages 根目录）
├── gifs.html                                    # GIF 总览页
├── gifs/lv01.gif … lv80.gif                     # 80 张步骤 GIF
├── data/
│   ├── levels.json                              # 关卡数据
│   ├── solutions.json                           # 80 条点击序列
│   └── optimal_progress.json                    # 最短性标记与解长记录
├── tools/
│   ├── solver.py                                # 精确模拟器（Level.apply；已修复 MoveBlock bug）
│   ├── verify_all.py                            # 全解模拟器验证（80/80）
│   ├── make_gifs.py                             # 生成 gifs/*.gif
│   ├── strict_audit_progress.py                 # 逐点击 checked/win/终态严格审计
│   └── compact_bound.py / compact_lb*.py / ...  # 下界工具（基于修正后 solver/eff 运行时有效）
├── lean_proof/ · lean_cert/                     # 已撤回的旧“无解证明”历史资料（不可引用）
├── CERTIFICATION.md / RANK_AUDIT.md             # 历史文档（顶部已加撤回说明）
├── CORRECTION_2026-12-18.md                     # 更正说明（根因、证据、修正后结果）
├── RERUN_2026-12-18.md                          # MoveBlock 修复后 1–80 全量重跑与最短性审计
├── DEVICE_VERIFY_2026-12-18.md                  # 1–80 真实游戏实机验证报告
└── README.md
```

## 本地运行

静态网站无构建步骤，可直接打开 `index.html`，或在仓库根目录启动本地 HTTP 服务：

```powershell
python -m http.server 8765
# 浏览器打开 http://127.0.0.1:8765/
```

验证全部解：

```powershell
python tools/verify_all.py
# 输出:
# solutions: 80
# bad: []
# missing: []
```

重新生成 GIF 与 `data.js`：

```powershell
python tools/make_gifs.py --out gifs
# data.js 由 sandbox/impa/web/build_data.py 生成：
# python web/build_data.py --data-dir <repo>/data --out <repo>/data.js
```

## 全部 80 关索引

<details>
<summary>点击展开 Lv1–Lv80 状态、长度、回放与 GIF 链接</summary>

| 关卡 | 状态 | 长度 | 交互回放 | GIF |
|---:|---|---:|---|---|
| 1 | 最短解（已证） | 1 | [回放](https://carykd.github.io/impa-solutions/#level=1) | [GIF](gifs/lv01.gif) |
| 2 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=2) | [GIF](gifs/lv02.gif) |
| 3 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=3) | [GIF](gifs/lv03.gif) |
| 4 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=4) | [GIF](gifs/lv04.gif) |
| 5 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=5) | [GIF](gifs/lv05.gif) |
| 6 | 最短解（已证） | 3 | [回放](https://carykd.github.io/impa-solutions/#level=6) | [GIF](gifs/lv06.gif) |
| 7 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=7) | [GIF](gifs/lv07.gif) |
| 8 | 最短解（已证） | 3 | [回放](https://carykd.github.io/impa-solutions/#level=8) | [GIF](gifs/lv08.gif) |
| 9 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=9) | [GIF](gifs/lv09.gif) |
| 10 | 最短解（已证） | 3 | [回放](https://carykd.github.io/impa-solutions/#level=10) | [GIF](gifs/lv10.gif) |
| 11 | 最短解（已证） | 2 | [回放](https://carykd.github.io/impa-solutions/#level=11) | [GIF](gifs/lv11.gif) |
| 12 | 最短解（已证） | 3 | [回放](https://carykd.github.io/impa-solutions/#level=12) | [GIF](gifs/lv12.gif) |
| 13 | 最短解（已证） | 3 | [回放](https://carykd.github.io/impa-solutions/#level=13) | [GIF](gifs/lv13.gif) |
| 14 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=14) | [GIF](gifs/lv14.gif) |
| 15 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=15) | [GIF](gifs/lv15.gif) |
| 16 | 最短解（已证） | 3 | [回放](https://carykd.github.io/impa-solutions/#level=16) | [GIF](gifs/lv16.gif) |
| 17 | 最短解（已证） | 5 | [回放](https://carykd.github.io/impa-solutions/#level=17) | [GIF](gifs/lv17.gif) |
| 18 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=18) | [GIF](gifs/lv18.gif) |
| 19 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=19) | [GIF](gifs/lv19.gif) |
| 20 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=20) | [GIF](gifs/lv20.gif) |
| 21 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=21) | [GIF](gifs/lv21.gif) |
| 22 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=22) | [GIF](gifs/lv22.gif) |
| 23 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=23) | [GIF](gifs/lv23.gif) |
| 24 | 最短解（已证） | 6 | [回放](https://carykd.github.io/impa-solutions/#level=24) | [GIF](gifs/lv24.gif) |
| 25 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=25) | [GIF](gifs/lv25.gif) |
| 26 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=26) | [GIF](gifs/lv26.gif) |
| 27 | 最短解（已证） | 12 | [回放](https://carykd.github.io/impa-solutions/#level=27) | [GIF](gifs/lv27.gif) |
| 28 | 最短解（已证） | 11 | [回放](https://carykd.github.io/impa-solutions/#level=28) | [GIF](gifs/lv28.gif) |
| 29 | 最短解（已证） | 9 | [回放](https://carykd.github.io/impa-solutions/#level=29) | [GIF](gifs/lv29.gif) |
| 30 | 最短解（已证） | 6 | [回放](https://carykd.github.io/impa-solutions/#level=30) | [GIF](gifs/lv30.gif) |
| 31 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=31) | [GIF](gifs/lv31.gif) |
| 32 | 最短解（已证） | 8 | [回放](https://carykd.github.io/impa-solutions/#level=32) | [GIF](gifs/lv32.gif) |
| 33 | 最短解（已证） | 6 | [回放](https://carykd.github.io/impa-solutions/#level=33) | [GIF](gifs/lv33.gif) |
| 34 | 最短解（已证） | 4 | [回放](https://carykd.github.io/impa-solutions/#level=34) | [GIF](gifs/lv34.gif) |
| 35 | 最短解（已证） | 8 | [回放](https://carykd.github.io/impa-solutions/#level=35) | [GIF](gifs/lv35.gif) |
| 36 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=36) | [GIF](gifs/lv36.gif) |
| 37 | 最短解（已证） | 8 | [回放](https://carykd.github.io/impa-solutions/#level=37) | [GIF](gifs/lv37.gif) |
| 38 | 最短解（已证） | 6 | [回放](https://carykd.github.io/impa-solutions/#level=38) | [GIF](gifs/lv38.gif) |
| 39 | 最短解（已证） | 9 | [回放](https://carykd.github.io/impa-solutions/#level=39) | [GIF](gifs/lv39.gif) |
| 40 | 最短解（已证） | 11 | [回放](https://carykd.github.io/impa-solutions/#level=40) | [GIF](gifs/lv40.gif) |
| 41 | 最短解（已证） | 8 | [回放](https://carykd.github.io/impa-solutions/#level=41) | [GIF](gifs/lv41.gif) |
| 42 | 最短解（已证） | 11 | [回放](https://carykd.github.io/impa-solutions/#level=42) | [GIF](gifs/lv42.gif) |
| 43 | 最短解（已证） | 14 | [回放](https://carykd.github.io/impa-solutions/#level=43) | [GIF](gifs/lv43.gif) |
| 44 | 最短解（已证） | 17 | [回放](https://carykd.github.io/impa-solutions/#level=44) | [GIF](gifs/lv44.gif) |
| 45 | 最短解（已证） | 16 | [回放](https://carykd.github.io/impa-solutions/#level=45) | [GIF](gifs/lv45.gif) |
| 46 | 最短解（已证） | 21 | [回放](https://carykd.github.io/impa-solutions/#level=46) | [GIF](gifs/lv46.gif) |
| 47 | 最短解（已证） | 20 | [回放](https://carykd.github.io/impa-solutions/#level=47) | [GIF](gifs/lv47.gif) |
| 48 | 最短解（已证） | 23 | [回放](https://carykd.github.io/impa-solutions/#level=48) | [GIF](gifs/lv48.gif) |
| 49 | 最短解（已证） | 10 | [回放](https://carykd.github.io/impa-solutions/#level=49) | [GIF](gifs/lv49.gif) |
| 50 | 最短解（已证） | 12 | [回放](https://carykd.github.io/impa-solutions/#level=50) | [GIF](gifs/lv50.gif) |
| 51 | 最短解（已证） | 7 | [回放](https://carykd.github.io/impa-solutions/#level=51) | [GIF](gifs/lv51.gif) |
| 52 | 最短解（已证） | 9 | [回放](https://carykd.github.io/impa-solutions/#level=52) | [GIF](gifs/lv52.gif) |
| 53 | 最短解（已证） | 24 | [回放](https://carykd.github.io/impa-solutions/#level=53) | [GIF](gifs/lv53.gif) |
| 54 | 最短解（已证） | 22 | [回放](https://carykd.github.io/impa-solutions/#level=54) | [GIF](gifs/lv54.gif) |
| 55 | 最短解（已证） | 13 | [回放](https://carykd.github.io/impa-solutions/#level=55) | [GIF](gifs/lv55.gif) |
| 56 | 最短解（已证） | 11 | [回放](https://carykd.github.io/impa-solutions/#level=56) | [GIF](gifs/lv56.gif) |
| 57 | 最短解（已证） | 20 | [回放](https://carykd.github.io/impa-solutions/#level=57) | [GIF](gifs/lv57.gif) |
| 58 | 最短解（已证） | 20 | [回放](https://carykd.github.io/impa-solutions/#level=58) | [GIF](gifs/lv58.gif) |
| 59 | 最短解（已证） | 15 | [回放](https://carykd.github.io/impa-solutions/#level=59) | [GIF](gifs/lv59.gif) |
| 60 | 最短解（已证） | 22 | [回放](https://carykd.github.io/impa-solutions/#level=60) | [GIF](gifs/lv60.gif) |
| 61 | 最短解（已证） | 19 | [回放](https://carykd.github.io/impa-solutions/#level=61) | [GIF](gifs/lv61.gif) |
| 62 | 最短解（已证） | 21 | [回放](https://carykd.github.io/impa-solutions/#level=62) | [GIF](gifs/lv62.gif) |
| 63 | 最短解（已证） | 18 | [回放](https://carykd.github.io/impa-solutions/#level=63) | [GIF](gifs/lv63.gif) |
| 64 | 最短解（已证） | 25 | [回放](https://carykd.github.io/impa-solutions/#level=64) | [GIF](gifs/lv64.gif) |
| 65 | 最短解（已证） | 8 | [回放](https://carykd.github.io/impa-solutions/#level=65) | [GIF](gifs/lv65.gif) |
| 66 | 最短解（已证） | 9 | [回放](https://carykd.github.io/impa-solutions/#level=66) | [GIF](gifs/lv66.gif) |
| 67 | 最短解（已证） | 11 | [回放](https://carykd.github.io/impa-solutions/#level=67) | [GIF](gifs/lv67.gif) |
| 68 | 最短解（已证） | 18 | [回放](https://carykd.github.io/impa-solutions/#level=68) | [GIF](gifs/lv68.gif) |
| 69 | 最短解（已证） | 10 | [回放](https://carykd.github.io/impa-solutions/#level=69) | [GIF](gifs/lv69.gif) |
| 70 | 最短解（已证） | 12 | [回放](https://carykd.github.io/impa-solutions/#level=70) | [GIF](gifs/lv70.gif) |
| 71 | 最短解（已证） | 16 | [回放](https://carykd.github.io/impa-solutions/#level=71) | [GIF](gifs/lv71.gif) |
| 72 | 最短解（已证） | 17 | [回放](https://carykd.github.io/impa-solutions/#level=72) | [GIF](gifs/lv72.gif) |
| 73 | 最短解（已证） | 23 | [回放](https://carykd.github.io/impa-solutions/#level=73) | [GIF](gifs/lv73.gif) |
| 74 | 最短解（已证） | 25 | [回放](https://carykd.github.io/impa-solutions/#level=74) | [GIF](gifs/lv74.gif) |
| 75 | 最短解（已证） | 24 | [回放](https://carykd.github.io/impa-solutions/#level=75) | [GIF](gifs/lv75.gif) |
| 76 | 最短解（已证） | 20 | [回放](https://carykd.github.io/impa-solutions/#level=76) | [GIF](gifs/lv76.gif) |
| 77 | 最短解（已证） | 28 | [回放](https://carykd.github.io/impa-solutions/#level=77) | [GIF](gifs/lv77.gif) |
| 78 | 最短解（已证） | 25 | [回放](https://carykd.github.io/impa-solutions/#level=78) | [GIF](gifs/lv78.gif) |
| 79 | 最短解（已证） | 25 | [回放](https://carykd.github.io/impa-solutions/#level=79) | [GIF](gifs/lv79.gif) |
| 80 | 最短解（已证） | 26 | [回放](https://carykd.github.io/impa-solutions/#level=80) | [GIF](gifs/lv80.gif) |

</details>

## 说明

- 模型基准为 `tools/solver.py` 中的 `Level.apply`；点击序列使用 0-based 方块编号。
- 历史证明文档与 Lean 证书已撤回，仅保留作历史记录；当前结论以 `data/*.json`、`tools/verify_all.py` 与 `CORRECTION_2026-12-18.md` 为准。
