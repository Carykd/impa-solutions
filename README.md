# IMPA Solutions · Lv1–80 最短解与逐步演示

IMPA 第 1–80 关的解题步骤整理与展示：包含可交互回放的静态网页、每关点击过程 GIF、全部最短解数据，以及无解关卡（Lv72/Lv73）和最短性的可复现证明材料。

## 在线查看

- **交互式回放网站**：https://carykd.github.io/impa-solutions/
- **GIF 步骤总览**：https://carykd.github.io/impa-solutions/gifs.html
- **GitHub 仓库**：https://github.com/Carykd/impa-solutions

## 结果摘要

- **可解关卡 78 / 80**：`solutions.json` 保存了全部 78 条点击序列；每一步 `Level.apply` 均为 `checked=true`，首次 `win` 出现在最后一步且终态命中目标。
- **全部最短（OPTIMAL）**：78 条解均已证明不存在更短合法序列（`optimal=true`），总解长 **870 步**。
  - 大多数关卡由精确时间步 CP-SAT/SAT 模型在 `H=当前长度-1` 返回 `INFEASIBLE/UNSAT` 证明；
  - Lv74/77/78/79 由必要条件下界模型 `compact_bound.py` 证明 `H=当前长度-1` 不可行；
  - Lv75/80 由带 K=4 尾部位置与局部后缀状态反向模拟的 `compact_lb3.py` 证明 `H=当前长度-1` 不可行。
- **无解关卡 2 / 80**：Lv72、Lv73 在当前精确模型下任意有限长度均不可达；Lean 4.37 已形式化证明 `level72_no_verified_seq`、`level73_no_verified_seq`（无 `sorry`，证书在 `lean_cert/`），详见 [`CERTIFICATION.md`](CERTIFICATION.md)。

## GIF 演示

每关一张自动循环 GIF（`gifs/lv01.gif` … `gifs/lv80.gif`）：

- 初始状态停帧 → 逐步播放每次点击；
- 当前点击方块白色描边；
- 状态升高的方块绿色描边并显示 `+1`，状态降低的方块红色描边并显示 `-1`；
- 顶部显示步数、parity 与进度条，终局显示 `WIN`；
- Lv72/Lv73 为「无解（已证明）」海报 GIF。

在线总览页：https://carykd.github.io/impa-solutions/gifs.html

## 仓库结构

```text
.
├── index.html / app.js / styles.css / data.js   # 静态回放网站（GitHub Pages 根目录）
├── gifs.html                                    # GIF 总览页
├── gifs/lv01.gif … lv80.gif                     # 80 张步骤 GIF
├── data/
│   ├── levels.json                              # 关卡数据（来源：solver.py / levels.json）
│   ├── solutions.json                           # 78 条最短解序列
│   └── optimal_progress.json                    # 最优性标记与逐关证明记录
├── tools/
│   ├── solver.py                                # 精确模拟器（Level.apply）
│   ├── verify_all.py                            # 全解模拟器验证
│   ├── strict_audit_progress.py                 # 逐点击 checked/win/终态严格审计
│   ├── compact_bound.py / compact_lb.py / compact_lb3.py  # 必要条件下界证明模型
│   ├── validate_compact3.py / check_abstract.py # 抽象约束对真实解的交叉验证
│   ├── confirm_lb.py                            # 复现最后 6 关的 INFEASIBLE 结果
│   └── make_gifs.py                             # 生成 gifs/*.gif 的脚本
├── lean_proof/                                  # Lean 4 形式化无解证明源码
├── lean_cert/lv72.cert / lv73.cert              # Lean 证明检查证书
├── CERTIFICATION.md                             # 全 80 关审计与最短性证明
└── RANK_AUDIT.md                                # 历史事件顺序抽象审计记录
```

## 本地运行

静态网站无构建步骤，可直接打开 `index.html`，或在仓库根目录启动本地 HTTP 服务：

```powershell
python -m http.server 8765
# 浏览器打开 http://127.0.0.1:8765/
```

验证全部解与严格审计（需要安装 `requirements.txt` 中的依赖；`verify_all.py` 只需要标准库）：

```powershell
python tools/verify_all.py
# 输出:
# solutions: 78
# bad: []
# missing: [72, 73]

python tools/strict_audit_progress.py
# 输出:
# entries 78 bad []
# nonoptimal []

python tools/confirm_lb.py
# 复现 Lv74/75/77/78/79/80 在 H=最优长度-1 的 INFEASIBLE 证明
```

重新生成 GIF：

```powershell
python tools/make_gifs.py --out gifs
```

## 全部 80 关索引

<details>
<summary>点击展开 Lv1–Lv80 状态、最短长度、回放与 GIF 链接</summary>

| 关卡 | 状态 | 最短长度 | 交互回放 | GIF |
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
| 51 | 最短解（已证） | 10 | [回放](https://carykd.github.io/impa-solutions/#level=51) | [GIF](gifs/lv51.gif) |
| 52 | 最短解（已证） | 11 | [回放](https://carykd.github.io/impa-solutions/#level=52) | [GIF](gifs/lv52.gif) |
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
| 72 | 无解（已证） | — | [说明](https://carykd.github.io/impa-solutions/#level=72) | [GIF](gifs/lv72.gif) |
| 73 | 无解（已证） | — | [说明](https://carykd.github.io/impa-solutions/#level=73) | [GIF](gifs/lv73.gif) |
| 74 | 最短解（已证） | 25 | [回放](https://carykd.github.io/impa-solutions/#level=74) | [GIF](gifs/lv74.gif) |
| 75 | 最短解（已证） | 24 | [回放](https://carykd.github.io/impa-solutions/#level=75) | [GIF](gifs/lv75.gif) |
| 76 | 最短解（已证） | 20 | [回放](https://carykd.github.io/impa-solutions/#level=76) | [GIF](gifs/lv76.gif) |
| 77 | 最短解（已证） | 31 | [回放](https://carykd.github.io/impa-solutions/#level=77) | [GIF](gifs/lv77.gif) |
| 78 | 最短解（已证） | 26 | [回放](https://carykd.github.io/impa-solutions/#level=78) | [GIF](gifs/lv78.gif) |
| 79 | 最短解（已证） | 23 | [回放](https://carykd.github.io/impa-solutions/#level=79) | [GIF](gifs/lv79.gif) |
| 80 | 最短解（已证） | 26 | [回放](https://carykd.github.io/impa-solutions/#level=80) | [GIF](gifs/lv80.gif) |

</details>

## 说明

- 模型基准为 `tools/solver.py` 中的 `Level.apply`；点击序列使用 0-based 方块编号。
- 证明与审计细节见 [`CERTIFICATION.md`](CERTIFICATION.md)；Lean 工程源码在 `lean_proof/`，构建方式见该目录 `README.md`。
