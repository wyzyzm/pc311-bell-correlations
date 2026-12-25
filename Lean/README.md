# PC-311 的 Lean 证明

Lean 4.19.0，Windows x64 版在本机的编译标识为 6caaee842e94。Mathlib v4.19.0 固定在 c44e0c8ee63ca166450922a373c7409c5d26b00b，其余依赖见 lake-manifest.json。

## 应从哪里看

先打开 PC311/Noise.lean 的最后两条定理。它们直接引用 PC311/Lottery.lean 和 PC311/Bell.lean 的双向证明。PC311/Power.lean 给出同一抽签的功率分解。PC311.lean 导入整个工程，Audit.lean 列出全部公开定理和引理，逐条运行 #print axioms。

| 目标 | 已检查的主要声明，均在 PC311 命名空间 |
|---|---|
| 有限信号校准与半数界等价 | Noise.physical_iff_half |
| 有限信号校准与实对易投影模型等价 | Noise.physical_iff_commuting |
| 全部有理抽签与实对易投影模型等价 | Lottery.half_iff_commuting |
| 等时波形零均值、互相关、维数界 | Noise.centered、covariance、finite_coordinates |
| 噪声功率、差分功率与命中率 | Power.main_eq、balance、loss_square、calibration_half |
| 牌组求和与共同的多数规则 | Lottery.numerator_eq、grouped、optimal、half_iff_tests |
| 非负实混合、凸分离和紧致性 | Separation.extendStakes、orthant、common |
| 实正定核和对称化 | Kernel.passes_iff、sym_quad、rational_tests_iff_kernel |
| 零长方向、完备化和左平移表示 | GNS.reconstruct、rational_tests_iff_representation |
| 掩码群、字符正交和投影反演 | Walsh.orth₂、decode、encode_decode、Bell.mask_injective |
| 自由积和两地方向 | Bell.lifted_commute、forward、reconstruct、tests_iff_commuting |
| 逐对抽牌、条件多数与半数界 | Deck.grouped_bias、mean_square_identity、half_bound |
| 分组预测、均方下降和正交分期 | Projection.avg_symmetric、mse_minimal、mse_drop、Chain.resolution |
| 错期能量与对易差 | Projection.Resolution.commutator_sq_sharp、leaf_commutator_le |
| 有历史的变号交换与短串 | Swaps.swap_uniform_le、short_error_le |
| 有限误差式（4） | Transfer.Reduction.bound、finite_bound、strict_gap |
| 审核平均分、路径放大、极限 | Scores.single_separation、paths、diagonal、persistent_gap |
| 终止记录的零点击限制与相干读数 | Detector.no_exact_detector、three_point、coherent_probability |
| 有理计算和五副牌证书 | Certificate.four_coin_score、audit_weights、exact_bias、strict_gaps |

## 定义及证明范围

新短文的等价定理没有把逼近、分离、共同填法、完备化或所求等价命题当作公理。Noise.principle 对每批有限标签单独量化有限实数表，定义中没有量子模型。长度取 n 列，每列拆为一正一负两个样本。Calibrated 检查每行能量、相同相对串的互相关及短串读数。给定标签集 S，n 不超过 S 的大小加一。

Lottery.Behaviour 要求非负、归一和双向无信号。两方问题类型非空，定理没有要求它们为无限集，适用于任意非空有限问题集。答案使用各方各自的有限掩码群和 Code。Walsh.bits 从单比特表递归构造任意位长。牌组用有符号有理数 c 表示每个牌位，允许重复。抽牌的未归一化有符号对权为 q 乘两个 c 的乘积，归一化分母为所有有序对权的绝对值之和。只有正总质量参加半数检验。相同牌组可把外层权重相加。物理短文第 2 节解释它和直接用抽牌概率的转换。

Bell.Realization 是完备实内积空间、单位向量和两族对易投影分解。量子表约束逐格写成实内积。Lean 的三方等价针对这个定义。与复空间的互换、从一般 POVM 到投影的扩张、对每个设置独立重新编码及删掉补零输出没有单独形式化。

早先两份报告的结果按下列边界使用。

- Deck 的一般几何分解以单位范数、逐对内积及短串一致性为前提。新稿 Power 模块直接使用上述有理抽签与校准数据。
- Transfer.finite_bound 从每对牌的化简记录和每个短串的核对出发证明式（4）。Reduction 的生成规则为精确算符恒等、一次受审核的相邻交换和传递。没有形式化自动把任意文字化简算法变成这种记录的程序。
- Scores.diagonal 假设每个固定深度最终满足替代上界。paths 从各路径的平方误差及路径权重推出总误差。原补篇第 3 至 5 节的有限字极限、正态分箱与公平硬币逼近、分块替代及原调用时间原则的整条等价证明仍属文章推导。单一平均分的配方和严格间隙已证明，尚未把所有披露方案和该总等价接合。
- 主报告的条件互信息版 Q_qa 定理、共同高斯档案的完整操作等价还没有端到端 Lean 证明。Detector 从非负终止记录权重和可求和性得到精确探测器矛盾，给出两张具体表、似然乘积界、三点引理和相干公式。一般随机协议到记录权重的测度论转换、零点的量子电路与完整渐近最优误差定理未全部形式化。
- 具体证书用内核归约。四枚硬币、五副牌及外点的有理计算与原始数字相连。almost-quantum 矩阵正定性、统计样本量和扰动配对等其余项目由随附复核程序检查。

## 从源码复建

**Windows 离线包** 在解压目录中运行下列命令。建议解压到较短路径，预留约 6 GB 空间。需要 Python 3.10 或更高版本。Lean 复建脚本仅用标准库，无需 Git 或联网。首次运行会在 Lean/.runtime 内展开随包工具链及预编译的数学库。

~~~text
python -X utf8 Lean/verify.py
~~~

每次运行都会在 Lean/run-logs 里新建独立的输出目录，从零编译 15 个项目模块、总入口并审计全部公开定理。程序核对公理白名单及每一条声明是否都有输出。打包前一次成功记录在 logs/build.txt 和 logs/axioms.txt。源码包不含运行时文件和项目编译产物。

**仅源码包** 使用安装了 elan 与 Git 的环境，进入 Lean 目录后执行下列命令。首次需要下载固定版本的工具链和依赖。可用标准 Lake 构建，也可在依赖就绪后运行核对脚本。

~~~text
lake exe cache get
lake build
lake env lean Audit.lean
python -X utf8 verify.py
~~~

本次复建以随包 Windows 离线环境为准。联网环境的 Git 拉取流程受本机网络影响，未作为本次成功验证的依据。离线包使用官方工具链与 mathlib 的预编译依赖，未把这些依赖全部从源代码重新引导编译。审计范围为本工程声明，不声称已验证编译器、外部数学库或物理假设本身。