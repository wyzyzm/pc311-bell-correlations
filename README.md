# PC-311 · Bell 关联的操作原理

**Operational principles for the limits of quantum Bell correlations** · [English overview](README.en.md) · [Physics Commons 题目](https://openrsi.foundation/openrsi-physics/#commons/p/PC-311) · [复现指南](REPRODUCE.md)

两位不能通信的参与者，先用完共享黑箱再获知问题，和获知各自的问题后再使用黑箱，能否同样有效地安排未来信息的披露？这里的实验数据都在黑箱调用结束后才生成。这个时间顺序排除了黑箱读取数据的可能，但仍允许它帮助两方协调。

本仓库研究哪些可观测的统计约束或信息处理任务能精确刻画量子 Bell 关联。材料包括研究稿、Lean 4 证明、有限证书及可复算代码。**当前状态为候选解答，尚未经过独立同行评审。** 数学等价定理确定了各原则选取的关联集合。自然界为何遵守这些原则，仍需物理论证。

## 从哪里读起

| 研究问题 | 目标集合 | 材料 |
|---|---|---|
| 调用时机能否改变分期披露的最优信息份额？ | $Q_{\rm qa}$，共同档案版本讨论 $Q_{\rm qc}$ | [主报告 PDF](Prediction/PC311.pdf) · [正文](Prediction/report.md) |
| 有限硬币能否逼近具有任意有限历史的预测核对？ | $Q_{\rm qc}$ | [有限记录 PDF](Finite/PC311_finite.pdf) · [正文](Finite/finite.md) |
| 为什么抽签命中率的下界是一半？ | $Q_{\rm qc}$ | [波形短文 PDF](Noise/PC311_noise_theorem.pdf) · [正文](Noise/noise.md) · [Lean](Lean/PC311/Noise.lean) |
| 黑箱能否提高擦除之后的信号恢复率？ | $Q_{\rm qa}$ | [擦除实验，第 5.3 节给出同规模版本](Supplement/memory_game/擦除与物理解释.md) |
| 信息因果律反例如何被有限牌组检出？ | 排除特定的 $P^\ast$ | [精确证书](Supplement/Pstar/Pstar.md) · [枚举程序](Supplement/Pstar/verify.py) |

$Q_{\rm qa}$ 表示有限维张量积关联的闭包，$Q_{\rm qc}$ 表示对易算符关联。两者在一般有限场景中有别。各行的候选原则单独使用。

## 两条可以分别审查的论证

### 分期披露与条件互信息

裁判暗选双方各一期，检查在已知两边旧消息的条件下，两期新消息共享的信息占总量的比例。主报告第 2 至 3 节在独立点附近取极限，允许双方优化有限数据源规模与本地编码。第 3.1 节给出了使用同分布硬币对的方案。对每种抽查分布，若推迟调用不能提高最优份额的上确界，文稿证明这恰好选出 $Q_{\rm qa}$。固定很小的数据源并无此保证。

### 有限波形与抽签

对有限双体无信号表，波形短文研究以下三者的等价性。

1. 每批有限标签都允许同时校准零均值波形，且相同相对指令具有相同互相关。
2. 所有规定的有理抽签测试命中率至少为 $1/2$。
3. 存在完备实内积空间上的跨方对易投影实现。

核心声明见 [Noise.physical_iff_commuting](Lean/PC311/Noise.lean)、[Lottery.half_iff_commuting](Lean/PC311/Lottery.lean) 和 [Bell.tests_iff_commuting](Lean/PC311/Bell.lean)。每一批的波形长度有有限上界，但允许任意实振幅，且要求对所有有限批次成立。均方非负本身推不出整批校准相容性。

[Lean 证明范围](Lean/README.md) 列明了形式化边界。实空间与复空间的转换、一般测量的扩张，以及两份长文和擦除实验的全部分析步骤，均未纳入同一个端到端 Lean 定理。

## 一个可直接复算的例子

对 [Pompili 与 Weilenmann 的概率表，式 (4)](https://arxiv.org/abs/2610.06604v2)，两副各 15 张的牌给出 $W=899/1800<1/2$。在另一项双端口擦除实验中，无辅助最优保留率为 $(50+4\sqrt{65})/200$，使用该表的一种直接路由方案达到 $33/80$。这些数值属于不同实验。完整权重见[擦除实验第 6 节](Supplement/memory_game/擦除与物理解释.md)。

## 复核与来源

~~~sh
python -X utf8 verify_files.py
python -X utf8 Noise/check.py
python -X utf8 Supplement/memory_game/verify_erasure.py
~~~

完整命令、依赖和日志说明见[复现指南](REPRODUCE.md)。[证明包原始说明](PROOFS.md)保留了原交付时的目录说明。还可查阅[最初的抽签规则](Prediction/original/PC-311.md)、[存储器比较推导](Supplement/memory_game/推导.md)、[光学分析](Prediction/optics/physics.md)及[原题快照](Prediction/original/problem.json)。

研究与整理过程中使用了 AI 辅助。仓库独立于 Physics Commons 官方评审。引用时请标注具体文稿及提交版本。文献优先权尚未核定。
