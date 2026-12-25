# PC-311　文章与 Lean 证明

推荐先读 Noise/PC311_noise_theorem.pdf。它用有限条经典电压波形解释交接稿的抽签，并有直接对应的 Lean 等价定理。随后可读 Prediction/PC311.pdf 与 Finite/PC311_finite.pdf，了解调用时机、分期预测、有限误差与反例。三篇均附可编辑的 Markdown 及 HTML。

| 目录 | 内容 |
|---|---|
| Noise | 4 页新稿《用有限噪声波形解释 Bell 抽签》及四路电压复算 |
| Prediction | 11 页主报告，original 里保留原交接包的四个文件 |
| Finite | 9 页补篇、硬币配对、整数权重和证书 |
| Lean | 证明源码、版本锁、公开定理索引、检查程序及构建记录 |
| Verification | 数值复核输出及文章文件检查记录 |
| Offline | 仅离线版含 Windows x64 的 Lean 4.19.0、配套数学库缓存和许可证 |

## 核心结果

对任意有限双体无信号表，有限波形校准原则、全部有理抽签至少命中一半、完备实希尔伯特空间上的对易投影实现，三者等价。物理操作只涉及标量互相关和均方。每批 m 个标签，每路最多需要 2(m+1) 个等时样本，允许任意实振幅。等价性不代表自然界必须遵守这条校准公设。

三方等价有完整的 Lean 证明。两份早先报告还包含独立的预测实验和其他分析性结论，只有部分完成形式化。请见 Lean/README.md 的定理表和范围说明。工程没有使用未证占位、私设公理或原生计算信任捷径。

## 复核

从解压目录运行下面的命令。Python 3.10 以上可用，请保留断言。光学数值脚本需要 NumPy，另外三项数值检查与 Lean 构建脚本仅用标准库。

~~~text
python -X utf8 verify_files.py
python -X utf8 Noise/check.py
python -X utf8 Prediction/check.py
python -X utf8 Prediction/optics/check.py
python -X utf8 Finite/verify_finite.py
~~~

离线版另可运行下列命令。在仅源码版下，先按 Lean/README.md 准备固定版本的依赖。

~~~text
python -X utf8 Lean/verify.py
~~~

SHA256SUMS.txt 对除清单自身以外的随包文件逐项校验。复核中产生的缓存与新日志不属于原清单。