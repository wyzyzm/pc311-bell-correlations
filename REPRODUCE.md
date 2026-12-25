# 复现指南 · Reproduction

请在仓库根目录运行。建议使用 Python 3.10 或以上版本，保持断言启用。除光学模拟外，下列 Python 验证只用标准库。光学模拟另需 NumPy。所有源码和论文可直接查阅，无需安装 Lean。

## 文件完整性

~~~sh
python -X utf8 verify_files.py
~~~

根目录 SHA256SUMS.txt 覆盖本发布版中除清单自身以外的全部跟踪文件。Git 属性保留原始字节，以便跨平台校验。若使用编辑器重新保存了文件，换行变化也会改变校验值。

原始证明包的 README.md 在这里名为 [PROOFS.md](PROOFS.md)，原校验清单为 [ORIGINAL_SHA256SUMS.txt](ORIGINAL_SHA256SUMS.txt)。原清单中的 README.md 指 PROOFS.md。原证明包的 62 项校验在整理时逐项匹配。补充材料位于 Supplement。原始抽签稿与补充包中对应文本逐字节一致，保留在 Prediction/original。

## 有限复算 · Python

~~~sh
python -X utf8 Noise/check.py
python -X utf8 Prediction/check.py
python -X utf8 Finite/verify_finite.py
python -X utf8 Prediction/optics/check.py
python -X utf8 Supplement/memory_game/verify.py
python -X utf8 Supplement/memory_game/verify_erasure.py
python -X utf8 Supplement/Pstar/verify.py
~~~

整理时上述七个入口均已在 Windows、Python 3.13 环境运行成功，光学程序使用 NumPy 2.5.5。原材料的运行结果保存在 [Verification](Verification) 和 [Supplement/memory_game/checks.txt](Supplement/memory_game/checks.txt)。浮点末位可能随平台产生差异。脚本不会验证一般极限定理。

## Lean 4

仓库提供源码和版本锁。使用 Lean 4.19.0、Git、elan 与匹配的 Mathlib。首次构建需要网络和磁盘空间。进入 Lean 目录后运行以下命令。

~~~sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[构建记录](Lean/logs/build.txt)与[公理记录](Lean/logs/axioms.txt)来自原证明包。共列出 15 个项目模块和 219 个公开声明，包含一条不依赖任何公理的声明。发布整理时检查了源码与记录，未独立重建 Lean。仓库不含离线工具链。请参照 [Lean/README.md](Lean/README.md) 区分形式化定理和文章证明。

## Reading the checks

Run commands from the repository root with Python 3.10 or later and assertions enabled. Only the optics script needs NumPy. The seven Python entry points were rerun for this publication. The Lean logs are supplied build records. Lean was not rebuilt during packaging. The original root README and hash list are preserved as PROOFS.md and ORIGINAL_SHA256SUMS.txt.
