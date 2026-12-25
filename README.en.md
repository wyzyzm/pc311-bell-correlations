# PC-311 · Operational principles for Bell correlations

[中文首页](README.md) · [Problem statement](https://openrsi.foundation/openrsi-physics/#commons/p/PC-311) · [Reproduction guide](REPRODUCE.md)

Can two separated parties improve how they disclose future data by waiting until they learn their local questions before using a shared device? The source generates its data only after the parties have finished using the device. The device can coordinate their choices even though it has no access to those data.

This repository collects **candidate solutions and supporting proofs** for finite bipartite nonsignalling scenarios. The manuscripts are in Chinese. The Lean declarations and verification scripts can be inspected independently. The work has not undergone independent peer review. An equivalence theorem characterizes the correlations selected by a postulate. The physical justification of that postulate remains open.

| Manuscript | Scope |
|---|---|
| [Prediction](Prediction/PC311.pdf) | Conditional mutual information in staged disclosure. The finite coin task targets the closure of finite-dimensional tensor-product correlations, $Q_{\rm qa}$. A separate shared-record variant targets commuting correlations, $Q_{\rm qc}$. |
| [Finite records](Finite/PC311_finite.pdf) | Finite coin experiments with increasingly accurate checks on histories of prediction updates. The target is $Q_{\rm qc}$. |
| [Noise calibration](Noise/PC311_noise_theorem.pdf) | Calibration of each finite batch of waveforms, the half-success bound for every rational lottery, and a real commuting projective model are equivalent. |
| [Erasure experiment](Supplement/memory_game/擦除与物理解释.md) | Retention of Fisher information about a weak correlation under packet loss. The comparison concerns optimized performance as resources grow. |
| [Example and certificate](Supplement/Pstar/Pstar.md) | An explicit lottery rejects the behaviour in [Pompili and Weilenmann, Eq. (4)](https://arxiv.org/abs/2610.06604v2). |

## Proof boundary

The [Lean entry point](Lean/PC311/Noise.lean) proves the waveform and lottery equivalences with the real commuting projective model defined in [Bell.lean](Lean/PC311/Bell.lean). The calibration rule requires equal covariance for equal relative words. This assumption does not follow from nonnegative power alone. Each batch is finite, with real amplitudes of unrestricted precision.

The information-processing arguments contain additional analytic steps outside that formalization. See the [scope table](Lean/README.md) and [reproduction guide](REPRODUCE.md). Numerical checks establish finite examples only. This is an independent, AI-assisted research repository. No official endorsement or priority claim is implied.
