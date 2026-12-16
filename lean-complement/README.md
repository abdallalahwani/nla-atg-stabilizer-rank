# Complement decoding for approximate stabilizer rank

**Conditional Lean result · 16 December 2026**

For all positive integers n and real errors 0 ≤ δ < 1, the theorem `Projector.Fold.complement_bound` in [Complement.lean](Complement.lean) gives

```math
\chi_\delta(T^{\otimes n}) \ge (1-\delta^2)\,2^{(527/100000)n}.
```

Here χ counts stabilizer terms in a complex linear expansion with Euclidean approximation error at most δ. Coefficients may vary freely. The upstream `Ray` definition uses an affine support and a quadratic phase modulo four. The target is the normalized T magic state to the n-th tensor power.

**What remains open in Lean.** The theorem takes an explicit argument supplying `Projector.Fold.Geometry (2400*k) (81*k)` for every positive k. The code does not construct this family from the planar spectral and correlation input in the literature. [Geometry.md](Geometry.md) describes the proposed mathematical bridge. In particular, the even-mask Pauli network estimate and tripartite stabilizer cost are external. Proofs using a previous geometric interface do not automatically supply this one.

## How much is gained?

| Comparison | Exponent |
| --- | ---: |
| Earlier [two-swaps draft](https://github.com/abdallalahwani/nla-atg-stabilizer-rank/blob/aea45c9a18a1f0c55b6439a72a229fa9a3322b1a/note.tex) | 0.003845 |
| [Anticommuting Pauli preprint, Theorem 1](https://github.com/Este1ario/quantum-preprints/blob/77fa59bb3fc4d72a0a94f840d0c66f30bbd37d5b/papers/2026-12-16-stabilizer-methods/rank/encoding.tex#L38-L60) | 0.0052 |
| Source threshold with that paper's fixed numerical choices | Between 0.0052089 and 0.005209 |
| Complement decoding with the geometry input above | **0.00527** |

A larger exponent gives a stronger lower bound. At the same n and δ the two right-hand sides for 0.00527 and 0.0052 differ by a factor of 2^(0.00007 n). The exponent increases by 7/520, or 1.34615… percent. Lean checks an interval for this percentage and the fixed-parameter source comparison. This comparison leaves open the effect of reoptimizing other approaches, equivalence of geometric hypotheses, and publication priority. It gives no runtime measurement.

## What changes in the argument?

The Pauli preprint uses pair projections and single-qubit tests to control high-weight errors. Here every discarded coordinate participates in an equality check. A word e and its bitwise complement pass exactly the same pair checks. Score the lighter of the two while retaining the original error in the actual amplitudes. On a mask D the possible measured frequencies then lie in a small Hamming ball around zero or its translate by D. Together the two sets cost at most one additional bit in the label count. This makes the all-ones error harmless to this count even though it passes every pair check.

The checked parameters are m = 2400k retained positions, b = 800k discarded pairs, N = m + 2b = 4000k input qubits and r = 81k control bits. Hence r/m = 0.03375. The mask score threshold is 0.0556 times the mask weight. All logarithms used for cost are base two.

1. **Choose a single code.** `choose_code` supplies a binary linear G. Writing w for the weight of Gd, every nonzero d has w ≥ 0.375m. Summed over those d, the quantities 0.914^w and (1+2m/(3w))^(−0.0556w) have upper bounds 2^(−0.02964m) and 2^(−0.00005m), respectively. The proof uses finite averaging and explicit logarithm estimates.
2. **Bound the error.** `pass_small`, `tilted_moment` and `omit_bound` use complement symmetry and a fixed-weight permutation estimate. For folded density p up to 0.2 the key polynomial inequality is (1+2p/3)^3 ((1−p)^2+p²) ≤ 1. Between 0.2 and 0.5 the pair pass probability is at most 0.8. Independent sign randomizations remove cross terms in the second moment, even for coherent errors.
3. **Build the correction.** `rank_filter` preserves the stabilizer-term budget. `corr_block` and `labels_count` control the two balls by 2 · 2^(0.30975w) labels. For odd-weight masks, `even_support` drops one selected coordinate from the code map and expands its phase into two characters. Both characters have the same restricted label after the drop.
4. **Reconstruct and compare.** `reconstruction` gives squared Frobenius error divided by identity size at most 0.03 for suitable random choices. This part uses no geometry. Given the external costs, `geometry_gap` proves the contradiction at small rank. `half` obtains a log-rank lower bound of 21.08k at error 1/20 for all sufficiently large k.
5. **Remove the size restriction.** The tensor-power and fidelity argument in `Grouped.linear_fidelity` absorbs the constant overhead and gives the stated bound at every n ≥ 1. The cutoff in the finite averaging argument is deliberately conservative. The final theorem has no large-n restriction.

## Reproduce the check

Use Python 3.10 or newer and Lean via elan with Lake. From this directory run

```sh
bash verify.sh
```

The script downloads the pinned upstream sources, checks their merged SHA-256, retrieves the Mathlib cache, compiles both modules and invokes Lean's kernel replay tool on each. To use a local upstream tarball, pass its path to the script. Mathlib and Lean dependencies still need to be available. After generating Origin.lean, run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

[verification.txt](verification.txt) is the captured build and replay with Lean 4.29.1 and cached dependencies. The main theorem reports only propext, Classical.choice and Quot.sound. These are the logical dependencies of an implication. The geometry input appears in its type and is printed in full. The local build used a direct Lean search path. The distribution script sets up the equivalent environment through Lake. No upstream source archive, Mathlib cache or compiled module is bundled.

An optional independent matrix check uses NumPy. Run `python3 check_swaps.py` and compare with [swap-tests.txt](swap-tests.txt). It exercises 42 even masks across m = 2, 4, 6. This is a finite check of the matrix identities only.

## Attribution

The Pauli encoding, the two decorated swaps, and the wire routing follow the [December 16 manuscript](https://github.com/Este1ario/quantum-preprints/blob/77fa59bb3fc4d72a0a94f840d0c66f30bbd37d5b/papers/2026-12-16-stabilizer-methods/rank/encoding.tex). The planar assumptions are discussed in [Lu and Ding](https://hexagonmath.org/2612.01599v1). For projector methods and fidelity amplification see [Labib and Russo](https://arxiv.org/abs/2612.22763v1). The code reuses the T phases and adapts the amplification step from the earlier two-swaps formalization. The upstream definitions and general lemmas come from 47 modules of [Unitary Foundation's lean-projector](https://github.com/unitaryfoundation/stabrank-research/tree/639bc593ecc93f4f34983acaf6c1266f64f1c86f/lean-projector). The generated dependency is pinned by both revision and file digest.
