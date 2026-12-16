# Two swaps per check

**16 December 2026 update.** The [complement decoding proof](lean-complement/README.md) gives a conditional lower bound with exponent **0.00527** for approximate stabilizer rank. Lean checked the implication from [explicit geometric assumptions](lean-complement/Geometry.md). Deriving those assumptions from the planar ATG results remains open in Lean. The original two-swaps draft and its checks appear below.

[Proof draft (PDF)](ATG-stabilizer-rank.pdf) · [LaTeX source](note.tex) · [Numerical results](experiment.txt) · [Exact checks](certificate.txt)

**Research draft, 15 December 2026. Independent review pending.** How many stabilizer states are needed to approximate a tensor power of the magic state T? This note groups two swaps into a single parity check, then studies how to reconstruct a projector from noisy columns. It proposes a lower bound with base-two exponent 0.003845, conditional on the Arithmetic Tensor Geometry results cited in the draft.

The finite tests cover the phase identities, a one-group state calculation, and the scalar inequalities for the proposed exponent. They do not certify the full argument or establish priority. The bound concerns the size of a stabilizer representation. No simulation speedup follows from it.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The recorded run used CPython 3.12.16, NumPy 2.3.5 and SciPy 1.17.0 on CPU. No training, external data or GPU is needed. Run from a writable copy of this folder.

```sh
python certificate.py
python -m pip install numpy scipy
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python direct.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python experiment.py
```

The experiment overwrites geometry.csv, conditioning.csv and pilot.csv. The included text files contain the recorded console outputs. Small floating-point differences across platforms are expected.

## What the checks cover

- certificate.py uses exact arithmetic for the rate inequalities in equations (2) and (7). It enumerates the single and paired identities around (4) and checks block counting for L from 1 to 12. The denominator in the printed improvement is 561/162500.
- direct.py evaluates equation (5) on full 12-qubit vectors. The common normalization is 32 after restricting the two controls and applying the Hadamards. The syndrome is fixed and its scalar is omitted on both sides. Two ideal cases and 38 coherent perturbations cover both syndromes.
- experiment.py uses a sparse fault expansion of a 24-qubit vector in a 256-dimensional Bell basis. No claim about actual circuit simulation cost follows. Random seed 261222763 gives 24 replications with nested sets of one, two and four trials. The small instance deliberately uses different code and protection parameters from the asymptotic construction.
- geometry.csv is an exploratory numerical search over group sizes. The draft gives an argument only for the two-pair construction. The optimizer supplies no global optimality certificate.
- pilot.csv records the five methods at each of 72 settings. accepted counts the number of labels selected by the first-success procedure. qr_rank and svd_rank are the two ranks of the same joined matrix, repeated across the five rows. Relative Frobenius error is measured against U, op_norm measures W, and identity_residual measures the scaled projector discrepancy.
- conditioning.csv gives the ratio of the largest to smallest retained singular value and three coefficient norms for W = VC. The selected method clips the reconstructed singular values at one. The capped inverse method caps reciprocal singular values of V at four. These are different operations. Coefficient norms bound error amplification for fixed C only.
- All five methods have access to the target for reconstruction. The question is how well a constrained linear map can represent that target and how much it can amplify noise. This is an existence argument, with no deployable decoder claimed.

## Rebuild the PDF

The archive includes the TeX source and the optional page header script. With TeX Live including Latin Modern, amsmath, amssymb, booktabs, xcolor, geometry, microtype and hyperref installed, run the following.

```sh
pdflatex -halt-on-error note.tex
pdflatex -halt-on-error note.tex
python -m pip install pypdf reportlab
python finish.py
```

The last step adds the header and footer. It expects the source to typeset to six A4 pages. Links to the ATG manuscript, the two main comparison papers and project context appear in the note.
