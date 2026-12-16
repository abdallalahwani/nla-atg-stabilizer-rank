# The unformalized geometric step

The proofs in Complement.lean use the fields of `Projector.Fold.Geometry`. This note gives the intended construction from the planar assumptions in the [Pauli preprint](https://github.com/Este1ario/quantum-preprints/blob/77fa59bb3fc4d72a0a94f840d0c66f30bbd37d5b/papers/2026-12-16-stabilizer-methods/rank/encoding.tex#L51-L92). This is a mathematical argument for review. Lean has checked the implication **from** the fields. It has not checked this construction.

## Coordinates and costs

Take m even, q = m/2, and r control bits. Let Γ₁,…,Γₘ be pairwise anticommuting Hermitian Paulis on q qubits, for instance the Jordan–Wigner X and Y strings. Their binary pairing matrix is the all-ones matrix plus the identity. This matrix is invertible in even dimension. The commuting operators Pⱼ = Γⱼ ⊗ Γⱼ are independent. Choose a Clifford eigenbasis Bξ with Pⱼ eigenvalue (−1)^ξⱼ. Write Pₑ for the product of the selected doubles.

Interpret a triangle F as a matrix with column ξ equal to the sum over controls a of F(a,ξ) |a⟩ Bξ. The control goes to A, the two halves of Bξ to A and B, and the column label to O. A rectangle X has (a,a+d) block diagonal in the B basis, with entries X(d,a,ξ). In these coordinates `join F G` is precisely the first matrix times the adjoint of the second. The array `Iden` is identity of size 2^(m+r). Unitary invariance gives `rel X` = squared Frobenius norm divided by that size.

Use the four sites A = (x,y), B = (−x,y), A′ = −A and B′ = −B, with y = √(1−x²) and O the origin. The target has x = 0.6 and width 2.8. An inner arrangement uses x = v = 0.575 for the two source triangles or x = u = 0.8 for the correction rectangle, scaled by η = 10^(−6). The diagonal identity cost is W₀ = 2(m+r).

Assume the compatible family of planar logarithmic costs with the diagonal, restriction, sum and shared-label correlation laws stated in that manuscript. Take H on nonzero arrays to be the supremum target cost. Assign H(0) = 0 by convention. At the inner source use P equal to the supremum of 2 raised to the triangle cost divided by η(1+v), allowing either the triangle or its reflected conjugate. Use Q defined analogously for the inner correction rectangle with divisor 2.8η. Set P(0) = Q(0) = 0. The nonzero costs are bounded above by routing all indices from a single auxiliary site. They are bounded below by the cost of a scalar restriction. The sum law gives subadditivity of P and Q by taking suprema, and gives `fold` by summing two prices at the target. Zero arguments are covered by restriction and local sign changes.

## Source and transport

A stabilizer ray on the joint (a,ξ) register remains a stabilizer ray after copying ξ and applying the eigenbasis Clifford to the copy. The tripartite stabilizer normal form decomposes the result under local Cliffords into local states, EPR pairs and GHZ triples. Charge v per outer qubit and 1−v per central qubit. This covers the outer distance 2v, the radial distance 1 and the triangle width 1+v. The total before scaling is v(m+r) + (1−v)m = m+vr. This gives `ray`.

Construct both source triangles, conjugating the second, then contract at O. Moving each output qubit from an inner site to its corresponding target site costs

```math
\sqrt{1-2\eta(0.6v+0.8\sqrt{1-v^2})+\eta^2}.
```

There are W₀ such qubits. The analogous formula with u applies to the correction. Taking a supremum after adding these wire costs gives `glue` and `move`. No invariance of the spectral family under rescaling is required.

## Even-mask cost

The main external estimate is `evenBlock`. Its role is to bound one control difference with arbitrary Fourier coefficients. Let D = Gd have even weight w and support S. The phase in `direction` is ω raised to |ξ+Ga|−|ξ+G(a+d)| with ω = exp(iπ/4). Comparing one coordinate at a time, this matrix equals, up to a scalar depending on a and d,

```math
P_{(Ga)\cap D}\prod_{j\in S}
\left(\frac{1+i}{2} I+\frac{1-i}{2}P_j\right).
```

Here the intersection is coordinatewise binary multiplication. The extra character at frequency e in `Supported` multiplies by Pₑ. Only the restricted label D·e, also coordinatewise, is required to belong to L.

For w > 0 the selected generators span a nondegenerate symplectic space. A local Clifford on each data register identifies it with w/2 qubits. Any outside generator pairs to one with every selected generator, so its projection onto this space is the sum of all selected generators. The projected Pauli is determined up to sign or phase by the restricted label and one outside parity bit. This gives at most 2|L| possible labels.

For A ⊆ S write Q_A = i^(|A| choose 2) times the ordered product of Γⱼ over A. These are the Hermitian Pauli basis on the selected factor. Let U be its swap. The product of the w factors in the display equals

```math
\frac{i^{w/2}}2\left[(1-i)U+(1+i)(Q_S\otimes I)U(Q_S\otimes I)\right].
```

Indeed the coefficients of Q_A ⊗ Q_A, divided by the common factor i^(w/2) 2^(−w/2), are 1 for even |A| and −i for odd |A|. The Hilbert–Schmidt swap expansion gives the constant character. Conjugation by Q_S on one side gives the parity character. This is the two-swap argument of the cited manuscript.

In each branch absorb the fixed decoration into the label-dependent Pauli E. The a-dependent factor is a doubled Pauli Lₐ ⊗ Lₐ up to phase. The identity

```math
(L_a E\otimes L_a E)U = \pm(L_a\otimes I)(E\otimes E)U(L_a\otimes I)
```

lets A apply its own controlled operator while A′, knowing a+d and fixed d, applies the transpose at the opposite endpoint. A sign depending on the row and label goes into the coefficient tensor at O. For each label the unswapped factors and all Fourier coefficients can be combined into an arbitrary tensor at O with the remaining data and controls as indices.

Use auxiliary sites (±0.6,0) at unit inner scale. The two short edges from each auxiliary to nearby corners have length √0.4. The following costs are before multiplication by η.

| Resource | Cost |
| --- | ---: |
| Unswapped indices and controls sent from O | 2(m−w)+2r |
| Four short wires of w/2 qubits | 2w√0.4 |
| Common label sent from O to both auxiliaries | ≤ 1.2(1+log₂ card(L)) |
| Combining two branches at width 2.8 | ≤ 2.8 |

Thus the cost is at most W₀ − 2(1−√0.4)w + 1.2 log₂ |L| + 4. When w = 0 direct routing from O suffices. Exponentiating with the divisor for Q gives the field used by Lean. For odd masks the formal lemma `even_support` reduces to this case and `Geometry.block` absorbs the one-coordinate loss into a conservative constant.

## Correlation

For nonzero X the real part of its normalized Frobenius inner product with identity is

```math
\frac{1+\operatorname{rel}(X)-\operatorname{rel}(X-I)}
{2\sqrt{\operatorname{rel}(X)}}.
```

This lower-bounds the absolute cosine. The assumed planar correlation theorem therefore gives H(X) ≥ W₀ + 5.6 log₂ c for any positive lower bound c on the real cosine. This is `correlate`. Lean takes c = 1/2 when the squared relative error is at most 0.03 and bounds the loss by 6.

## First checks for an independent reviewer

The most important remaining checks are the translation of the Pauli network, including the arbitrary coefficient tensor at O, into the planar cost model, and the use of one compatible family across all site arrangements. The matrix test in this archive verifies small instances of the swap identities only. It cannot certify the spectral input or the network cost.
