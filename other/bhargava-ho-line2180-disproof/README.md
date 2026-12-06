# Universal Prime-`p` Disproof of Bhargava-Ho (`arXiv:2207.03309v2`, Line 2180) and Certified Global `Q`-Irreducibility

This package contains a complete, end-to-end Lean 4 (`v4.36.0`) formalization (`1,247` lines), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, refuting a localized proof step in Bhargava and Ho (*On average sizes of Selmer groups and ranks in families of elliptic curves having marked points*, `arXiv:2207.03309v2`, Section 8.4, proof of Proposition 8.5, line 2180).

## Source & Attribution

- **Title**: *Universal Prime-p Disproof of Bhargava-Ho (arXiv:2207.03309v2, Line 2180) and Certified Global Q-Irreducibility*
- **Author**: Jonas Hertner
- **Copyright**: Copyright (c) 2026 Jonas Hertner.
- **License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0). Original counterexample, invariant-theoretic proofs, and Lean 4 formalization contributed directly by the sole author.

## Novel and Useful Contribution

1. **Literal `GL_3 x GL_3` invariant theory on `V = R^3 tensor Sym_2(R^3)`:** Defines the exact degree-6 invariant `invI6` and 25-term degree-12 Aronhold invariant `aronholdS`, proves full `GL_3 x GL_3` relative invariance symbolically over any commutative ring `R`, derives exact invariance of `(invA2, invA4, invDeltaPrime, invDelta)` under `G' = {(g1, g2) : det(g1) * det(g2)^2 = 1}`, and proves `(associatedCurve M).Δ = invDelta M` against Mathlib's `WeierstrassCurve.Δ`.
2. **Universal prime-`p` disproof of Bhargava-Ho line 2180:** At every prime `p`, both the globally soluble integral triple `B_irr(p, 0)` and the Kostant-section triple `B_K(p^2)` have nondegenerate elliptic curves with `p^4 | Δ` for a mod-`p^2` (not mod-`p`) reason (`B_irr(p, p) = B_irr(p, 0) mod p` has `p^2 nmid a_4 = p^2 + p`), yet `p nmid Δ' = 1 - 4 p^2`, directly contradicting the claim at line 2180 that a mod-`p^2` reason forces `p | Δ'`. We also isolate the exact rank-1 nodal obstruction (`all 2x2 minors of M_3 vanish mod p`, while `M_3[2,2] = -1`) explaining why Lemma 8.6 does not apply.
3. **Certified global `Q`-irreducibility at `p = 7` on Mathlib `WeierstrassCurve.Affine.Point`:** Proves directly in Mathlib's Mordell-Weil group of `E_{7,0} : y^2 = x^3 - x^2 + 49 x` that `Q_7 = (1, 7) not in 3 * E_{7,0}(Q)` (`Q7_Q_not_in_three_E70_Q`) by deriving the exact degree-9 multiplication-by-3 polynomial and verifying non-vanishing modulo `17`. By Bhargava-Ho Theorem 3.1(c), this certifies that `B_irr(7, 0)` represents a genuine nontrivial 3-Selmer element in `V^irr(Z) cap V^ls(Z)`.

## Declaration Map (`Papers.bhargava_ho_line2180_disproof`)

| Role | Lean Declaration (`Papers/bhargava_ho_line2180_disproof/BhargavaHoLine2180Disproof.lean`) |
| :--- | :--- |
| Representation & literal polynomial invariants | `MatTriple`, `IsSymTriple`, `sl3Act`, `tripleDet`, `cubicCoeffs`, `s3Sum`, `aronholdS`, `invI6`, `invA2`, `invA4`, `invDeltaPrime`, `invDelta`, `associatedCurve` |
| Explicit integral families & `p = 7` witness curve | `kostantTriple`, `irrTriple`, `curveE70Q`, `pointQ7` |
| Exact `G'` invariance of `(a_2, a_4, Δ', Δ)` | `invA2_invA4_sl3_invariant` |
| Exact link to Mathlib `WeierstrassCurve.Δ` | `associatedCurve_Δ_eq_invDelta` |
| Universal prime-`p` disproof on `B_irr(p, 0)` | `bhargava_ho_line2180_universal_disproof` |
| Universal prime-`p` disproof on Kostant `B_K(p^2)` | `bhargava_ho_line2180_kostant_disproof` |
| Global `Q`-irreducibility `Q_7 not in 3 * E_{7,0}(Q)` | `Q7_Q_not_in_three_E70_Q` |
| Complete `p = 7` irreducible witness bundle | `bhargava_ho_p7_irreducible_witness` |

## Formalization Notes

- This formalization refutes the specific printed implication at line 2180 of `arXiv:2207.03309v2` (Section 8.4, proof of Proposition 8.5). It does **not** claim that the main average 3-Selmer theorem of Bhargava and Ho is false; the localized mod-`p^2` tail estimate can be repaired separately by handling the rank-1 nodal locus modulo `p^2`.
- All 19 intermediate symbolic helper lemmas are kept private; only the 6 headline theorems and minimal definitions are exported.
