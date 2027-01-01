module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, Pallabi Manna, "The
   Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs",
   arXiv:2610.08599, https://arxiv.org/abs/2610.08599. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08599.CGraph
public import Papers.arxiv_2610_08599.DistanceSignlessLaplacian
public import Papers.arxiv_2610_08599.DilworthAndConjecture
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutation of the Distance Signless Laplacian Dilworth Conjecture

This module gives a concrete counterexample to `ConjDQDilworth`. The creation sequence
`witnessAlpha` defines `C(1,1,1,1,1,1,1,1)`. Its quotient matrix has two linearly independent
eigenvectors for the eigenvalue `8`, while its Dilworth number is `1` and its distance signless
Laplacian has no trivial eigenvalue.

The general result `algebraic_multiplicity_ge_two` transfers two linearly independent
eigenvectors to a lower bound on the corresponding characteristic-root count.

## Main declarations

- `witnessAlpha`: the creation sequence of the counterexample.
- `dilworthNumber_cGraph_ones`: unit creation sequences have Dilworth number one.
- `witnessAlpha_blockDegree`, `witnessAlpha_blockTransmission`: exact quotient data.
- `witnessEigVec1`, `witnessEigVec2`: two eigenvectors for the eigenvalue `8`.
- `algebraic_multiplicity_ge_two`: two independent eigenvectors force multiplicity at least two.
- `witnessAlpha_mult_eight_ge_two`: the counterexample's multiplicity lower bound.
- `not_conjDQDilworth`: the refutation of `ConjDQDilworth`.
-/

@[expose] public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. The unit creation sequence and its Dilworth number -/

/-- The unit creation sequence on eight blocks, defining `C(1,1,1,1,1,1,1,1)`. -/
def witnessAlpha : Fin 8 → ℕ := fun _ ↦ 1

section DilworthNumber

open SimpleGraph
/-- Every nonempty unit creation sequence has Dilworth number one. -/
theorem dilworthNumber_cGraph_ones : ∀ {m : ℕ}, 1 ≤ m →
    dilworthNumber (cGraph (fun _ : Fin m ↦ 1)) = 1 := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · rw [← Iso.dilworthNumber_eq
        (cGraphSuccJoinIso (fun _ : Fin (k + 1) ↦ 1))]
      rw [@dilworthNumber_join_of_top_right _ _ _ _
        ⟨⟨⟨0, hk⟩, ⟨0, by decide⟩⟩⟩ _ _
        (by
          ext a b
          fin_cases a
          fin_cases b
          simp)]
      rw [dilworthNumber_compl]
      exact ih hk
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [Iso.dilworthNumber_eq
        (cGraphBotIsoFinOne (fun _ : Fin 1 ↦ 1))]
      exact @dilworthNumber_bot _ _ ⟨⟨0, by decide⟩⟩
/-- The counterexample `cGraph witnessAlpha` has Dilworth number one. -/
theorem dilworthNumber_witnessAlpha : dilworthNumber (cGraph witnessAlpha) = 1 := by
  change dilworthNumber (cGraph (fun _ : Fin 8 ↦ 1)) = 1
  exact dilworthNumber_cGraph_ones (m := 8) (by decide)

end DilworthNumber

/-! ### 2. Exact block and quotient data -/

/-- The distance signless Laplacian of the counterexample has no trivial eigenvalue. -/
theorem distSignlessLapTrivialSet_witnessAlpha :
    distSignlessLapTrivialSet witnessAlpha = ∅ := by
  ext θ
  simp only [Set.mem_empty_iff_false, iff_false, mem_distSignlessLapTrivialSet_iff]
  rintro ⟨i, hi, _⟩
  fin_cases i <;> simp [witnessAlpha] at hi

/-- The block degrees of the counterexample are `(4,4,3,5,2,6,1,7)`. -/
theorem witnessAlpha_blockDegree :
    blockDegree witnessAlpha = ![4, 4, 3, 5, 2, 6, 1, 7] := by
  decide
private theorem witnessAlpha_sum : ∑ i : Fin 8, witnessAlpha i = 8 := by
  decide

/-- The block transmissions of the counterexample are `(10,10,11,9,12,8,13,7)`. -/
theorem witnessAlpha_blockTransmission :
    blockTransmission witnessAlpha = ![10, 10, 11, 9, 12, 8, 13, 7] := by
  funext i
  rw [blockTransmission_def, witnessAlpha_sum]
  fin_cases i <;> simp [witnessAlpha_blockDegree]
/-- The exact distance-signless quotient matrix of the counterexample. -/
theorem witnessAlpha_distSignlessQuotient :
    distSignlessQuotient witnessAlpha =
      Matrix.of (fun i j : Fin 8 ↦
        (![ ![10, 1, 2, 1, 2, 1, 2, 1],
            ![1, 10, 2, 1, 2, 1, 2, 1],
            ![2, 2, 11, 1, 2, 1, 2, 1],
            ![1, 1, 1, 9, 2, 1, 2, 1],
            ![2, 2, 2, 2, 12, 1, 2, 1],
            ![1, 1, 1, 1, 1, 8, 2, 1],
            ![2, 2, 2, 2, 2, 2, 13, 1],
            ![1, 1, 1, 1, 1, 1, 1, 7] ] :
          Fin 8 → Fin 8 → ℝ) i j) := by
  have hpar : Even 0 ∧ ¬ Even 1 ∧ Even 2 ∧ ¬ Even 3 ∧ Even 4 ∧ ¬ Even 5 ∧
      Even 6 ∧ ¬ Even 7 ∧ Odd 1 ∧ ¬ Odd 2 ∧ Odd 3 ∧ ¬ Odd 4 ∧ Odd 5 ∧
      ¬ Odd 6 ∧ Odd 7 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessAlpha, witnessAlpha_blockTransmission, hpar]

/-! ### 3. Two independent eigenvectors for the eigenvalue `8` -/

/-- The first quotient eigenvector of the counterexample. -/
def witnessEigVec1 : Fin 8 → ℝ := ![-1, -1, 1, 1, 0, 0, 0, 0]

/-- The second quotient eigenvector of the counterexample. -/
def witnessEigVec2 : Fin 8 → ℝ := ![0, 0, 0, 2, -1, 1, -1, 1]

/-- The first vector is an eigenvector of the quotient matrix for `8`. -/
theorem witnessAlpha_mulVec_eigVec1 :
    (distSignlessQuotient witnessAlpha) *ᵥ witnessEigVec1 =
      (8 : ℝ) • witnessEigVec1 := by
  rw [witnessAlpha_distSignlessQuotient]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, witnessEigVec1] <;>
    norm_num

/-- The second vector is an eigenvector of the quotient matrix for `8`. -/
theorem witnessAlpha_mulVec_eigVec2 :
    (distSignlessQuotient witnessAlpha) *ᵥ witnessEigVec2 =
      (8 : ℝ) • witnessEigVec2 := by
  rw [witnessAlpha_distSignlessQuotient]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, witnessEigVec2] <;>
    norm_num
/-- The two quotient eigenvectors are linearly independent over `ℝ`. -/
theorem witnessEigVec_linearIndependent :
    LinearIndependent ℝ ![witnessEigVec1, witnessEigVec2] := by
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · intro h
    have h3 := congrFun h 3
    norm_num [witnessEigVec2] at h3
  · intro a h
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    norm_num [witnessEigVec1, witnessEigVec2] at h3 h4
    linarith

/-! ### 4. Algebraic multiplicity from two eigenvectors -/
/-- Two linearly independent eigenvectors for the same scalar force the characteristic
polynomial to have root multiplicity at least two, and hence root count at least two. -/
theorem algebraic_multiplicity_ge_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (v w : Fin n → ℝ) (hv : M *ᵥ v = θ • v) (hw : M *ᵥ w = θ • w)
    (hli : LinearIndependent ℝ ![v, w]) :
    2 ≤ M.charpoly.roots.count θ := by
  let f : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' M
  have hspan : Submodule.span ℝ (Set.range ![v, w]) ≤ f.eigenspace θ := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    fin_cases i
    · simpa [f] using hv
    · simpa [f] using hw
  have hdim : 2 ≤ Module.finrank ℝ (f.eigenspace θ) := by
    calc
      2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, w])) := by
        rw [finrank_span_eq_card hli]
        simp
      _ ≤ Module.finrank ℝ (f.eigenspace θ) := Submodule.finrank_mono hspan
  have hchar : f.charpoly = M.charpoly := by simp [f]
  have hroot : 2 ≤ M.charpoly.rootMultiplicity θ := by
    calc
      2 ≤ Module.finrank ℝ (f.eigenspace θ) := hdim
      _ ≤ f.charpoly.rootMultiplicity θ := LinearMap.finrank_eigenspace_le f θ
      _ = M.charpoly.rootMultiplicity θ := by rw [hchar]
  rw [Polynomial.count_roots]
  exact hroot

/-! ### 5. The counterexample and refutation -/
/-- The eigenvalue `8` has algebraic multiplicity at least two in the distance signless
Laplacian spectrum of `cGraph witnessAlpha`. -/
theorem witnessAlpha_mult_eight_ge_two :
    2 ≤ ((cGraph witnessAlpha).distSignlessLapMatrix ℝ).charpoly.roots.count 8 := by
  have hquot : 2 ≤ (distSignlessQuotient witnessAlpha).charpoly.roots.count 8 :=
    algebraic_multiplicity_ge_two (distSignlessQuotient witnessAlpha) 8
      witnessEigVec1 witnessEigVec2 witnessAlpha_mulVec_eigVec1
      witnessAlpha_mulVec_eigVec2 witnessEigVec_linearIndependent
  rw [roots_charpoly_distSignlessLapMatrix_cGraph (by decide) (by decide)
    (fun _ ↦ by decide +revert)]
  have hloc :
      (∑ i : Fin 8, Multiset.replicate (witnessAlpha i - 1)
        (distSignlessLocalEig witnessAlpha i)) = 0 := by
    simp [witnessAlpha]
  rw [hloc, add_zero]
  exact hquot
/-- The distance-signless Dilworth multiplicity conjecture is false. -/
theorem not_conjDQDilworth : ¬ ConjDQDilworth := by
  intro h
  have hα : ∀ i : Fin 8, 1 ≤ witnessAlpha i := by decide
  have hpos : 0 < ((cGraph witnessAlpha).distSignlessLapMatrix ℝ).charpoly.roots.count 8 := by
    have htwo := witnessAlpha_mult_eight_ge_two
    omega
  have hmem :
      (8 : ℝ) ∈ ((cGraph witnessAlpha).distSignlessLapMatrix ℝ).charpoly.roots :=
    Multiset.count_pos.mp hpos
  have hnot : (8 : ℝ) ∉ distSignlessLapTrivialSet witnessAlpha := by
    rw [distSignlessLapTrivialSet_witnessAlpha]
    simp
  have hle := h (m := 8) (by decide) (by decide)
    (α := witnessAlpha) hα (θ := 8) hmem hnot
  rw [dilworthNumber_witnessAlpha] at hle
  have htwo := witnessAlpha_mult_eight_ge_two
  omega

end Papers.arxiv_2610_08599
