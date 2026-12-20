module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.BallLimitCloud

/-!
# The child clauses retained by the forward rule have a Poisson count
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

open SoftField MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Number of occurrences of a designated mark in the finite observed prefix. -/
@[expose] def retained (u : M) (ω : ℕ × (ℕ → M)) :=
  ((bag (PoissonSupport.observed ω).2).filter (fun x ↦ x = u)).card

omit [Fintype M] [DecidableEq M] in
theorem mass_card (p : M → ℝ) [Fintype M] (ht : ∑ i, p i = 1) (j N : ℕ) :
    fixedMass p (PoissonSupport.hit (fun x : Multiset M ↦ x.card = j)) N =
      if N = j then 1 else 0 := by
  have he (x : Fin N → M) : (bag x).card = N := by simp [bag, Multiset.card_sum]
  rw [fixedMass]
  simp only [PoissonSupport.hit, he, ← sum_mul, ← Fintype.prod_sum (fun _ : Fin N ↦ p),
    ht, prod_const_one, one_mul]

omit [Fintype M] in
theorem point_cloud [Finite M] (u : M) (a : ℝ≥0) (j : ℕ) :
    Neighborhood.avg (SoftField.weight (fun i : M ↦ if i = u then (a : ℝ) else 0))
        (fun x ↦ PoissonSupport.hit (fun z : Multiset M ↦ z.card = j) (bag x.2)) =
      pois a j := by
  let _ := Fintype.ofFinite M
  let p : M → ℝ := fun i ↦ if i = u then 1 else 0
  have hp (i) : 0 ≤ p i := ite_nonneg zero_le_one le_rfl
  have ht : ∑ i, p i = 1 := by simp [p]
  have he : (fun i : M ↦ if i = u then (a : ℝ) else 0) = (fun i ↦ (a : ℝ) * p i) := by
    funext i
    simp only [p, mul_ite, mul_one, mul_zero]
  rw [he, ← Neighborhood.poisson_cloud_real hp ht (PoissonSupport.hit_probe _) a,
    pois_eq a.coe_nonneg]
  simp only [mass_card p ht, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  rfl

variable [MeasurableSpace M] [MeasurableSingletonClass M]

omit [Fintype M] in
theorem retained_meas [Finite M] (u : M) (j : ℕ) :
    MeasurableSet {ω | retained u ω = j} :=
  event_meas (M := M) (fun r ↦ ((bag r.2).filter (fun x ↦ x = u)).card = j)

theorem retained_mass [Nonempty M] (u : M) (a : ℝ≥0) (j : ℕ) :
    (rowLaw M (Fintype.card M * a)).real {ω | retained u ω = j} = pois a j := by
  let D : ℝ≥0 := Fintype.card M * a
  let Q := fun r : Cloud M ↦ ((bag r.2).filter (fun x ↦ x = u)).card = j
  have he : (D : ℝ) * (Fintype.card M : ℝ)⁻¹ = a := by
    rw [show (D : ℝ) = (Fintype.card M : ℝ) * a by simp [D],
      mul_comm _ (a : ℝ), mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      mul_one]
  refine (row_event D Q).trans ?_
  simp only [he]
  refine Eq.trans ?_ (point_cloud u a j)
  exact Neighborhood.thin (p := fun _ : M ↦ (a : ℝ)) (fun _ ↦ a.coe_nonneg)
    (fun x ↦ x = u) (PoissonSupport.hit_probe (fun z : Multiset M ↦ z.card = j))

end

end

end Papers.arxiv_2611_05981.BallLimit
