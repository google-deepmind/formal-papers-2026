/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.FixedMarginalTable

/-! Averaging single-coordinate splits over the ancillary coordinates and tail labels. -/
public section
noncomputable section
open scoped BigOperators

namespace Papers.arxiv_2611_30220.Ancilla
open Papers.arxiv_2611_30220.ClassicalCurve (extremalVector)
open Papers.arxiv_2611_30220.ConditionalContinuity (splitPrior splitTable)

/-- Uniformly choosing the affected ancillary coordinate and the receiving tail label
turns a split of mass `e` into the product of the extremal prior and the uniform ancilla. -/
theorem uniform_split_table_average (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (m : ℕ) (e : ℝ) :
    (∑ u : C × Fin (m + 1), (1 / (Fintype.card (C × Fin (m + 1)) : ℝ)) •
      splitPrior none (some u.2) (fun _ : C ↦ 1 / (Fintype.card C : ℝ)) u.1 e) =
      fun z : C × Option (Fin (m + 1)) ↦
        extremalVector m e z.2 * (1 / (Fintype.card C : ℝ)) := by
  classical
  have hk : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let w := fun _ : C ↦ 1 / (Fintype.card C : ℝ)
  let P := fun u : C × Fin (m + 1) ↦ splitPrior none (some u.2) w u.1 e
  funext ⟨j, x⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ u, (1 / (Fintype.card (C × Fin (m + 1)) : ℝ)) * P u (j, x)) =
    extremalVector m e x * (1 / (Fintype.card C : ℝ))
  rw [← Finset.mul_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  cases x with
  | none =>
    have hsum : (∑ u, P u (j, none)) =
        ((m + 1 : ℕ) : ℝ) * ((Fintype.card C : ℝ) * w j - e) := by
      calc
        _ = ∑ _b : Fin (m + 1), ∑ i : C, (w j - if j = i then e else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          rfl
        _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_sub]
    rw [hsum]
    simp only [w, extremalVector]
    field_simp
  | some b =>
    have hentry (u : C × Fin (m + 1)) : P u (j, some b) = if (j, b) = u then e else 0 := by
      rcases u with ⟨i, a⟩
      simp [P, splitPrior, splitTable, and_comm]
    simp only [hentry, Finset.sum_ite_eq, Finset.mem_univ, ite_true, extremalVector]
    field_simp

end Papers.arxiv_2611_30220.Ancilla
