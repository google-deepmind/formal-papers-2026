/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalStrictConcavity

/-!
# Equality in the fixed-coordinate subentropy bound

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ClassicalCurve

open Matrix MeasureTheory Set Representations Measurement
open scoped BigOperators ComplexOrder MatrixOrder

theorem classical_coordinate_eq_iff_extremal (m : ℕ) (p : Option (Fin (m + 1)) → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates (Option (Fin (m + 1))))) :
    classicalSubentropy p = phi m (1 - p none) ↔ p = extremalVector m (1 - p none) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hw : ∑ _j : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm
  have h := classical_subentropy_strictConcave.map_sum_eq_iff
    (t := Finset.univ) (w := fun _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹)
    (p := fun j ↦ p ∘ tailShift m j) (fun _ _ ↦ by positivity) hw
    (fun j _ ↦ simplex_reindex p hp (tailShift m j))
  rw [average_tail_shifts m p hp] at h
  simp only [classical_subentropy_reindex, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hm] at h
  constructor
  · intro he
    have h0 := h.mp he.symm 0 (Finset.mem_univ _)
    calc
      p = p ∘ tailShift m 0 := by
        funext x
        cases x <;> simp [tailShift]
      _ = _ := h0
  · exact fun he ↦ congrArg classicalSubentropy he

/-- The other coordinates must each carry exactly their share of the error. -/
theorem classical_coordinate_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (i : X) :
    classicalSubentropy p = phi m (1 - p i) ↔
      ∀ j, j ≠ i → p j = (1 - p i) / (m + 1 : ℕ) := by
  let a : Option (Fin (m + 1)) ≃ X := Fintype.equivOfCardEq (by simp [hn, Nat.add_assoc])
  let e := a.trans (Equiv.swap (a none) i)
  have hi : e none = i := by simp [e]
  have he : classicalSubentropy p = phi m (1 - p i) ↔
      p ∘ e = extremalVector m (1 - p i) := by
    simpa only [classical_subentropy_reindex, Function.comp_apply, hi] using
      classical_coordinate_eq_iff_extremal m (p ∘ e) (simplex_reindex p hp e)
  rw [he]
  constructor
  · intro h j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    cases k with
    | none => exact (hj hi).elim
    | some k => exact congrFun h (some k)
  · intro h
    funext k
    cases k with
    | none => simp [hi, extremalVector]
    | some k =>
      exact h _ (fun heq ↦ Option.some_ne_none k (e.injective (heq.trans hi.symm)))

end Papers.arxiv_2611_30220.ClassicalCurve
