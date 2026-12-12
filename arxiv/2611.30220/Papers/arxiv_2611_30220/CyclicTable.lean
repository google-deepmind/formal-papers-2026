/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CyclicSpectra
public import Papers.arxiv_2611_30220.CyclicGuessing
public import Papers.arxiv_2611_30220.ErrorCurveInverse

/-! The one-parameter family of Table A1 and its exact endpoint values. -/
public section
noncomputable section
open Set
open scoped BigOperators
namespace Papers.arxiv_2611_30220.Cyclic
open ClassicalCurve Representations Measurement


/-- The three specified spectral weights in Table A1. -/
@[expose] def tableWeights (r : ℝ) (j : Three) : ℝ := if j = 0 then 1-2*r else r

theorem table_probability {r : ℝ} (hr : r ∈ Icc 0 (1 / 3)) :
    tableWeights r ∈ Set.range (simplexCoordinates Three) := by
  apply mem_simplexWeights.mpr
  refine ⟨fun j ↦ ?_, ?_⟩
  · unfold tableWeights
    split <;> linarith [hr.1,hr.2]
  · have hw (j : Three) : tableWeights r j = r + (if j = 0 then 1 - 3 * r else 0) := by
      by_cases h : j = 0 <;> simp [tableWeights, h]
      ring
    simp_rw [hw]
    simp [Finset.sum_add_distrib, ZMod.card]

theorem table_weights_subentropy (r : ℝ) : classicalSubentropy (tableWeights r) =
    phi 1 (2 * r) := by
  let e : Three ≃ Option (Fin 2) := finSuccEquiv 2
  have h : tableWeights r = extremalVector 1 (2*r) ∘ e := by
    funext i
    change (if (i : Fin 3) = 0 then 1-2*r else r) = _
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (if (0 : Fin 3)=0 then 1-2*r else r) = extremalVector 1 (2*r) (finSuccEquiv 2 0)
      rw [finSuccEquiv_zero]
      simp [extremalVector]
    · change (if j.succ=0 then 1-2*r else r) = extremalVector 1 (2*r) (finSuccEquiv 2 j.succ)
      rw [finSuccEquiv_succ]
      simp [extremalVector, Fin.succ_ne_zero j]
  exact (congrArg classicalSubentropy h).trans (classical_subentropy_reindex _ e)

/-- Conditional subentropy for the Table A1 family. -/
@[expose] def tableQ (r : ℝ) := phi 1 (uniformError 1) - phi 1 (2*r)

/-- The optimal discrimination error for the Table A1 family. -/
@[expose] def tableError (r : ℝ) := 1 - (Real.sqrt (1-2*r) + 2 * Real.sqrt r)^2/3

/-- The linear bound and the optimal error for every parameter in Table A1. -/
theorem cyclic_table_values {r : ℝ} (hr : r ∈ Icc 0 (1 / 3)) :
    let p := tableWeights r
    let h := mem_simplexWeights.mp (table_probability hr)
    let A := signalBlocks₃ p h.1 h.2
    conditionalQ A = tableQ r ∧
      1 - guessingProbability A = tableError r := by
  dsimp only
  rw [cyclic_conditional_subentropy, cyclic_guessing_probability, table_weights_subentropy]
  constructor
  · rw [tableQ, phi_uniform_endpoint]
    norm_num
  · have hw (j : Three) : Real.sqrt (tableWeights r j) =
        Real.sqrt r + (if j = 0 then Real.sqrt (1 - 2*r) - Real.sqrt r else 0) := by
      by_cases h : j = 0 <;> simp [tableWeights, h]
    simp_rw [hw]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_ofNat, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tableError,
      sub_right_inj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj₀]
    ring

/-- At r=0 the inverse is 2/3 and the optimal error is 2/3. At r=1/3 both are zero. -/
theorem cyclic_table_endpoints :
    tableError 0 = 2 / 3 ∧ tableError (1 / 3) = 0 ∧
    tableQ 0 = Real.log 3 - 5 / 6 ∧ tableQ (1 / 3) = 0 ∧
    (∀ h, phiInverse 1 (tableQ 0) h = 2 / 3) ∧
    (∀ h, phiInverse 1 (tableQ (1 / 3)) h = 0) := by
  have hx : uniformError 1 = 2/3 := by norm_num [uniformError]
  have h0 : tableQ 0 = phi 1 (uniformError 1) := by simp [tableQ, phi_zero]
  have h1 : tableQ (1/3) = 0 := by rw [tableQ, hx]; norm_num
  refine ⟨by norm_num [tableError], ?_, ?_, h1, ?_, ?_⟩
  · rw [tableError, show 1-2*(1/3:ℝ) = 1/3 by norm_num]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]
  · rw [h0, phi_uniform_endpoint]
    norm_num [harmonic_succ, harmonic_zero]
    ring
  · rw [h0]
    intro h
    exact (phiInverse_upper 1).trans hx
  · rw [h1]
    intro h
    exact phiInverse_zero 1

end Papers.arxiv_2611_30220.Cyclic
