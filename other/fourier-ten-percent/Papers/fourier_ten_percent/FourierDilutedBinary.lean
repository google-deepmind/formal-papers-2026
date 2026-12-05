/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierDilutedGap
public import Papers.fourier_ten_percent.FourierBinaryBranch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual three-atom dilution of the two Bernoulli factors. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryBranch
open FourierFreeModel

/-- The three atoms are the effective value, zero, and one. -/
@[expose] def dilutedValues (ρ u : ℝ) : Fin 3 → ℝ := ![effective ρ u, 0, 1]

/-- The three-atom marginal assigning mass `1 - a` to the effective atom. -/
@[expose] def dilutedMass (ρ a : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ha : 0 ≤ a)
    (ha' : a ≤ 1) : Mass (Fin 3) :=
  ⟨![1-a,a*(1-ρ),a*ρ], by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr ha'
      · exact mul_nonneg ha (sub_nonneg.mpr hρ')
      · exact mul_nonneg ha hρ
    · simp [Fin.sum_univ_succ]; ring⟩

/-- At any dilution, the finite marginal keeps its mean resolvent and its
normalized excess second moment scales by the revealed fraction. -/
theorem diluted_moments (ρ u a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hu : Real.sqrt (variance ρ) < u) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
    let d := dilutedValues ρ u
    let v := V ρ u
    let M := cauchy ρ v
    (∀ j, d j < v) ∧ scalarCauchy p d v=M ∧
    (∑ j, p.val j/(v-d j)^2)=M^2 * (1+a*(variance ρ/u^2)) := by
  obtain ⟨hv,hM,_,he,hepos,_⟩ := regular_parameters hρ half hu
  have v0 : V ρ u ≠ 0 := by linarith
  have v1 : V ρ u-1 ≠ 0 := by linarith
  have u0 : u≠0 := ((Real.sqrt_nonneg _).trans_lt hu).ne'
  have eff : V ρ u-effective ρ u=(cauchy ρ (V ρ u))⁻¹ := by linarith
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [dilutedValues] <;> linarith
  · simp only [scalarCauchy, Fin.sum_univ_succ, dilutedMass, dilutedValues]
    simp [eff,div_eq_mul_inv,cauchy]
    ring
  · simp only [dilutedMass, dilutedValues, div_eq_mul_inv, Fin.sum_univ_succ, Fin.isValue,
      Matrix.cons_val_zero, eff, inv_pow, inv_inv, Matrix.cons_val_succ, sub_zero,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, Finset.sum_const,
      Finset.card_singleton, one_smul]
    unfold cauchy variance
    field_simp [v0,v1,u0]
    unfold V; ring

/-- Every exposure fraction has the original shift in the resolvent set of
the two actual free, diluted, finite factors. -/
theorem diluted_actual_gap (ρ u a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hu : Real.sqrt (variance ρ) < u) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
    let d := dilutedValues ρ u
    IsUnit (algebraMap ℂ _ (z ρ u : ℂ) - scalarFreeSum p d) := by
  dsimp only
  let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
  let d := dilutedValues ρ u
  let v := V ρ u
  obtain ⟨exterior,mean,second⟩ := diluted_moments ρ u a hρ half hu ha ha'
  obtain ⟨_,hM,shift,_,_,margin⟩ := regular_parameters hρ half hu
  have varpos : 0≤variance ρ/u^2 := div_nonneg (mul_nonneg hρ.le (by linarith)) (sq_nonneg _)
  have sm : scalarShift p d v = z ρ u := by
    unfold scalarShift; rw [mean]; dsimp [v]; linarith
  rw [← sm]
  apply scalar_free_isUnit p d exterior
  rw [mean,second]
  have scale : a*(variance ρ/u^2) < 1 :=
    ((mul_le_mul_of_nonneg_right ha' varpos).trans_eq (one_mul _)).trans_lt margin
  nlinarith [mul_pos (sq_pos_of_pos hM) (sub_pos.mpr scale)]

end FourierBinaryBranch

end

end Papers.fourier_ten_percent
