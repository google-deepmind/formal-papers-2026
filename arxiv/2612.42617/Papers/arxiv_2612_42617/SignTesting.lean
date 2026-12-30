/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.BinaryTesting

/-!
# Averaging binary decisions over a sign cube

Each coordinate partitions the sign cube into pairs. A binary lower bound on
every pair forces a large expected number of mistaken signs at some vertex.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace Papers.arxiv_2612_42617

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private def flipCoordinate (j : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun s := Function.update s j (!(s j))
  invFun s := Function.update s j (!(s j))
  left_inv s := by simp [Function.update_idem]
  right_inv s := by simp [Function.update_idem]

/-- Some vertex has at least three eighths of the coordinates wrong in expectation.
A one-sided KL budget is needed only from the positive vertex to the negative
vertex in each coordinate pair. -/
theorem exists_signs_card_le_sum_error_of_neighbor_klDiv
    (P : (ι → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (P s)]
    (test : Ω → ι → Bool) (htest : ∀ j, Measurable (fun x => test x j))
    (hkl : ∀ s j, s j = false →
      klDiv (P (Function.update s j (!(s j)))) (P s) ≤ ENNReal.ofReal (1 / 8)) :
    ∃ s, 3 / 8 * (Fintype.card ι : ℝ) ≤ ∑ j, (P s).real {x | test x j ≠ s j} := by
  let err (s : ι → Bool) (j : ι) := (P s).real {x | test x j ≠ s j}
  have hpair₀ (s : ι → Bool) (j : ι) (hs : s j = false) :
      3 / 4 ≤ err s j + err (flipCoordinate j s) j := by
    let v := flipCoordinate j s
    let label (b : Bool) : Fin 2 := if b then 1 else 0
    let pick (x : Ω) := label (test x j)
    have hpick : Measurable pick := (measurable_of_finite label).comp (htest j)
    have hv : v j = true := by simp [v, flipCoordinate, hs]
    have h₀ : {x | pick x ≠ 0} = {x | test x j ≠ s j} := by
      ext x
      simp only [mem_ofPred_eq, hs, pick, label]
      cases test x j <;> decide
    have h₁ : {x | pick x ≠ 1} = {x | test x j ≠ v j} := by
      ext x
      simp only [mem_ofPred_eq, hv, pick, label]
      cases test x j <;> decide
    have h := three_eighths_le_averageTestingError_of_klDiv_le (P s) (P v) pick hpick (hkl s j hs)
    rw [averageTestingError, Fin.sum_univ_two, Fintype.card_fin, h₀, h₁] at h
    change ENNReal.ofReal (3 / 8) ≤ ((P s) _ + (P v) _) / 2 at h
    have hr := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
    change (3 / 8 : ℝ) ≤ (err s j + err v j) / 2 at hr
    change 3 / 4 ≤ err s j + err v j
    linarith
  have hpair (s : ι → Bool) (j : ι) : 3 / 4 ≤ err s j + err (flipCoordinate j s) j := by
    cases hs : s j with
    | false => exact hpair₀ s j hs
    | true =>
      have h := hpair₀ (flipCoordinate j s) j (by simp [flipCoordinate, hs])
      simpa [flipCoordinate, Function.update_idem, add_comm] using h
  have hcoord (j : ι) : (∑ _ : ι → Bool, (3 / 8 : ℝ)) ≤ ∑ s, err s j := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpair s j)
    rw [Finset.sum_add_distrib, (flipCoordinate j).sum_comp (fun s => err s j)] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h ⊢
    linarith
  have htotal : (∑ _ : ι → Bool, 3 / 8 * (Fintype.card ι : ℝ)) ≤ ∑ s, ∑ j, err s j := calc
    _ = ∑ _ : ι → Bool, ∑ _ : ι, (3 / 8 : ℝ) := by simp [mul_comm, nsmul_eq_mul]
    _ = ∑ _ : ι, ∑ _ : ι → Bool, (3 / 8 : ℝ) := Finset.sum_comm
    _ ≤ ∑ j, ∑ s, err s j := Finset.sum_le_sum (fun j _ => hcoord j)
    _ = _ := Finset.sum_comm
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  exact ⟨s, hs⟩

/-- Assouad's lower bound for a loss that charges at least `hSq` per wrong sign.
The loss can have infinite expectation, and the coordinate set can be empty. -/
theorem ofReal_le_iSup_signRisk_of_neighbor_klDiv
    (P : (ι → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (P s)]
    (test : Ω → ι → Bool) (htest : ∀ j, Measurable (fun x => test x j))
    (hkl : ∀ s j, s j = false →
      klDiv (P (Function.update s j (!(s j)))) (P s) ≤ ENNReal.ofReal (1 / 8))
    (loss : (ι → Bool) → Ω → ℝ) {hSq : ℝ} (hh : 0 ≤ hSq)
    (hloss : ∀ s x, hSq * (∑ j, if test x j = s j then (0 : ℝ) else 1) ≤ loss s x) :
    ENNReal.ofReal (3 / 8 * (Fintype.card ι : ℝ) * hSq) ≤
      ⨆ s, ∫⁻ x, ENNReal.ofReal (loss s x) ∂P s := by
  obtain ⟨s, hs⟩ := exists_signs_card_le_sum_error_of_neighbor_klDiv P test htest hkl
  let A (j : ι) := {x | test x j ≠ s j}
  have hA (j : ι) : MeasurableSet (A j) := (measurableSet_eq_fun (htest j) measurable_const).compl
  let charge (j : ι) := (A j).indicator (fun _ => ENNReal.ofReal hSq)
  have hc (j : ι) : Measurable (charge j) := measurable_const.indicator (hA j)
  calc
    _ ≤ ENNReal.ofReal (hSq * ∑ j, (P s).real (A j)) :=
      ENNReal.ofReal_le_ofReal (by rw [mul_comm hSq]; exact mul_le_mul_of_nonneg_right hs hh)
    _ = ∑ j, ENNReal.ofReal hSq * P s (A j) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        mul_nonneg hh measureReal_nonneg)]
      simp only [ENNReal.ofReal_mul hh, ofReal_measureReal (measure_ne_top (P s) _)]
    _ = ∫⁻ x, ∑ j, charge j x ∂P s := by
      rw [lintegral_finsetSum Finset.univ (fun j _ => hc j)]
      simp only [charge, lintegral_indicator_const (hA _)]
    _ ≤ ∫⁻ x, ENNReal.ofReal (loss s x) ∂P s := by
      refine lintegral_mono fun x => le_trans ?_ (ENNReal.ofReal_le_ofReal (hloss s x))
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg hh (by split <;> norm_num))]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : test x j = s j <;> simp [charge, A, hj]
    _ ≤ _ := le_iSup (fun s => ∫⁻ x, ENNReal.ofReal (loss s x) ∂P s) s

end Papers.arxiv_2612_42617
