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

public import Papers.arxiv_2612_42617.GaussianDecayCount
public import Papers.arxiv_2612_42617.PolynomialRegularity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Effective dimension and scale regularity for Gaussian decay -/

@[expose] public section

open Matrix

namespace Papers.arxiv_2612_42617

/-- Below the first lower-envelope eigenvalue, the head is fully counted and
the remaining shrinkage is bounded by a geometric series. This includes a
saturated count and permits ties and unsorted eigenvalues inside the envelope. -/
theorem gaussianDecay_spectralRegularity {η L U : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ E : ℝ, 0 < E ∧ ∀ {p : ℕ} (S : Set (Fin p → ℝ)),
      (∀ d ∈ S, HasGaussianDecaySpectrum d η L U) →
      HasEffectiveDimensionBound S E (L*Real.exp (-η)) ∧
      HasScaleRegularity S (2*E) (L*Real.exp (-η)) := by
  let q := Real.exp (-η)
  let J := U/L
  let B := J*(1-q)⁻¹
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hU := hL.trans_le hLU
  have hJ : 0 < J := div_pos hU hL
  have hB : 0 ≤ B := mul_nonneg hJ.le (inv_nonneg.mpr (sub_nonneg.mpr hq'.le))
  refine ⟨1+B,by linarith,?_⟩
  intro p S hs
  have hd {d} (hm : d ∈ S) (i : Fin p) : 0 ≤ d i :=
    (mul_nonneg hL.le (Real.exp_pos _).le).trans (hs d hm i).1
  have heff : HasEffectiveDimensionBound S (1+B) (L*q) := by
    intro d hm r hr hrL
    let x := Real.sqrt (Real.log (L/r)/η)
    let m := ⌊x⌋₊
    have hlog : η ≤ Real.log (L/r) := by
      apply (Real.le_log_iff_exp_le (div_pos hL hr)).mpr
      apply (le_div_iff₀ hr).mpr
      have h := mul_le_mul_of_nonneg_left hrL (Real.exp_pos η).le
      calc _ ≤ Real.exp η * (L*Real.exp (-η)) := h
           _ = _ := by rw [Real.exp_neg]; field_simp
    have hx : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div hη).mpr hlog)
    have hm₁ : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
    have hcount : min p m ≤ eigenvalueCountAt d r :=
      gaussianDecay_count_floor_lower (hs d hm) hη hL hr
    let w (j : ℕ) := min 1 ((U/r)*Real.exp (-η*((j+1:ℕ):ℝ)^2))
    have hsum : (∑ i, d i/(d i+r)) ≤ ∑ j ∈ Finset.range p, w j := by
      rw [← Fin.sum_univ_eq_sum_range w]
      apply Finset.sum_le_sum
      intro i _
      apply le_min ((div_le_one (add_pos_of_nonneg_of_pos (hd hm i) hr)).mpr
        (le_add_of_nonneg_right hr.le))
      calc _ ≤ d i/r := div_le_div_of_nonneg_left (hd hm i) hr (le_add_of_nonneg_left (hd hm i))
           _ ≤ _ := (div_le_div_of_nonneg_right (hs d hm i).2 hr.le).trans_eq (by ring)
    have hhead (k : ℕ) : ∑ j ∈ Finset.range k, w j ≤ (k:ℝ) := by
      simpa [w] using Finset.sum_le_sum (s:=Finset.range k) (fun j _ => (min_le_left .. : w j ≤ 1))
    rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr (hd hm)) hr,
      trace_whitenedPopulation_diagonal d (hd hm) hr]
    apply hsum.trans
    rcases le_total p m with hpm | hmp
    · rw [min_eq_left hpm] at hcount
      exact ((hhead p).trans (Nat.cast_le.mpr hcount)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
    rw [min_eq_right hmp] at hcount
    have hx' : x < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have he : Real.exp (-η*((m:ℝ)+1)^2) ≤ r/L := by
      have hx'' := (div_lt_iff₀ hη).mp ((Real.sqrt_lt' (by positivity : 0<(m:ℝ)+1)).mp hx')
      have h := Real.exp_le_exp.mpr (show -η*((m:ℝ)+1)^2 ≤ -Real.log (L/r) by linarith)
      simpa only [Real.exp_neg,Real.exp_log (div_pos hL hr),inv_div] using h
    have hj (j : ℕ) : w (m+j) ≤ J*q^j := by
      apply (min_le_right ..).trans
      have hquad : ((m:ℝ)+1)^2 + (j:ℝ) ≤ ((m+j+1:ℕ):ℝ)^2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) j, mul_nonneg (Nat.cast_nonneg
          (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) j),
          sq_nonneg (j:ℝ)]
      have hex : -η*((m+j+1:ℕ):ℝ)^2 ≤ -η*((m:ℝ)+1)^2 + (j:ℝ)*(-η) := by
        linarith [mul_le_mul_of_nonneg_left hquad hη.le]
      calc (U/r)*Real.exp (-η*((m+j+1:ℕ):ℝ)^2)
          ≤ (U/r)*Real.exp (-η*((m:ℝ)+1)^2+(j:ℝ)*(-η)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (div_nonneg hU.le hr.le)
        _ ≤ _ := by
          rw [Real.exp_add, Real.exp_natCast_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left he (div_nonneg hU.le hr.le)).trans_eq
              (by dsimp [J]; field_simp))
            (pow_nonneg hq.le _)
    have htail : ∑ j ∈ Finset.range (p-m), w (m+j) ≤ B := calc
      _ ≤ ∑ j ∈ Finset.range (p-m), J*q^j := Finset.sum_le_sum fun j _ => hj j
      _ = J * ∑ j ∈ Finset.range (p-m), q^j := (Finset.mul_sum ..).symm
      _ ≤ J * ∑' j : ℕ, q^j := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun j _ =>
          pow_nonneg hq.le j)) hJ.le
      _ = _ := by rw [tsum_geometric_of_lt_one hq.le hq']
    have hsum' : ∑ j ∈ Finset.range p, w j ≤ m+B := calc
      _ = (∑ j ∈ Finset.range m, w j) + ∑ j ∈ Finset.range (p-m), w (m+j) := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le hmp]
      _ ≤ _ := add_le_add (hhead m) htail
    calc _ ≤ m+B := hsum'
         _ ≤ (1+B)*m := by nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤
           m by exact_mod_cast hm₁) hB]
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by linarith)
  exact ⟨heff,scaleRegularity_of_effectiveDimension (fun _ hm => hd hm) heff⟩

end Papers.arxiv_2612_42617
