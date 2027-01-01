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

public import Papers.arxiv_2612_42617.PolynomialInstanceSumCount
public import Papers.arxiv_2612_42617.InstanceSource

/-! # Polynomial bounds on a single summand of the instance measurement loss -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- Estimates before multiplying by the common measurement variance squared.
On the head the upper and lower bounds have the same power of the index.
The second global upper estimate is integrable on the tail. -/
theorem polynomial_instance_kernel_bounds {a ν L U : ℝ} (ha : 0 < a) (hν : 1 < ν)
    (hL : 0 < L) (hLU : L ≤ U) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ {p : ℕ} (d : Fin p → ℝ),
      HasPolynomialSpectrum d a L U → ∀ i (c : ℝ), 0 < c →
      let j := ((i.val+1:ℕ):ℝ)
      let w := (d i)^(ν+1) / ((d i+c)^3 * eigenvalueCountAt d (d i))
      (c ≤ j^(-a) → A*j^(a*(2-ν)-1) ≤ w) ∧ w ≤ B*j^(a*(2-ν)-1) ∧
        w ≤ (C/c^3)*j^(-(a*(ν+1))-1) := by
  obtain ⟨l,u,hl,hu,hcount⟩ := polynomial_count_at_eigenvalue_bounds ha hL hLU
  have hU := hL.trans_le hLU
  have hv : 0 ≤ ν+1 := by linarith
  refine ⟨L^(ν+1)/((U+1)^3*u), U^(ν+1)/(L^3*l), U^(ν+1)/l,
    by positivity, by positivity, by positivity, ?_⟩
  intro p d hs i c hc j w
  let b := j^(-a)
  have hj : 0 < j := by dsimp [j]; positivity
  have hb : 0 < b := Real.rpow_pos_of_pos hj _
  have hld : L*b ≤ d i := (hs i).1
  have hud : d i ≤ U*b := (hs i).2
  have hd := (mul_pos hL hb).trans_le hld
  have hn := hcount d hs i
  let N : ℝ := eigenvalueCountAt d (d i)
  change l*j ≤ N ∧ N ≤ u*j at hn
  have hN := (mul_pos hl hj).trans_le hn.1
  have hnlo : L^(ν+1)*b^(ν+1) ≤ (d i)^(ν+1) := by
    rw [← Real.mul_rpow hL.le hb.le]
    exact Real.rpow_le_rpow (mul_nonneg hL.le hb.le) hld hv
  have hnhi : (d i)^(ν+1) ≤ U^(ν+1)*b^(ν+1) := by
    rw [← Real.mul_rpow hU.le hb.le]
    exact Real.rpow_le_rpow hd.le hud hv
  have hhead : b^(ν+1)/(b^3*j) = j^(a*(2-ν)-1) := by
    rw [div_mul_eq_div_div, ← Real.rpow_natCast b 3]
    dsimp only [b]
    rw [← Real.rpow_mul hj.le, ← Real.rpow_mul hj.le, ← Real.rpow_sub hj,
      ← Real.rpow_sub_one hj.ne']
    congr 1
    push_cast
    ring
  have htail : b^(ν+1)/j = j^(-(a*(ν+1))-1) := by
    dsimp only [b]
    rw [← Real.rpow_mul hj.le, ← Real.rpow_sub_one hj.ne']
    congr 1
    ring
  change (_ → _ ≤ (d i)^(ν+1)/((d i+c)^3*N)) ∧ _ ≤ _ ∧ _ ≤ _
  refine ⟨fun hcb => ?_, ?_, ?_⟩
  · rw [← hhead]
    calc
      _ = (L^(ν+1)*b^(ν+1))/(((U+1)*b)^3*(u*j)) := by
        field_simp [hb.ne',hu.ne',hj.ne',(show U+1 ≠ 0 by positivity)]
      _ ≤ _ := div_le_div₀ (by positivity) hnlo (by positivity)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith only [hud, hcb] :
          d i+c ≤ (U+1)*b) 3)
          hn.2 hN.le (by positivity))
  · rw [← hhead]
    calc
      _ ≤ (U^(ν+1)*b^(ν+1))/((L*b)^3*(l*j)) :=
        div_le_div₀ (by positivity) hnhi (by positivity)
          (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : L*b ≤ d i+c) 3)
            hn.1 (by positivity) (by positivity))
      _ = _ := by ring
  · rw [← htail]
    calc
      _ ≤ (U^(ν+1)*b^(ν+1))/(c^3*(l*j)) :=
        div_le_div₀ (by positivity) hnhi (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hc.le (by linarith : c ≤ d i+c) 3)
            hn.1 (by positivity) (by positivity))
      _ = _ := by ring

end Papers.arxiv_2612_42617
