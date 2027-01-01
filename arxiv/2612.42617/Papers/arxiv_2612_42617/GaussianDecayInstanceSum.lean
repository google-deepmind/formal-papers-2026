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

public import Papers.arxiv_2612_42617.GaussianDecayInstanceSumRaw
public import Papers.arxiv_2612_42617.ExponentialInstanceHead
public import Papers.arxiv_2612_42617.MeasurementGap

/-! # Measurement bounds on a fixed Gaussian-decay spectrum -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The reciprocal-rank Gaussian head is controlled by its last term for a positive exponent. -/
theorem gaussianHead_pos_upper {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      gaussianDecayInstanceHead s m ≤ C*(Real.exp (s*(m:ℝ)^2)/m) := by
  obtain ⟨C,hC,hbound⟩ := exponentialInstanceHead_pos hs
  refine ⟨C,hC,?_⟩
  intro m hm
  let K := Real.exp (s*((m:ℝ)^2-m))
  have hK : 0 ≤ K := (Real.exp_pos _).le
  calc gaussianDecayInstanceHead s m ≤ K*exponentialInstanceHead s m := by
         unfold gaussianDecayInstanceHead exponentialInstanceHead
         rw [Finset.mul_sum]
         apply Finset.sum_le_sum
         intro i hi
         let j := ((i+1:ℕ):ℝ)
         have hj : 1 ≤ j := by dsimp [j]; simp
         have hjm : j ≤ (m:ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hi)
         have ht : j^2-j ≤ (m:ℝ)^2-m := by
           nlinarith [mul_nonneg (sub_nonneg.mpr hjm) (show 0 ≤ (m:ℝ)+j-1 by linarith)]
         change Real.exp (s*j^2)/j ≤ K*(Real.exp (s*j)/j)
         rw [← mul_div_assoc]
         apply div_le_div_of_nonneg_right _ (by linarith)
         dsimp only [K]
         rw [← Real.exp_add]
         apply Real.exp_le_exp.mpr
         linarith [mul_le_mul_of_nonneg_left ht hs.le]
       _ ≤ K*(C*(Real.exp (s*m)/m)) := mul_le_mul_of_nonneg_left (hbound m hm).2 hK
       _ = C*(Real.exp (s*(m:ℝ)^2)/m) := by
         have he : K*Real.exp (s*m) = Real.exp (s*(m:ℝ)^2) := by
           dsimp only [K]; rw [← Real.exp_add]; congr 1; ring
         rw [← he]; ring

private theorem gaussianHead_neg_bounds {s : ℝ} (hs : s < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      Real.exp s ≤ gaussianDecayInstanceHead s m ∧ gaussianDecayInstanceHead s m ≤ C := by
  obtain ⟨_,C,_,hC,hbound⟩ := exponentialInstanceHead_neg hs
  refine ⟨C,hC,?_⟩
  intro m hm
  constructor
  · have hh := Finset.single_le_sum
      (f:=fun j : ℕ => Real.exp (s*((j+1:ℕ):ℝ)^2)/((j+1:ℕ):ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr hm)
    simpa [gaussianDecayInstanceHead] using hh
  · apply le_trans _ (hbound m hm).2
    apply Finset.sum_le_sum
    intro i hi
    let j := ((i+1:ℕ):ℝ)
    have hj : 1 ≤ j := by dsimp [j]; simp
    change Real.exp (s*j^2)/j ≤ Real.exp (s*j)/j
    apply div_le_div_of_nonneg_right _ (by linarith)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left
      (by nlinarith [mul_nonneg (zero_le_one.trans hj) (sub_nonneg.mpr hj)]) hs.le

private theorem gaussianHead_critical_bounds :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ m : ℕ, 0 < m →
      l*(1+Real.log m) ≤ gaussianDecayInstanceHead 0 m ∧
        gaussianDecayInstanceHead 0 m ≤ u*(1+Real.log m) := by
  simpa [gaussianDecayInstanceHead,exponentialInstanceHead] using exponentialInstanceHead_zero

/-- Uniform finite-dimensional bounds. The critical and smooth cases hold
with no spectral alignment hypothesis, and the rough upper bound retains
the factor from the reciprocal rank of the last resolved eigenvalue. -/
theorem gaussianDecay_instance_sum_bounds {η ν L U : ℝ} (hη : 0 < η) (hν : 1 < ν)
    (hL : 0 < L) (hLU : L ≤ U) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {p : ℕ}, 0 < p → ∀ (d : Fin p → ℝ),
      HasGaussianDecaySpectrum d η L U → ∀ (c : ℝ≥0), 0 < c → (c:ℝ) ≤ Real.exp (-η) →
      let m := min p ⌊Real.sqrt (Real.log (1/(c:ℝ))/η)⌋₊
      let N := instancePerturbationSpectrum d ν c
      (ν < 2 → N ≤ B*((c:ℝ)^ν/m)) ∧
        (ν = 2 → A*((c:ℝ)^2*(1+Real.log m)) ≤ N ∧ N ≤ B*((c:ℝ)^2*(1+Real.log m))) ∧
        (2 < ν → A*(c:ℝ)^2 ≤ N ∧ N ≤ B*(c:ℝ)^2) := by
  obtain ⟨a,b,e,ha,hb,he,hraw⟩ := gaussianDecay_instance_measurement_sum hη hν hL hLU
  let s := η*(2-ν)
  have hrank {p : ℕ} (hp : 0<p) {c : ℝ} (hc : 0<c) (hc₁ : c ≤ Real.exp (-η)) :
      let y := Real.sqrt (Real.log (1/c)/η)
      let m := min p ⌊y⌋₊
      0 < m ∧ c ≤ Real.exp (-η*(m:ℝ)^2) := by
    intro y m
    have hy : 1 ≤ y := (gaussianDecay_index_iff (j:=1) zero_lt_one hη
      zero_lt_one hc).mp (by simpa using hc₁)
    have hm : 0 < m := lt_min hp (Nat.le_floor (by simpa using hy))
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    refine ⟨hm,?_⟩
    simpa only [one_mul] using (gaussianDecay_index_iff hm' hη zero_lt_one hc).mpr
      ((Nat.cast_le.mpr (min_le_right p ⌊y⌋₊)).trans (Nat.floor_le (Real.sqrt_nonneg _)))
  rcases lt_trichotomy ν 2 with hv | rfl | hv
  · obtain ⟨C,hC,hh⟩ := gaussianHead_pos_upper (show 0 < s from mul_pos hη (sub_pos.mpr hv))
    refine ⟨a,b*C+e,ha,by positivity,?_⟩
    intro p hp d hd c hc hc₁ m N
    obtain ⟨hm,hcut⟩ := hrank hp (show 0 < (c:ℝ) from hc) hc₁
    have hc' : 0 < (c:ℝ) := hc
    have hlog := (Real.log_le_log hc' hcut).trans_eq (Real.log_exp _)
    have hex : Real.exp (s*(m:ℝ)^2) ≤ (c:ℝ)^(ν-2) := by
      rw [Real.rpow_def_of_pos hc']
      apply Real.exp_le_exp.mpr
      dsimp only [s]
      nlinarith [mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hv.le)]
    have heq : (c:ℝ)^2*(c:ℝ)^(ν-2) = (c:ℝ)^ν := by
      rw [← Real.rpow_two,← Real.rpow_add hc']; congr 1; ring
    refine ⟨fun _ => ?_,fun heq => False.elim (hv.ne heq), fun hgt => False.elim (hv.not_gt hgt)⟩
    calc N ≤ b*((c:ℝ)^2*gaussianDecayInstanceHead s m)+e*((c:ℝ)^ν/m) := (hraw hp d hd c hc hc₁).2
         _ ≤ b*((c:ℝ)^2*(C*((c:ℝ)^(ν-2)/m)))+e*((c:ℝ)^ν/m) := by
              gcongr
              exact (hh m hm).trans (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hex (Nat.cast_nonneg _)) hC.le)
         _ = _ := by rw [← heq]; ring
  · obtain ⟨l,u,hl,hu,hh⟩ := gaussianHead_critical_bounds
    refine ⟨a*l,b*u+e,by positivity,by positivity,?_⟩
    intro p hp d hd c hc hc₁ m N
    have hm := (hrank hp (show 0 < (c:ℝ) from hc) hc₁).1
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have htail : (c:ℝ)^2/m ≤ (c:ℝ)^2*(1+Real.log m) :=
      (div_le_self (sq_nonneg _) hm').trans (le_mul_of_one_le_right (sq_nonneg _)
        (by linarith [Real.log_nonneg hm']))
    have hr := hraw hp d hd c hc hc₁
    simp only [sub_self,mul_zero, Real.rpow_two] at hr
    refine ⟨fun h => False.elim (lt_irrefl _ h), fun _ => ⟨?_, ?_⟩, fun h =>
      False.elim (lt_irrefl _ h)⟩
    · apply le_trans _ hr.1
      calc a*l*((c:ℝ)^2*(1+Real.log m)) = a*((c:ℝ)^2*(l*(1+Real.log m))) := by ring
           _ ≤ _ := by gcongr; exact (hh m hm).1
    · apply hr.2.trans
      calc _ ≤ b*((c:ℝ)^2*(u*(1+Real.log m)))+e*((c:ℝ)^2*(1+Real.log m)) := by
                 gcongr
                 exact (hh m hm).2
           _ = _ := by ring
  · obtain ⟨C, hC, hh⟩ := gaussianHead_neg_bounds (show s <
      0 from mul_neg_of_pos_of_neg hη (sub_neg.mpr hv))
    refine ⟨a*Real.exp s,b*C+e,by positivity,by positivity,?_⟩
    intro p hp d hd c hc hc₁ m N
    have hm := (hrank hp (show 0 < (c:ℝ) from hc) hc₁).1
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hcunit := hc₁.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη.le))
    have htail : (c:ℝ)^ν/m ≤ (c:ℝ)^2 :=
      (div_le_self (Real.rpow_nonneg c.val_nonneg _) hm').trans (by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge (show 0 < (c:ℝ) from hc) hcunit hv.le)
    have hr := hraw hp d hd c hc hc₁
    refine ⟨fun h => False.elim (hv.not_gt h), fun h => False.elim (hv.ne h.symm), fun _ => ⟨?_,?_⟩⟩
    · apply le_trans _ hr.1
      calc a*Real.exp s*(c:ℝ)^2 = a*((c:ℝ)^2*Real.exp s) := by ring
           _ ≤ _ := by gcongr; exact (hh m hm).1
    · apply hr.2.trans
      calc _ ≤ b*((c:ℝ)^2*C)+e*(c:ℝ)^2 := by gcongr; exact (hh m hm).2
           _ = _ := by ring

/-- On a specified spectrum an eigenvalue in the measurement band supplies
the source lower bound with its own reciprocal-rank weight. -/
theorem gaussianDecay_instance_aligned_lower {η ν L U a b : ℝ} (hη : 0 < η) (hν : 1 < ν)
    (hL : 0 < L) (hLU : L ≤ U) (ha : 0 < a) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {p : ℕ} (d : Fin p → ℝ), HasGaussianDecaySpectrum d η L U →
      ∀ (c : ℝ≥0), 0 < c → ∀ i, a*(c:ℝ) ≤ d i → d i ≤ b*(c:ℝ) →
        A*((c:ℝ)^ν/((i.val+1:ℕ):ℝ)) ≤ instancePerturbationSpectrum d ν c := by
  obtain ⟨_,u,_,hu,hcount⟩ := gaussianDecay_count_at_eigenvalue_bounds hη hL hLU
  let A := a^(ν+1)/((1+b)^3*u)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro p d hd c hc i hl hh
  have hc' : 0 < (c:ℝ) := hc
  have hdi := (mul_pos ha hc').trans_le hl
  let j := ((i.val+1:ℕ):ℝ)
  have hj : 0 < j := by dsimp [j]; positivity
  have hn := (hcount d hd i).2
  have hN : 0 < (eigenvalueCountAt d (d i):ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩ :
      0 < eigenvalueCountAt d (d i))
  have hcoord : (c:ℝ)^2*(d i)^(ν+1)/((c:ℝ)+d i)^3 =
      (c:ℝ)^ν*((d i/(c:ℝ))^(ν+1)/(1+d i/(c:ℝ))^3) := measurement_coordinate_ratio hc' hdi.le
  apply le_trans _ (Finset.single_le_sum (f:=fun i => (c:ℝ)^2*(d i)^(ν+1) /
    ((d i+c)^3*eigenvalueCountAt d (d i))) (fun k _ => by
      positivity [(mul_pos hL (Real.exp_pos _)).trans_le (hd k).1]) (Finset.mem_univ i))
  rw [div_mul_eq_div_div,add_comm (d i),hcoord]
  have hr := (le_div_iff₀ hc').mpr hl
  have hR := (div_le_iff₀ hc').mpr hh
  calc _ = ((c:ℝ)^ν*(a^(ν+1)/(1+b)^3))/(u*j) := by
         dsimp only [A, j]; field_simp [hu.ne', (show 1+b ≠ 0 by positivity)]
       _ ≤ _ := by
         apply div_le_div₀ (by positivity) _ hN hn
         gcongr

end Papers.arxiv_2612_42617
