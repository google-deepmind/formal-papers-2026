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

public import Papers.arxiv_2612_42617.GaussianDecayInstanceProfileBasic

/-! # Rank factors in the fixed-instance Gaussian-decay measurement profile -/

@[expose] public section
namespace Papers.arxiv_2612_42617

/-- The harmonic upper estimate holds for every capped head. When the square-root
logarithmic cutoff fits, its integer part gives the two reverse rank estimates. -/
theorem gaussianDecay_instance_rank_factors {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0<C ∧ ∀ {p : ℕ} {c : ℝ}, 0<p → 0<c → c≤Real.exp (-η) →
      let z := Real.log (1/c)
      let y := Real.sqrt (z/η)
      let m := min p ⌊y⌋₊
      1 ≤ (m:ℝ) ∧ 1+Real.log m ≤ C*Real.log (Real.exp 1+z) ∧
        (y ≤ p → Real.sqrt (1+z) ≤ C*m ∧ Real.log (Real.exp 1+z) ≤ C*(1+Real.log m)) := by
  let B := Real.exp 1 + 4*η
  let D := 1+1/η
  have he := Real.exp_pos 1
  have he₁ : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hD : 1 ≤ D := by dsimp [D]; linarith [one_div_pos.mpr hη]
  let C := max (2+Real.log D) (max (2*Real.sqrt (1+η)) (2+Real.log B))
  have hlB := Real.log_nonneg hB
  have hlD := Real.log_nonneg hD
  have hC₁ : 2+Real.log D ≤ C := le_max_left ..
  have hC₂ : 2*Real.sqrt (1+η) ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hC₃ : 2+Real.log B ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,(by linarith : 0<2+Real.log D).trans_le hC₁,?_⟩
  intro p c hp hc hsmall z y m
  have hz : η ≤ z := by
    have h := (Real.log_le_log hc hsmall).trans_eq (Real.log_exp _)
    dsimp [z]; rw [one_div,Real.log_inv]; linarith
  have hz₀ := hη.trans_le hz
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr ((le_div_iff₀ hη).mpr (by linarith))
  have hy₂ : η*y^2 = z := by
    dsimp [y]; rw [Real.sq_sqrt (div_nonneg hz₀.le hη.le)]; field_simp
  have hk : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (le_min hp hk : 1 ≤ m)
  have hmy : (m:ℝ) ≤ y := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (by linarith))
  let Z := Real.exp 1+z
  have hZ' : 0 < Z := by dsimp [Z]; positivity
  have hlZ : 1 ≤ Real.log Z := by
    have h : Real.exp 1 ≤ Z := le_add_of_nonneg_right hz₀.le
    simpa using Real.log_le_log he h
  have hmZ : (m:ℝ) ≤ D*Z := by
    have hyz : y ≤ z/η := (le_div_iff₀ hη).mpr
      (by nlinarith [mul_nonneg hη.le (show 0 ≤ y^2-y by nlinarith)])
    dsimp [D,Z]
    have hf : (1/η)*z = z/η := by ring
    nlinarith [mul_nonneg (one_div_pos.mpr hη).le he.le]
  have hlogm := Real.log_le_log (by linarith : (0:ℝ)<m) hmZ
  rw [Real.log_mul (by linarith : D≠0) hZ'.ne'] at hlogm
  refine ⟨hm,le_trans ?_ (mul_le_mul_of_nonneg_right hC₁ (by linarith : 0 ≤ Real.log Z)),?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hlZ hlD]
  intro hfit
  have heq : m = ⌊y⌋₊ := min_eq_right (by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ y)).trans hfit)
  have hyk := Nat.lt_floor_add_one y
  rw [← heq] at hyk
  have hyn : y ≤ 2*m := by linarith
  have hym₂ : y^2 ≤ (2*(m:ℝ))^2 := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hym₂ hη.le
  have hm₂ : 1 ≤ (m:ℝ)^2 := one_le_pow₀ hm
  have hm₀ : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hZk : Z ≤ B*(m:ℝ)^2 := by dsimp [Z,B]; nlinarith [mul_le_mul_of_nonneg_left hm₂ he.le]
  have hlogZ := Real.log_le_log hZ' hZk
  rw [Real.log_mul (by linarith : B≠0) (pow_ne_zero _
    (by linarith : (m:ℝ)≠0)), Real.log_pow] at hlogZ
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hC₂ hm₀)
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show 0≤1+η by linarith),
        congrArg (fun a : ℝ => (2*(m:ℝ))^2*a) (Real.sq_sqrt (show 0≤1+η by linarith))]
  · apply le_trans _ (mul_le_mul_of_nonneg_right hC₃ (by linarith [Real.log_nonneg hm]))
    change Real.log Z ≤ _
    norm_num at hlogZ
    calc Real.log Z ≤ Real.log B + 2*Real.log m := hlogZ
         _ ≤ (2+Real.log B)*(1+Real.log m) := by
           nlinarith only [mul_nonneg hlB (Real.log_nonneg hm)]

/-- A clean eigenvalue above a fixed positive multiple of the measurement
variance has one-based index at most a constant times √log(e/c). -/
theorem gaussianDecay_instance_pivot_index {η a U : ℝ} (hη : 0 < η) (ha : 0 < a) (hU : 0 < U) :
    ∃ K : ℝ, 0<K ∧ ∀ {p} {d : Fin p → ℝ} {L c : ℝ}, HasGaussianDecaySpectrum d η L U →
      0<c → c≤1 → ∀ i, a*c ≤ d i → ((i.val+1:ℕ):ℝ) ≤ K*Real.sqrt (1+Real.log (1/c)) := by
  let B := max 1 (Real.log (U/a))
  have hB : 1 ≤ B := le_max_left ..
  let K := Real.sqrt (B/η)
  have hK : 0<K := Real.sqrt_pos.mpr (div_pos (by linarith) hη)
  refine ⟨K,hK,?_⟩
  intro p d L c hd hc hc₁ i hi
  have hj : 0<((i.val+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hr := (gaussianDecay_index_iff hj hη hU (mul_pos ha hc)).mp (hi.trans (hd i).2)
  apply hr.trans
  rw [← Real.sqrt_mul (div_nonneg (by linarith : 0≤B) hη.le)]
  apply Real.sqrt_le_sqrt
  have hl := Real.log_nonneg ((one_le_div hc).mpr hc₁)
  have hfactor : U/(a*c) = (U/a)*(1/c) := by ring
  rw [hfactor,Real.log_mul (div_pos hU ha).ne' (one_div_pos.mpr hc).ne']
  have h := mul_le_mul_of_nonneg_right hB hl
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hη]
  linarith [le_max_right 1 (Real.log (U/a))]

end Papers.arxiv_2612_42617
