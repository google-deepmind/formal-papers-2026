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

public import Papers.arxiv_2612_42617.ExponentialInstanceHead
import Mathlib.Tactic

/-! # Exponential instance profiles at the measurement cutoff -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- The exponential instance measurement rate. The logarithms use the real convention at zero. -/
noncomputable def exponentialInstanceNoiseProfile (ν c : ℝ) : ℝ :=
  if ν < 2 then c^ν/(1+Real.log (1/c))
  else if ν = 2 then c^2*Real.log (Real.exp 1+1+Real.log (1/c))
  else c^2

theorem exponentialInstanceNoiseProfile_bounds {ν c : ℝ} (hν : 1 < ν)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    0 ≤ exponentialInstanceNoiseProfile ν c ∧
    exponentialInstanceNoiseProfile ν c ≤ (Real.exp 1+2)*c := by
  obtain rfl | hc := hc.eq_or_lt
  · simp [exponentialInstanceNoiseProfile, Real.zero_rpow (by linarith : ν ≠ 0)]
  have hl : 0 ≤ Real.log (1/c) := Real.log_nonneg ((le_div_iff₀ hc).2 (by linarith))
  have he := Real.exp_pos 1
  have hsq : c^2 ≤ c := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc₁)]
  unfold exponentialInstanceNoiseProfile
  split_ifs with h h
  · constructor
    · exact div_nonneg (Real.rpow_nonneg hc.le _) (by linarith)
    · have hp : c^ν ≤ c := by simpa using Real.rpow_le_rpow_of_exponent_ge hc hc₁ hν.le
      have hd : c^ν/(1+Real.log (1/c)) ≤ c^ν := by
        exact (div_le_self (Real.rpow_nonneg hc.le _) (by linarith))
      nlinarith [mul_nonneg he.le hc.le]
  · let z := Real.exp 1+1+Real.log (1/c)
    have hz : 1 ≤ z := by dsimp [z]; linarith
    have hu := Real.log_le_sub_one_of_pos (show 0 < z by linarith)
    have hl' := Real.log_le_sub_one_of_pos (show 0 < 1/c by positivity)
    have hu' : Real.log z ≤ Real.exp 1+1/c := by dsimp [z] at hu; linarith
    refine ⟨mul_nonneg (sq_nonneg _) (Real.log_nonneg hz),?_⟩
    calc
      c^2 * Real.log z ≤ c^2 * (Real.exp 1+1/c) := by gcongr
      _ = c^2 * Real.exp 1+c := by field_simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsq he.le]
  · exact ⟨sq_nonneg _,by nlinarith [mul_nonneg he.le hc.le]⟩

private theorem exp_rank_sandwich {s η y : ℝ} {k : ℕ} (hs : 0 < s) (hη : 0 < η)
    (hk : 1 ≤ (k : ℝ)) (hky : (k : ℝ) ≤ y) (hyk : y < (k : ℝ) + 1) :
    (Real.exp (-s)*η)*(Real.exp (s*y)/(1+η*y)) ≤ Real.exp (s*k)/k ∧
    Real.exp (s*k)/k ≤ (2*(1+η))*(Real.exp (s*y)/(1+η*y)) := by
  have hk' : 0 < (k:ℝ) := by linarith
  have hy : 0 < y := by linarith
  have hd : 0 < 1+η*y := by positivity
  have hl : Real.exp (-s)*Real.exp (s*y) ≤ Real.exp (s*k) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_lt_mul_of_pos_left hyk hs]
  have hu : Real.exp (s*k) ≤ Real.exp (s*y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hky hs.le)
  have hdl : η/(1+η*y) ≤ 1/(k:ℝ) := by
    apply (div_le_div_iff₀ hd hk').2
    nlinarith [mul_le_mul_of_nonneg_left hky hη.le]
  have hdu : 1/(k:ℝ) ≤ (2*(1+η))/(1+η*y) := by
    apply (div_le_div_iff₀ hk' hd).2
    nlinarith [mul_le_mul_of_nonneg_left (show y ≤ 2*k by linarith) hη.le]
  constructor
  · calc
      _ = (Real.exp (-s)*Real.exp (s*y))*(η/(1+η*y)) := by ring
      _ ≤ Real.exp (s*k)*(1/k) := mul_le_mul hl hdl (by positivity) (by positivity)
      _ = _ := by ring
  · calc
      _ = Real.exp (s*k)*(1/k) := by ring
      _ ≤ Real.exp (s*y)*((2*(1+η))/(1+η*y)) := mul_le_mul hu hdu (by positivity) (by positivity)
      _ = _ := by ring

private theorem log_rank_sandwich (η : ℝ) (hη : 0 < η) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {y : ℝ} {k : ℕ},
      1 ≤ (k:ℝ) → (k:ℝ) ≤ y → y < (k:ℝ)+1 →
      l*Real.log (Real.exp 1+1+η*y) ≤ 1+Real.log k ∧
      1+Real.log k ≤ u*Real.log (Real.exp 1+1+η*y) := by
  let B := Real.exp 1+1+2*η
  let D := 1+1/η
  have he := Real.exp_pos 1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hD : 1 ≤ D := by dsimp [D]; linarith [one_div_pos.mpr hη]
  have hlB := Real.log_nonneg hB
  have hlD := Real.log_nonneg hD
  refine ⟨1/(1+Real.log B),2+Real.log D,by positivity,by positivity,?_⟩
  intro y k hk hky hyk
  let Z := Real.exp 1+1+η*y
  have hy : 0 ≤ y := by linarith
  have hk' : 0 < (k:ℝ) := by linarith
  have hZ : Real.exp 1 ≤ Z := by dsimp [Z]; nlinarith [mul_nonneg hη.le hy]
  have hZ' := he.trans_le hZ
  have hlZ : 1 ≤ Real.log Z := by simpa using Real.log_le_log he hZ
  have hlk := Real.log_nonneg hk
  have hZk : Z ≤ B*(k:ℝ) := by
    dsimp [Z,B]
    nlinarith [mul_le_mul_of_nonneg_left (show y ≤ 2*k by linarith) hη.le,
      mul_le_mul_of_nonneg_left hk he.le]
  have hkZ : (k:ℝ) ≤ D*Z := by
    have he' : η*y ≤ Z := by dsimp [Z]; linarith
    have hdiv : y ≤ (1/η)*Z := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη]
      simpa [mul_comm] using he'
    dsimp [D]
    nlinarith
  have hl₁ := Real.log_le_log hZ' hZk
  rw [Real.log_mul (by linarith : B ≠ 0) hk'.ne'] at hl₁
  have hl₂ := Real.log_le_log hk' hkZ
  rw [Real.log_mul (by linarith : D ≠ 0) hZ'.ne'] at hl₂
  constructor
  · change 1 / (1+Real.log B)*Real.log Z ≤ _
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hlB hlk]
  · change _ ≤ (2+Real.log D)*Real.log Z
    nlinarith [mul_le_mul_of_nonneg_left hlZ hlD]

private theorem subcritical_profile_at_rank {η ν c : ℝ} (hη : 0 < η) (hν : ν < 2)
    (hc : 0 < c) :
    let y := Real.log (1/c)/η
    c^2 * (Real.exp ((η*(2-ν))*y)/(1+η*y)) = exponentialInstanceNoiseProfile ν c := by
  dsimp only
  rw [exponentialInstanceNoiseProfile, ite_eq_left hν]
  have hprod : (η*(2-ν))*(Real.log (1/c)/η) = Real.log c * (ν-2) := by
    rw [Real.log_div one_ne_zero hc.ne', Real.log_one]
    field_simp
    ring
  rw [hprod, ← Real.rpow_def_of_pos hc, ← mul_div_assoc, mul_div_cancel₀ _ hη.ne']
  congr 1
  rw [← Real.rpow_two c, ← Real.rpow_add hc]
  congr 1
  ring

private theorem exp_full_profile {η ν : ℝ} (hη : 0 < η) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {c : ℝ}, 0 < c → 1 ≤ Real.log (1/c)/η →
      let k := ⌊Real.log (1/c)/η⌋₊
      l*exponentialInstanceNoiseProfile ν c ≤ c^2*exponentialInstanceHead (η*(2-ν)) k ∧
      c^2*exponentialInstanceHead (η*(2-ν)) k ≤ u*exponentialInstanceNoiseProfile ν c := by
  have hfloor {y : ℝ} (hy : 1 ≤ y) :
      0 < ⌊y⌋₊ ∧ 1 ≤ (⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ) ≤ y ∧ y < (⌊y⌋₊:ℝ)+1 := by
    have hn : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
    exact ⟨hn,by exact_mod_cast hn,Nat.floor_le (by linarith),Nat.lt_floor_add_one y⟩
  rcases lt_trichotomy ν 2 with hν | rfl | hν
  · let s := η*(2-ν)
    have hs : 0 < s := mul_pos hη (sub_pos.mpr hν)
    obtain ⟨u,hu,hhead⟩ := exponentialInstanceHead_pos hs
    refine ⟨Real.exp (-s)*η,u*(2*(1+η)),by positivity,by positivity,?_⟩
    intro c hc hy
    let y := Real.log (1/c)/η
    let k := ⌊y⌋₊
    obtain ⟨hk,hk₁,hky,hyk⟩ := hfloor hy
    obtain ⟨hl',hu'⟩ := exp_rank_sandwich hs hη hk₁ hky hyk
    obtain ⟨hl'',hu''⟩ := hhead k hk
    have heq : c^2*(Real.exp (s*y)/(1+η*y)) = exponentialInstanceNoiseProfile ν c :=
      subcritical_profile_at_rank hη hν hc
    rw [← heq]
    refine ⟨?_,?_⟩
    · calc
        _ = c^2*((Real.exp (-s)*η)*(Real.exp (s*y)/(1+η*y))) := by ring
        _ ≤ c^2*exponentialInstanceHead s k :=
          mul_le_mul_of_nonneg_left (hl'.trans hl'') (sq_nonneg _)
    · calc
        _ ≤ c^2*(u*(Real.exp (s*k)/k)) := mul_le_mul_of_nonneg_left hu'' (sq_nonneg _)
        _ ≤ c^2*(u*((2*(1+η))*(Real.exp (s*y)/(1+η*y)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hu.le) (sq_nonneg _)
        _ = _ := by ring
  · obtain ⟨a,b,ha,hb,hh⟩ := exponentialInstanceHead_zero
    obtain ⟨l,u,hl,hu,hh'⟩ := log_rank_sandwich η hη
    refine ⟨a*l,b*u,mul_pos ha hl,mul_pos hb hu,?_⟩
    intro c hc hy
    obtain ⟨hk,hk₁,hky,hyk⟩ := hfloor hy
    obtain ⟨hl',hu'⟩ := hh' hk₁ hky hyk
    obtain ⟨hl'',hu''⟩ := hh _ hk
    have hηy : η*(Real.log (1/c)/η) = Real.log (1/c) := by field_simp
    rw [hηy] at hl' hu'
    simp only [sub_self, mul_zero, exponentialInstanceNoiseProfile, lt_self_iff_false,
      ite_false, ite_true]
    constructor
    · calc
        _ = c^2*(a*(l*Real.log (Real.exp 1+1+Real.log (1/c)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl' ha.le).trans hl'')
          (sq_nonneg _)
    · calc
        _ ≤ c^2*(b*(u*Real.log (Real.exp 1+1+Real.log (1/c)))) :=
          mul_le_mul_of_nonneg_left (hu''.trans (mul_le_mul_of_nonneg_left hu' hb.le)) (sq_nonneg _)
        _ = _ := by ring
  · obtain ⟨l,u,hl,hu,hh⟩ := exponentialInstanceHead_neg
      (mul_neg_of_pos_of_neg hη (sub_neg.mpr hν))
    refine ⟨l,u,hl,hu,?_⟩
    intro c hc hy
    obtain ⟨hk,-,-,-⟩ := hfloor hy
    obtain ⟨hl',hu'⟩ := hh _ hk
    simpa only [exponentialInstanceNoiseProfile, ite_eq_right hν.not_gt, ite_eq_right hν.ne',
      mul_comm l, mul_comm u] using
      And.intro (mul_le_mul_of_nonneg_left hl' (sq_nonneg c))
        (mul_le_mul_of_nonneg_left hu' (sq_nonneg c))

/-- The capped head always satisfies the profile upper bound. The reverse bound holds once
the real crossover rank fits in the observed spectrum. -/
theorem exponentialInstance_head_profile {η ν : ℝ} (hη : 0 < η) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ} {c : ℝ}, 0 < p → 0 < c →
      1 ≤ Real.log (1/c)/η →
      let y := Real.log (1/c)/η
      let m := min p ⌊y⌋₊
      let h := exponentialInstanceHead (η*(2-ν)) m
      c^2*h ≤ u*exponentialInstanceNoiseProfile ν c ∧
      (y ≤ (p:ℝ) → l*exponentialInstanceNoiseProfile ν c ≤ c^2*h) := by
  obtain ⟨l,u,hl,hu,hh⟩ := exp_full_profile (ν:=ν) hη
  refine ⟨l,u,hl,hu,?_⟩
  intro p c _ hc hy
  obtain ⟨hl',hu'⟩ := hh hc hy
  refine ⟨(mul_le_mul_of_nonneg_left (exponentialInstanceHead_mono _ (min_le_right p _))
    (sq_nonneg _)).trans hu',?_⟩
  intro hfit
  have hk := (Nat.floor_le (show 0 ≤ Real.log (1/c)/η by linarith)).trans hfit
  simpa only [min_eq_right (show ⌊Real.log (1/c)/η⌋₊ ≤ p by exact_mod_cast hk)] using hl'

end Papers.arxiv_2612_42617
