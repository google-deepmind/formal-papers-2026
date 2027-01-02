/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMarchenkoPastur
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # A lower bound for the companion ridge hat mass near its upper endpoint -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem ridge_endpoint_gap_le {s b y : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (hy : 0 < y) :
    b/(b+y)-s/(s+y) ≤ (b-s)/y := by
  have hsy := add_pos_of_nonneg_of_pos hs hy
  have hby := add_pos_of_nonneg_of_pos (hs.trans hsb) hy
  have he : b/(b+y)-s/(s+y) = (b-s)*y/((b+y)*(s+y)) := by
    field_simp [hby.ne',hsy.ne']
    ring
  rw [he,div_le_div_iff₀ (mul_pos hby hsy) hy,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hsb)
  exact mul_le_mul (by linarith only [hs.trans hsb]) (by linarith only [hs]) hy.le hby.le

private theorem mpInterval_mass {a b l u K : ℝ} (hsub : Ioo l u ⊆ Ioo a b) (hK : 0 ≤ K)
    (hden : ∀ s ∈ Ioo l u, K ≤ Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)) :
    ENNReal.ofReal (K*(u-l)) ≤ ((volume.restrict (Ioo a b)).withDensity
      (fun s ↦ ENNReal.ofReal (Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)))) (Ioo l u) := by
  let ν := volume.restrict (Ioo a b)
  have hb := lintegral_mono_ae (μ := ν.restrict (Ioo l u))
    ((ae_restrict_mem (μ := ν) (measurableSet_Ioo (a := l) (b := u))).mono
      (fun s hs ↦ ENNReal.ofReal_le_ofReal (hden s hs)))
  rw [withDensity_apply _ measurableSet_Ioo]
  simpa only [setLIntegral_const,ν,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hsub,
    Real.volume_Ioo,ENNReal.ofReal_mul hK] using hb

/-- A band of width d² below the upper ridge hat endpoint has mass at least c d³.
The estimate comes from an interval strictly inside the positive Gram density. -/
theorem companionRidgeHatLaw_edgeMass {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y) :
    let b := (1+Real.sqrt γ)^2
    let H := b/(b+y)
    let μ := (companionMarchenkoPastur γ).map (fun s : ℝ ↦ s/(s+y))
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), c*d^3 ≤ μ.real (Ioi (H-d^2)) := by
  intro b H μ
  let a := (1-Real.sqrt γ)^2
  have ha : 0 ≤ a := sq_nonneg _
  have hab : a < b := by dsimp [a,b]; nlinarith only [Real.sqrt_pos.mpr hγ]
  have hb : 0 < b := ha.trans_lt hab
  let z := y/4
  let D := (b-a)/2
  let K := Real.sqrt (z*D)/(2*Real.pi*b)
  have hz : 0 < z := by dsimp [z]; positivity
  have hD : 0 < D := half_pos (sub_pos.mpr hab)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*z,mul_pos hK hz,?_⟩
  have small : ∀ᶠ d in 𝓝[>] (0:ℝ), 2*z*d^2 < D := by
    have hc : Continuous (fun d : ℝ ↦ 2*z*d^2) := by fun_prop
    apply (hc.continuousWithinAt.tendsto).eventually_lt_const
    simpa using hD
  filter_upwards [self_mem_nhdsWithin,small] with d hd hsmall
  have hd₀ : 0 < d := hd
  let l := b-2*z*d^2
  let u := b-z*d^2
  have hi (s : ℝ) (hs : s ∈ Ioo l u) :
      s ∈ Ioo a b ∧ z*d^2 ≤ b-s ∧ D ≤ s-a := by
    have h₁ := hs.1
    have h₂ := hs.2
    dsimp only [l,u] at h₁ h₂
    have hdz : 0 < z*d^2 := mul_pos hz (sq_pos_of_pos hd₀)
    dsimp only [D] at hsmall hD ⊢
    constructor <;> constructor <;> linarith
  have hden (s : ℝ) (hs : s ∈ Ioo l u) : K*d ≤ Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s) := by
    obtain ⟨hmem,hbs,hsa⟩ := hi s hs
    have hs₀ : 0 < s := ha.trans_lt hmem.1
    have hsqrt : Real.sqrt (z*D)*d ≤ Real.sqrt ((b-s)*(s-a)) := by
      calc
        Real.sqrt (z*D)*d = Real.sqrt ((z*d^2)*D) := by
          rw [show z*d^2*D = (z*D)*d^2 by ring,Real.sqrt_mul (mul_nonneg hz.le hD.le),
            Real.sqrt_sq hd₀.le]
        _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul hbs hsa hD.le (sub_nonneg.mpr hmem.2.le))
    calc
      K*d = (Real.sqrt (z*D)*d)/(2*Real.pi*b) := by dsimp [K]; ring
      _ ≤ Real.sqrt ((b-s)*(s-a))/(2*Real.pi*b) := div_le_div_of_nonneg_right hsqrt (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hmem.2.le (by positivity))
  have hband : Ioo l u ⊆ (fun s : ℝ ↦ s/(s+y)) ⁻¹' Ioi (H-d^2) := by
    intro s hs
    have hs₁ := hs.1
    dsimp only [l,z] at hs₁
    have hmem := (hi s hs).1
    have hgap := ridge_endpoint_gap_le (ha.trans hmem.1.le) hmem.2.le hy
    have hlt : (b-s)/y < d^2 := (div_lt_iff₀ hy).mpr (by
      nlinarith only [hs₁,mul_pos hy (sq_pos_of_pos hd₀)])
    change b/(b+y)-d^2 < s/(s+y)
    linarith only [hgap.trans_lt hlt]
  have ht : ENNReal.ofReal ((K*z)*d^3) ≤ μ (Ioi (H-d^2)) := by
    rw [show K*z*d^3 = (K*d)*(u-l) by dsimp [l,u]; ring]
    have hmass := mpInterval_mass (fun s hs ↦ (hi s hs).1) (mul_nonneg hK.le hd₀.le) hden
    refine hmass.trans (le_trans (b := (companionMarchenkoPastur γ) (Ioo l u)) ?_ ?_)
    · unfold companionMarchenkoPastur
      rw [add_apply]
      exact le_add_self
    · change _ ≤ (Measure.map _ _) _
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      exact measure_mono hband
  simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ K*z*d^3)] using
    ENNReal.toReal_mono (measure_ne_top μ _) ht

end Papers.arxiv_2612_50207
