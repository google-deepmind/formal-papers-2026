module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Mathlib

/-!
# Asymptotic quotient expansion of the conditional half-degree
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

/-!
## Part 1: Asymptotic quotient expansion of `m` from the `θ` and `θ m` expansions
-/

section QuotientExpansion

/-- Leading expansion of `θ(p)` through order `q^(4d-2)`. -/
def thetaApprox (d : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ (2 * d) - 2 * (d : ℝ) * p * (1 - p) ^ (4 * d - 2)

/-- Leading expansion of `θ(p) * m(p)` through order `q^(4d-2)`. -/
def thetaMApprox (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) * p - (d : ℝ) * p * (1 - p) ^ (4 * d - 2)

/-- Leading expansion of `m(p)` in the factored form of `\eqref{expansion}`. -/
def mApprox (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) * p + (d : ℝ) * p * (1 - p) ^ (2 * d) +
    (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) * (1 - p) ^ (4 * d - 2)

/-- Equivalent form of `mApprox` displaying the `q^(4d-2)` and `q^(4d)` terms separately,
where `d * p * (1 - p)^(4d)` comes from `(q^(2d))^2` in `1 / θ`. -/
def mApproxExpanded (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) * p + (d : ℝ) * p * (1 - p) ^ (2 * d) +
    (d : ℝ) * p * (2 * (d : ℝ) * p - 1) * (1 - p) ^ (4 * d - 2) +
    (d : ℝ) * p * (1 - p) ^ (4 * d)

/-- Exact coefficient identity from Section 6: `2 d p - 1 + q^2 = p (2 d - 1 - q)`. -/
theorem coeff_identity (d : ℕ) (p : ℝ) :
    2 * (d : ℝ) * p - 1 + (1 - p) ^ 2 = p * (2 * (d : ℝ) - 1 - (1 - p)) := by
  ring

/-- Exact identification of the factored form `mApprox` with the expanded form
including the `d * p * q^(4d)` contribution. -/
theorem mApprox_eq_expanded {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    mApprox d p = mApproxExpanded d p := by
  unfold mApprox mApproxExpanded
  have h4 : 4 * d = (4 * d - 2) + 2 := by omega
  rw [show (1 - p) ^ (4 * d) = (1 - p) ^ (4 * d - 2) * (1 - p) ^ 2 by
    rw [← pow_add, ← h4]]
  ring

/-- Exact polynomial residual of `thetaApprox * mApprox - thetaMApprox`, displaying the
exact factor `(1 - p)^(6d - 4)`. -/
theorem quotient_residual_identity {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    thetaApprox d p * mApprox d p - thetaMApprox d p =
      -((d : ℝ) * p) * (1 - p) ^ (6 * d - 4) *
        ((4 * (d : ℝ) * p - 1) * (1 - p) ^ 2 + (1 - p) ^ 4 +
          2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) * (1 - p) ^ (2 * d) +
          2 * (d : ℝ) * p * (1 - p) ^ (2 * d) * (1 - p) ^ 2) := by
  unfold thetaApprox mApprox thetaMApprox
  set n := 2 * d - 2
  have h2 : 2 * d = n + 2 := by omega
  have h4 : 4 * d - 2 = n + n + 2 := by omega
  have h6 : 6 * d - 4 = n + n + n + 2 := by omega
  rw [h2, h4, h6]
  simp only [pow_add]
  ring

private lemma mApprox_bounds {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ mApprox d p ∧ mApprox d p ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have hq2d : (1 - p) ^ (2 * d) ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq4d : (1 - p) ^ (4 * d - 2) ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq2d0 : 0 ≤ (1 - p) ^ (2 * d) := pow_nonneg hq0.le _
  have hq4d0 : 0 ≤ (1 - p) ^ (4 * d - 2) := pow_nonneg hq0.le _
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hfac0 : 0 ≤ 2 * (d : ℝ) - 1 - (1 - p) := by linarith
  have hfac1 : 2 * (d : ℝ) - 1 - (1 - p) ≤ 2 * (d : ℝ) := by linarith
  have ht1 : (d : ℝ) * p * (1 - p) ^ (2 * d) ≤ (d : ℝ) := by
    calc
      _ ≤ (d : ℝ) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1.le (Nat.cast_nonneg d))
          hq2d hq2d0 (by positivity)
      _ = _ := by ring
  have ht2 : (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) * (1 - p) ^ (4 * d - 2) ≤
      2 * (d : ℝ) ^ 2 := by
    have h1 : (d : ℝ) * p ^ 2 ≤ (d : ℝ) := by nlinarith
    have h2 : (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) ≤ (d : ℝ) * (2 * (d : ℝ)) :=
      mul_le_mul h1 hfac1 hfac0 (by linarith)
    have h3 : (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) * (1 - p) ^ (4 * d - 2) ≤
        ((d : ℝ) * (2 * (d : ℝ))) * 1 :=
      mul_le_mul h2 hq4d hq4d0 (by positivity)
    linarith
  unfold mApprox
  constructor
  · positivity
  · nlinarith

private lemma quotient_residual_abs_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    |thetaApprox d p * mApprox d p - thetaMApprox d p| ≤
      (d : ℝ) * (4 * (d : ℝ) ^ 2 + 6 * (d : ℝ) + 1) * (1 - p) ^ (6 * d - 4) := by
  rw [quotient_residual_identity hd p]
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have hq2 : (1 - p) ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq4 : (1 - p) ^ 4 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq2d : (1 - p) ^ (2 * d) ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq2_0 : 0 ≤ (1 - p) ^ 2 := pow_nonneg hq0.le _
  have hq4_0 : 0 ≤ (1 - p) ^ 4 := pow_nonneg hq0.le _
  have hq2d_0 : 0 ≤ (1 - p) ^ (2 * d) := pow_nonneg hq0.le _
  have hq6_0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg hq0.le _
  set F := (4 * (d : ℝ) * p - 1) * (1 - p) ^ 2 + (1 - p) ^ 4 +
      2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) * (1 - p) ^ (2 * d) +
      2 * (d : ℝ) * p * (1 - p) ^ (2 * d) * (1 - p) ^ 2
  have hdp : 0 ≤ (d : ℝ) * p ∧ (d : ℝ) * p ≤ (d : ℝ) := ⟨by positivity, by nlinarith⟩
  have hA1 : -1 ≤ (4 * (d : ℝ) * p - 1) * (1 - p) ^ 2 := by nlinarith
  have hA2 : (4 * (d : ℝ) * p - 1) * (1 - p) ^ 2 ≤ 4 * (d : ℝ) := by nlinarith
  have hB1 : -(2 * (d : ℝ)) ≤ 2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) * (1 - p) ^ (2 * d) := by
    have h1 : -(2 * (d : ℝ) * p) ≤ 2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) := by nlinarith
    have h2 : -(2 * (d : ℝ)) ≤ 2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) := by linarith
    nlinarith
  have hB2 : 2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) * (1 - p) ^ (2 * d) ≤ 4 * (d : ℝ) ^ 2 := by
    have h1 : 2 * (d : ℝ) * p * (2 * (d : ℝ) * p - 1) ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hC1 : 0 ≤ 2 * (d : ℝ) * p * (1 - p) ^ (2 * d) * (1 - p) ^ 2 := by positivity
  have hC2 : 2 * (d : ℝ) * p * (1 - p) ^ (2 * d) * (1 - p) ^ 2 ≤ 2 * (d : ℝ) := by
    have h1 : (1 - p) ^ (2 * d) * (1 - p) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hF : |F| ≤ 4 * (d : ℝ) ^ 2 + 6 * (d : ℝ) + 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hdp.1, abs_of_nonneg hq6_0]
  have h1 : (d : ℝ) * p * (1 - p) ^ (6 * d - 4) ≤ (d : ℝ) * (1 - p) ^ (6 * d - 4) :=
    mul_le_mul_of_nonneg_right hdp.2 hq6_0
  have h2 := mul_le_mul h1 hF (abs_nonneg F) (by positivity)
  linarith

/-- From the asymptotic expansion of `θ`, we eventually have `1 / 2 < θ(p)` as `p ↑ 1`. -/
theorem theta_eventually_gt_half {d : ℕ} (hd : 2 ≤ d) {θ : ℝ → ℝ}
    (hθ : (fun p => θ p - thetaApprox d p) =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4))) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) < θ p := by
  obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.mp hθ
  let C₁ := max c₁ 0
  have hC₁ : c₁ ≤ C₁ := le_max_left _ _
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have h2 : Tendsto (fun p : ℝ => (1 - p) ^ (2 * d)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by omega : 2 * d ≠ 0)] using hq.pow (2 * d)
  have h4 : Tendsto (fun p : ℝ => 2 * (d : ℝ) * p * (1 - p) ^ (4 * d - 2))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by omega : 4 * d - 2 ≠ 0), mul_zero] using
      (hp.const_mul (2 * (d : ℝ))).mul (hq.pow (4 * d - 2))
  have h6 : Tendsto (fun p : ℝ => C₁ * (1 - p) ^ (6 * d - 4)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by omega : 6 * d - 4 ≠ 0), mul_zero] using
      (hq.pow (6 * d - 4)).const_mul C₁
  have hsum : Tendsto (fun p : ℝ =>
      (1 - p) ^ (2 * d) + 2 * (d : ℝ) * p * (1 - p) ^ (4 * d - 2) +
        C₁ * (1 - p) ^ (6 * d - 4)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using (h2.add h4).add h6
  have hsmall : ∀ᶠ p in 𝓝[<] (1 : ℝ),
      (1 - p) ^ (2 * d) + 2 * (d : ℝ) * p * (1 - p) ^ (4 * d - 2) +
        C₁ * (1 - p) ^ (6 * d - 4) < 1 / 2 :=
    hsum.eventually_lt tendsto_const_nhds (by norm_num)
  filter_upwards [self_mem_nhdsWithin, hc₁, hsmall] with p hp1 hr1 hs
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq6_0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg hq0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq6_0] at hr1
  have hr1' : |θ p - thetaApprox d p| ≤ C₁ * (1 - p) ^ (6 * d - 4) :=
    hr1.trans (mul_le_mul_of_nonneg_right hC₁ hq6_0)
  have hlo := (abs_le.mp hr1').1
  unfold thetaApprox at hlo
  linarith

/-- Derivation of the asymptotic expansion `\eqref{expansion}` of `m(p)` from the
individual expansions of `θ(p)` and `θ(p) * m(p)` as `p ↑ 1`. -/
theorem m_expansion_of_theta_and_theta_m {d : ℕ} (hd : 2 ≤ d) {θ m : ℝ → ℝ}
    (hθ : (fun p => θ p - thetaApprox d p) =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4)))
    (hθm : (fun p => θ p * m p - thetaMApprox d p) =O[𝓝[<] (1 : ℝ)]
      (fun p => (1 - p) ^ (6 * d - 4))) :
    (fun p => m p - mApprox d p) =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4)) := by
  obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.mp hθ
  obtain ⟨c₂, hc₂⟩ := Asymptotics.isBigO_iff.mp hθm
  let C₁ := max c₁ 0
  let C₂ := max c₂ 0
  let Mmax : ℝ := 2 * (d : ℝ) * ((d : ℝ) + 1)
  let Rmax : ℝ := (d : ℝ) * (4 * (d : ℝ) ^ 2 + 6 * (d : ℝ) + 1)
  let B : ℝ := 2 * (C₂ + C₁ * Mmax + Rmax)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp_pos : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hp (by norm_num)
  have hθ_half := theta_eventually_gt_half hd hθ
  refine Asymptotics.isBigO_iff.mpr ⟨B, ?_⟩
  filter_upwards [hp_pos, self_mem_nhdsWithin, hc₁, hc₂, hθ_half] with p hp0 hp1 hr1 hr2 hθh
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq6_0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg hq0.le _
  set Q := (1 - p) ^ (6 * d - 4)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq6_0] at hr1 hr2 ⊢
  have hr1' : |θ p - thetaApprox d p| ≤ C₁ * Q :=
    hr1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq6_0)
  have hr2' : |θ p * m p - thetaMApprox d p| ≤ C₂ * Q :=
    hr2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq6_0)
  have hMb := mApprox_bounds hd hp0 hp1
  have hres := quotient_residual_abs_le hd hp0 hp1
  have hprod : |(θ p - thetaApprox d p) * mApprox d p| ≤ C₁ * Mmax * Q := by
    rw [abs_mul, abs_of_nonneg hMb.1]
    have h1 := mul_le_mul hr1' hMb.2 hMb.1 (by positivity)
    linarith
  have hident : θ p * (m p - mApprox d p) =
      (θ p * m p - thetaMApprox d p) - (θ p - thetaApprox d p) * mApprox d p -
        (thetaApprox d p * mApprox d p - thetaMApprox d p) := by
    ring
  have hnum : |θ p * (m p - mApprox d p)| ≤ (C₂ + C₁ * Mmax + Rmax) * Q := by
    rw [hident]
    have h1 := abs_le.mp hr2'
    have h2 := abs_le.mp hprod
    have h3 := abs_le.mp hres
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < θ p)] at hnum
  have hhalf : (1 / 2 : ℝ) * |m p - mApprox d p| ≤ θ p * |m p - mApprox d p| :=
    mul_le_mul_of_nonneg_right hθh.le (abs_nonneg _)
  change |m p - mApprox d p| ≤ 2 * (C₂ + C₁ * Mmax + Rmax) * Q
  linarith

/-- Same asymptotic expansion with the `q^(4d-2)` and `q^(4d)` terms displayed explicitly:
`m(p) = d p + d p q^(2d) + d p (2 d p - 1) q^(4d-2) + d p q^(4d) + O_d(q^(6d-4))`. -/
theorem m_expansion_with_q4d_of_theta_and_theta_m {d : ℕ} (hd : 2 ≤ d) {θ m : ℝ → ℝ}
    (hθ : (fun p => θ p - thetaApprox d p) =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4)))
    (hθm : (fun p => θ p * m p - thetaMApprox d p) =O[𝓝[<] (1 : ℝ)]
      (fun p => (1 - p) ^ (6 * d - 4))) :
    (fun p => m p - mApproxExpanded d p) =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4)) := by
  have h := m_expansion_of_theta_and_theta_m hd hθ hθm
  simpa only [mApprox_eq_expanded hd] using h

/-- Direct reduction from the `|C₀| ≥ 3` finite-cluster probability tail to `\eqref{expansion}`. -/
theorem m_expansion_of_large_finite_tail {d : ℕ} (hd : 2 ≤ d) {θ m P₃ E₃ : ℝ → ℝ}
    (hθ_eq : ∀ᶠ p in 𝓝[<] (1 : ℝ), θ p = thetaApprox d p - P₃ p)
    (hθm_eq : ∀ᶠ p in 𝓝[<] (1 : ℝ), θ p * m p = thetaMApprox d p - E₃ p)
    (hE₃_bound : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 ≤ E₃ p ∧ E₃ p ≤ (d : ℝ) * P₃ p)
    (hP₃ : P₃ =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4))) :
    (fun p => m p - mApprox d p) =O[𝓝[<] (1 : ℝ)] (fun p => (1 - p) ^ (6 * d - 4)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hP₃
  let C := max c 0
  have hθ : (fun p => θ p - thetaApprox d p) =O[𝓝[<] (1 : ℝ)]
      (fun p => (1 - p) ^ (6 * d - 4)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hθ_eq, hc, self_mem_nhdsWithin] with p h1 h2 hp1
    have hq0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg (sub_pos.mpr hp1).le _
    rw [h1, show thetaApprox d p - P₃ p - thetaApprox d p = -P₃ p by ring, norm_neg]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hθm : (fun p => θ p * m p - thetaMApprox d p) =O[𝓝[<] (1 : ℝ)]
      (fun p => (1 - p) ^ (6 * d - 4)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(d : ℝ) * C, ?_⟩
    filter_upwards [hθm_eq, hE₃_bound, hc, self_mem_nhdsWithin] with p h1 hE h2 hp1
    have hq0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg (sub_pos.mpr hp1).le _
    rw [h1, show thetaMApprox d p - E₃ p - thetaMApprox d p = -E₃ p by ring,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hE.1, Real.norm_eq_abs, abs_of_nonneg hq0]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq0] at h2
    have hP0 : P₃ p ≤ |P₃ p| := le_abs_self _
    have hPbound : P₃ p ≤ C * (1 - p) ^ (6 * d - 4) :=
      hP0.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0))
    have hmul := mul_le_mul_of_nonneg_left hPbound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  exact m_expansion_of_theta_and_theta_m hd hθ hθm

end QuotientExpansion

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
