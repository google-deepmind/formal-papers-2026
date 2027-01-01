/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A direct square-integrability criterion

Approximate a real continuous boundary function by real parts of polynomials.
Multiply by a Cauchy window of radius n+1 and subtract the polynomial value at
the removable interior pole. The resulting rational tests have zero integral.
The centers converge to the original function at infinity. A uniform quadratic
dual bound controls the real-part squares, and Fatou then gives the result.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Filter MeasureTheory Real Polynomial
open scoped Topology ENNReal

variable {κ : ℝ} {f : ℂ → ℝ}

/-- `radius` is given by `(n : ℝ) + 1`. -/
def radius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_lim : Tendsto radius atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem inv_radius_lim : Tendsto (fun n => 1 / radius n) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cayley_scaled (hk : 0 < κ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun n => cayley κ (radius n * y)) atTop (𝓝[boundary] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall (fun _ => mem_boundary.mpr (cayley_norm hk _))⟩
  let g := fun n => radius n * y
  have h : Tendsto abs (Filter.map g atTop) atTop := by
    rw [tendsto_map'_iff]
    simpa [Function.comp_def, g, abs_mul, abs_of_pos (radius_pos _)] using
      radius_lim.atTop_mul_const (abs_pos.mpr hy)
  exact (cayley_tendsto hk h).comp (tendsto_map (f := g))

theorem integrable_limit_squares {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {C : ℝ}
    (hv : Continuous v) (hu : ∀ n, Integrable (fun x => (u n x) ^ 2))
    (hb : ∀ n, (∫ x, (u n x) ^ 2) ≤ C)
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Integrable (fun x => (v x)^2) := by
  have hlim (x : ℝ) : liminf (fun n => ENNReal.ofReal ((u n x)^2)) atTop =
      ENNReal.ofReal ((v x)^2) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht x).pow 2)).liminf_eq
  refine ⟨(hv.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))]
  simp_rw [← hlim]
  apply lt_of_le_of_lt (lintegral_liminf_le' (fun n => (hu n).aemeasurable.ennreal_ofReal))
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine liminf_le_of_le (h := ?_)
  intro b h
  obtain ⟨n, hn⟩ := h.exists
  rw [← ofReal_integral_eq_lintegral_ofReal (hu n)
    (Eventually.of_forall (fun _ => sq_nonneg _))] at hn
  exact hn.trans (ENNReal.ofReal_le_ofReal (hb n))

/-- A scalar consequence of a finite dual upper bound. -/
def QuadraticBound (κ : ℝ) (f : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ u : ℝ → ℂ, FrequencyTrial u →
    4 * (∫ x, (u x).re * f (cayley κ x)) ≤ C + ∫ x, (u x).re^2

theorem product_integrable (hk : 0 < κ) (hf : ContinuousOn f boundary)
    {u : ℝ → ℂ} (hu : FrequencyTrial u) :
    Integrable (fun x => (u x).re * f (cayley κ x)) := by
  obtain ⟨D, hd⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have hc : Continuous (fun x => f (cayley κ x)) :=
    hf.comp_continuous (cayley_continuous hk) (fun x => mem_boundary.mpr (cayley_norm hk x))
  exact hu.integrals.1.re.mul_bdd hc.aestronglyMeasurable (c := D)
    (Eventually.of_forall (fun x => hd _ (mem_boundary.mpr (cayley_norm hk x))))

theorem centered_square_bound (hk : 0 < κ) (hf : ContinuousOn f boundary)
    (hb : QuadraticBound κ f) :
    ∃ M : ℝ, ∀ (n : ℕ) (p : ℂ[X]),
      (∀ z ∈ boundary, |(p.eval z).re - f z| < 1 / radius n) →
      (∫ x, (centered κ (radius n) p x).re^2) ≤ M := by
  obtain ⟨C, hc⟩ := hb
  refine ⟨C + 2 * π, fun n p hp => ?_⟩
  let u := centered κ (radius n) p
  let d := fun x => f (cayley κ x)
  let m := (p.eval (center κ (radius n))).re
  let ε := 1 / radius n
  have h := centered_admissible hk (radius_pos n) p
  have hi : Integrable (fun x => (u x).re^2) := h.square.2.1
  have hy : Integrable (fun x => (u x).re * d x) := product_integrable hk hf h
  have hu : Integrable (fun x => (u x).re) := h.integrals.1.re
  have hh : Integrable (fun x => (u x).re * d x - (u x).re * m) := hy.sub (hu.mul_const m)
  have hw := (window_integrable (radius_pos n)).mul_const (ε^2)
  have hle : ∀ x, (u x).re^2 ≤
      2 * ((u x).re * d x - (u x).re * m) + window (radius n) x * ε^2 := by
    intro x
    let w := window (radius n) x
    let a := (p.eval (cayley κ x)).re - m
    have he : (u x).re = w * a := centered_re _ _ _ _
    have herr : (a - (d x - m))^2 ≤ ε^2 := by
      have h' : |a - (d x - m)| ≤ ε := by
        dsimp only [a, d]
        rw [sub_sub_sub_cancel_right]
        exact (hp _ (mem_boundary.mpr (cayley_norm hk x))).le
      exact (sq_le_sq.mpr (h'.trans (le_abs_self _)))
    have hn : 0 ≤ w := window_nonneg _ _
    have hl : w ≤ 1 := window_le _ _
    rw [he]
    change (w * a)^2 ≤ 2 * (w * a * d x - w * a * m) + w * ε^2
    linarith only [mul_le_mul_of_nonneg_left herr hn,
      mul_nonneg (mul_nonneg hn (sub_nonneg.mpr hl)) (sq_nonneg a),
      mul_nonneg hn (sq_nonneg (d x - m))]
  have hsum := integral_mono hi ((hh.const_mul (2 : ℝ)).add hw) hle
  simp only [Pi.add_apply] at hsum
  rw [integral_add (hh.const_mul (2 : ℝ)) hw, integral_const_mul, integral_sub hy
    (hu.mul_const m), integral_mul_const, integral_mul_const, h.real_integral_zero,
    window_integral (radius_pos n)] at hsum
  have heps : π * radius n * ε^2 ≤ π := by
    have hn := radius_pos n
    have hn' : 1 ≤ radius n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    unfold ε
    field_simp
    exact hn'
  change (∫ x, (u x).re^2) ≤ C + 2 * π
  have hdual : 4 * (∫ x, (u x).re * d x) ≤ C + ∫ x, (u x).re^2 := hc u h
  linarith only [hsum, hdual, heps]

theorem approx_limit {p : ℕ → ℂ[X]}
    (hp : ∀ n, ∀ z ∈ boundary, |((p n).eval z).re - f z| < 1 / radius n)
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ boundary)
    {a : ℝ} (ha : Tendsto (fun n => f (z n)) atTop (𝓝 a)) :
    Tendsto (fun n => ((p n).eval (z n)).re) atTop (𝓝 a) := by
  have h : Tendsto (fun n => ((p n).eval (z n)).re - f (z n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hp n _ (hz n)).le) inv_radius_lim
  simpa only [sub_add_cancel, zero_add] using h.add ha

theorem centers_tendsto (hk : 0 < κ) (hf : ContinuousOn f boundary) {p : ℕ → ℂ[X]}
    (hp : ∀ n, ∀ z ∈ boundary, |((p n).eval z).re - f z| < 1 / radius n) :
    Tendsto (fun n => ((p n).eval (center κ (radius n))).re) atTop (𝓝 (f 1)) := by
  obtain ⟨D, hd⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hf
  let w := fun y : ℝ => (1 + y^2)⁻¹
  let g := fun n y => ((p n).eval (cayley κ (radius n * y))).re
  let a := fun n => ((p n).eval (center κ (radius n))).re
  have hg (n : ℕ) : Continuous (g n) :=
    ((p n).continuous.comp ((cayley_continuous hk).comp
      (continuous_const.mul continuous_id'))).re
  have hb (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ D + 1 := by
    have hz := mem_boundary.mpr (cayley_norm hk (radius n * y))
    have he : 1 / radius n ≤ 1 := (div_le_one (radius_pos n)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have ht := (hp n _ hz).le.trans he
    change |g n y - f (cayley κ (radius n * y))| ≤ 1 at ht
    rw [← sub_add_cancel (g n y) (f (cayley κ (radius n * y)))]
    apply (norm_add_le _ _).trans
    rw [add_comm D 1]
    exact add_le_add ht (hd _ hz)
  have hw : Integrable w := integrable_inv_one_add_sq
  have hi (n : ℕ) : Integrable (fun y => w y * g n y) :=
    hw.mul_bdd (hg n).aestronglyMeasurable (c := D + 1) (Eventually.of_forall (hb n))
  have he (n : ℕ) : (∫ y, w y * g n y) = π * a n := by
    have h := centered_admissible hk (radius_pos n) (p n)
    have hh := Measure.integral_comp_mul_left (fun x => (centered κ (radius n) (p n) x).re)
      (radius n)
    rw [h.real_integral_zero, smul_zero] at hh
    have heq (y : ℝ) : (centered κ (radius n) (p n) (radius n * y)).re =
        w y * g n y - w y * a n := by
      rw [centered_re, window_scale (radius_pos n), mul_sub]
    simp_rw [heq] at hh
    rw [integral_sub (hi n) (hw.mul_const (a n)), integral_mul_const,
      show (∫ x, w x) = π from integral_univ_inv_one_add_sq, sub_eq_zero] at hh
    exact hh
  have ht : Tendsto (fun n => ∫ y, w y * g n y) atTop (𝓝 (∫ y, w y * f 1)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => w y * (D + 1))
      (fun n => (hi n).aestronglyMeasurable) (hw.mul_const _)
    · intro n
      filter_upwards with y
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ w y from by unfold w; positivity)]
      exact mul_le_mul_of_nonneg_left (hb n y) (by unfold w; positivity)
    · have hy : ∀ᵐ y : ℝ, y ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hy] with y hy
      apply Tendsto.const_mul
      exact approx_limit hp (fun _ => mem_boundary.mpr (cayley_norm hk _))
        ((hf 1 (mem_boundary.mpr (by simp))).tendsto.comp (cayley_scaled hk hy))
  simp_rw [he, integral_mul_const, show (∫ x, w x) = π from integral_univ_inv_one_add_sq] at ht
  simpa only [mul_div_cancel_left₀ _ pi_ne_zero] using ht.div_const π

/-- Finite quadratic control on rational tests implies square integrability
of the difference from the value at infinity. -/
theorem QuadraticBound.integrable (hk : 0 < κ) (hf : ContinuousOn f boundary)
    (hb : QuadraticBound κ f) :
    Integrable (fun x => (f (cayley κ x) - f 1)^2) := by
  choose p hp using fun n => trig_approx hf (one_div_pos.mpr (radius_pos n))
  obtain ⟨M, hm⟩ := centered_square_bound hk hf hb
  have hc : Continuous (fun x => f (cayley κ x)) :=
    hf.comp_continuous (cayley_continuous hk) (fun _ => mem_boundary.mpr (cayley_norm hk _))
  let u := fun n x => (centered κ (radius n) (p n) x).re
  refine integrable_limit_squares (u := u) (hc.sub continuous_const)
    (fun n => (centered_admissible hk (radius_pos n) (p n)).square.2.1)
    (fun n => hm n (p n) (hp n)) ?_
  intro x
  have h1 : Tendsto (fun n => ((p n).eval (cayley κ x)).re) atTop (𝓝 (f (cayley κ x))) :=
    approx_limit hp (fun _ => mem_boundary.mpr (cayley_norm hk x)) tendsto_const_nhds
  have hw : Tendsto (fun n => window (radius n) x) atTop (𝓝 1) := by
    have h := (((inv_radius_lim.mul_const x).pow 2).const_add 1).inv₀ (by simp)
    simpa [window] using h
  simp only [u, centered_re]
  simpa only [one_mul] using hw.mul (h1.sub (centers_tendsto hk hf hp))

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
