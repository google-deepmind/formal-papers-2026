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

public import Papers.quantum_learning_and_measurement.PulseCost
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The logarithmic frequency integral of a root

A displaced root need not give an absolutely integrable logarithmic ratio.
We first compute a symmetric integral, allowing even a real root. For the
full divergence, nonnegativity then proves genuine Lebesgue integrability.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Real Filter Topology MeasureTheory

/-- The integral over symmetric intervals, normalized in angular-frequency units. -/
def SymIntegral (f : ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ s t, IntervalIntegrable f volume s t) ∧
    Tendsto (fun R : ℝ => ∫ x in -R..R, f x) atTop (𝓝 (2 * π * c))

namespace SymIntegral
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem zero : SymIntegral (fun _ => 0) 0 := by simp [SymIntegral]

theorem add (hf : SymIntegral f a) (hg : SymIntegral g b) :
    SymIntegral (fun x => f x + g x) (a + b) := by
  refine ⟨fun s t => (hf.1 s t).add (hg.1 s t), ?_⟩
  rw [mul_add]
  exact (hf.2.add hg.2).congr' (Eventually.of_forall fun _ =>
    (intervalIntegral.integral_add (hf.1 _ _) (hg.1 _ _)).symm)

theorem sub (hf : SymIntegral f a) (hg : SymIntegral g b) :
    SymIntegral (fun x => f x - g x) (a - b) := by
  refine ⟨fun s t => (hf.1 s t).sub (hg.1 s t), ?_⟩
  rw [mul_sub]
  exact (hf.2.sub hg.2).congr' (Eventually.of_forall fun _ =>
    (intervalIntegral.integral_sub (hf.1 _ _) (hg.1 _ _)).symm)

theorem mul (hf : SymIntegral f a) (r : ℝ) :
    SymIntegral (fun x => r * f x) (r * a) := by
  refine ⟨fun s t => (hf.1 s t).const_mul r, ?_⟩
  rw [mul_left_comm (2 * π) r]
  exact (hf.2.const_mul r).congr' (Eventually.of_forall fun _ =>
    (intervalIntegral.integral_const_mul _ _).symm)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i, SymIntegral (f i) (a i)) :
    SymIntegral (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem congr (hf : SymIntegral f a) (h : f =ᵐ[volume] g) : SymIntegral g a := by
  refine ⟨fun s t => (hf.1 s t).congr_ae (ae_restrict_of_ae h), ?_⟩
  exact hf.2.congr' (Eventually.of_forall fun _ =>
    intervalIntegral.integral_congr_ae (h.mono fun _ hx _ => hx))

/-- Positivity rules out a merely conditional integral. -/
theorem nonneg (hf : SymIntegral f a) (h : ∀ᵐ x, 0 ≤ f x) :
    Integrable f ∧ (∫ x : ℝ, f x) = 2 * π * a := by
  have hi : Integrable f := by
    refine integrable_of_intervalIntegral_norm_tendsto (2 * π * a)
      (fun _ => (hf.1 _ _).1) tendsto_neg_atTop_atBot tendsto_id ?_
    refine hf.2.congr' (Eventually.of_forall fun R => ?_)
    apply intervalIntegral.integral_congr_ae
    exact h.mono fun x hx _ => (Real.norm_of_nonneg hx).symm
  exact ⟨hi, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) hf.2⟩

end SymIntegral

/-- Logarithm of the squared distance to a root a + i b. -/
def logQuad (a b x : ℝ) : ℝ := log ((x - a) ^ 2 + b ^ 2)

/-- `logPrimitive` is given by `x * (log (x ^ 2 + b ^ 2) - 2) + 2 * b * arctan (x / b)`. -/
def logPrimitive (b x : ℝ) : ℝ :=
  x * (log (x ^ 2 + b ^ 2) - 2) + 2 * b * arctan (x / b)

lemma logQuad_zero (a x : ℝ) : logQuad a 0 x = 2 * log (x - a) := by
  simp [logQuad, Real.log_pow]

lemma logQuad_cont (a : ℝ) {b : ℝ} (hb : b ≠ 0) : Continuous (logQuad a b) :=
  (show Continuous (fun x : ℝ => (x - a) ^ 2 + b ^ 2) by fun_prop).log
    (fun x => by positivity)

lemma logQuad_local (a b s t : ℝ) : IntervalIntegrable (logQuad a b) volume s t := by
  by_cases hb : b = 0
  · subst b
    have h := (intervalIntegral.intervalIntegrable_log' (a := s - a) (b := t - a)).comp_sub_right a
    rw [sub_add_cancel, sub_add_cancel] at h
    simpa only [show logQuad a 0 = _ from funext (logQuad_zero a)] using h.const_mul 2
  · exact (logQuad_cont a hb).intervalIntegrable s t

lemma logPrimitive_deriv {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (logPrimitive b) (log (x ^ 2 + b ^ 2)) x := by
  have hx := hasDerivAt_id' x
  have hn : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  have h := (((hx.pow 2).add_const (b ^ 2)).log hn).sub_const 2
  refine ((hx.mul h).add (((hx.div_const b).arctan).const_mul (2 * b))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  have he : 1 + (x / b) ^ 2 = (x ^ 2 + b ^ 2) / b ^ 2 := by field_simp; ring
  rw [he]
  field_simp
  ring

lemma integral_logQuad (a b s t : ℝ) :
    (∫ x in s..t, logQuad a b x) = logPrimitive b (t - a) - logPrimitive b (s - a) := by
  by_cases hb : b = 0
  · subst b
    simp_rw [logQuad_zero]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
      integral_log]
    simp only [logPrimitive, zero_pow (by decide : 2 ≠ 0), add_zero, Real.log_pow,
      Nat.cast_ofNat, mul_zero, zero_mul]
    ring
  · have h : ∀ x, HasDerivAt (fun y => logPrimitive b (y - a)) (logQuad a b x) x := by
      intro x
      simpa only [mul_one] using!
        (logPrimitive_deriv hb (x - a)).comp x ((hasDerivAt_id' x).sub_const a)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (logQuad_local a b s t)

private lemma shift_slope (a b : ℝ) :
    Tendsto (fun R : ℝ => R * (logQuad a b R - log (R ^ 2))) atTop (𝓝 (-2 * a)) := by
  let f := fun t : ℝ => (1 - a * t) ^ 2 + (b * t) ^ 2
  have h : HasDerivAt (fun t => log (f t)) (-2 * a) 0 := by
    have h0 := hasDerivAt_id' (0 : ℝ)
    have hf := ((((h0.const_mul a).const_sub 1).pow 2).add ((h0.const_mul b).pow 2))
    refine (hf.log (by simp)).congr_deriv ?_
    simp
  have hlim := h.tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  have hn : (R - a) ^ 2 + b ^ 2 ≠ 0 := by
    have := sub_pos.mpr hR
    positivity
  have he : f R⁻¹ = ((R - a) ^ 2 + b ^ 2) / R ^ 2 := by
    unfold f
    field_simp
  have h0 : f 0 = 1 := by simp [f]
  simp only [Function.comp_apply, inv_inv, zero_add, smul_eq_mul, h0, Real.log_one, sub_zero,
    he, Real.log_div hn (by positivity : R ^ 2 ≠ 0), logQuad]

private lemma logPrimitive_limit (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun R : ℝ => logPrimitive b (R - a) - (R - a) * (log (R ^ 2) - 2))
      atTop (𝓝 (-2 * a + b * π)) := by
  have h1 : Tendsto (fun R : ℝ => (1 - a * R⁻¹)) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a).const_sub 1
  have h2 : Tendsto (fun R : ℝ => 2 * b * arctan ((R - a) / b)) atTop (𝓝 (b * π)) := by
    rcases hb.eq_or_lt with h | h
    · simp [← h]
    · have ht : Tendsto (fun R : ℝ => R - a) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
      have hlim := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        (ht.atTop_div_const h)).const_mul (2 * b)
      rwa [show 2 * b * (π / 2) = b * π by ring] at hlim
  have hlim := (h1.mul (shift_slope a b)).add h2
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold logQuad logPrimitive
  field_simp
  ring

lemma logPrimitive_neg (b x : ℝ) : logPrimitive b (-x) = -logPrimitive b x := by
  simp only [logPrimitive, neg_sq, neg_div, arctan_neg]
  ring

/-- Every real shift cancels in the symmetric integral. Only the absolute
imaginary part contributes, including zero for a real root. -/
theorem symmetric_log_root (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    SymIntegral (fun x => logQuad a b x - logQuad 0 0 x) b := by
  refine ⟨fun s t => (logQuad_local a b s t).sub (logQuad_local 0 0 s t), ?_⟩
  have h := (logPrimitive_limit a hb).add (logPrimitive_limit (-a) hb)
  rw [show -2 * a + b * π + (-2 * -a + b * π) = 2 * π * b by ring] at h
  refine h.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  rw [intervalIntegral.integral_sub (logQuad_local a b _ _) (logQuad_local 0 0 _ _),
    integral_logQuad, integral_logQuad, show -R - a = -(R - -a) by ring, logPrimitive_neg,
    sub_zero, sub_zero, logPrimitive_neg]
  have he : logPrimitive 0 R = R * (log (R ^ 2) - 2) := by simp [logPrimitive]
  rw [he]
  ring

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
