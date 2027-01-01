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

public import Papers.quantum_learning_and_measurement.PulseFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cost of a train of projections

Reference energy is the sum of actual squared-drive integrals, evaluated
at the same reference vector for every pulse. In reciprocal frequency
t = 1/x the cost equals the imaginary part of the boundary derivative.
A final coordinate change gives the stated disk formula for any κ > 0.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Complex (I)
open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

/-- `reciprocalPhase` is given by `(1 - conj (a : ℂ) * t) / (1 - (a : ℂ) * t)`. -/
def reciprocalPhase (a : Pole) (t : ℂ) : ℂ :=
  (1 - conj (a : ℂ) * t) / (1 - (a : ℂ) * t)

theorem reciprocalPhase_zero (a : Pole) : reciprocalPhase a 0 = 1 := by
  simp [reciprocalPhase]

theorem reciprocalPhase_inv (a : Pole) {t : ℂ} (ht : t ≠ 0) :
    reciprocalPhase a t = allpass a t⁻¹ := by
  have h (z : ℂ) : t⁻¹ - z = (1 - z * t) / t := by field_simp
  rw [allpass, h, h, div_div_div_cancel_right₀ ht]
  rfl

theorem reciprocalPhase_deriv (a : Pole) :
    HasDerivAt (reciprocalPhase a) ((a : ℂ) - conj (a : ℂ)) 0 := by
  have h (z : ℂ) : HasDerivAt (fun t : ℂ => 1 - z * t) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul z).const_sub 1
  refine ((h (conj (a : ℂ))).div (h a) (by simp)).congr_deriv ?_
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `energy` in cost of a train of projections. -/
def energy : Train E → E → ℝ
  | [], _ => 0
  | (a, K) :: p, x =>
    (∫ t : ℝ, ‖(drive a.val.im t : ℂ) • K.starProjection x‖ ^ 2) + energy p x

theorem energy_cons (a : Pole) (K : Submodule ℂ E) (p : Train E) (x : E) :
    energy ((a, K) :: p) x = 2 * a.val.im * ‖K.starProjection x‖ ^ 2 + energy p x := by
  rw [energy, gate_energy K a.property]

theorem energy_nonneg (p : Train E) (x : E) : 0 ≤ energy p x := by
  induction p with
  | nil => exact le_rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [energy_cons]
    have := a.property
    positivity

/-- `reciprocalRun` in cost of a train of projections. -/
def reciprocalRun : Train E → ℂ → E → E
  | [], _, v => v
  | (a, K) :: p, t, v => gate K (reciprocalPhase a t) (reciprocalRun p t v)

theorem reciprocalRun_zero (p : Train E) (v : E) : reciprocalRun p 0 v = v := by
  induction p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [reciprocalRun, reciprocalPhase_zero, gate_one, ih]

theorem reciprocalRun_inv (p : Train E) {t : ℂ} (ht : t ≠ 0) (v : E) :
    reciprocalRun p t v = run p t⁻¹ v := by
  induction p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [reciprocalRun, reciprocalPhase_inv _ ht, run, ih]

/-- `tangent` in cost of a train of projections. -/
def tangent : Train E → E → E
  | [], _ => 0
  | (a, K) :: p, v => tangent p v + ((a : ℂ) - conj (a : ℂ)) • K.starProjection v

theorem reciprocalRun_deriv (p : Train E) (v : E) :
    HasDerivAt (fun t => reciprocalRun p t v) (tangent p v) 0 := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    have h := K.starProjection.hasFDerivAt.comp_hasDerivAt 0 ih
    refine (ih.add (((reciprocalPhase_deriv a).sub_const 1).smul h)).congr_deriv ?_
    simp only [Function.comp_apply, reciprocalRun_zero, reciprocalPhase_zero,
      sub_self, zero_smul, zero_add, tangent]

theorem reciprocal_cost (p : Train E) (v : E) :
    ⟪v, tangent p v⟫_ℂ = I * energy p v := by
  induction p with
  | nil => simp [energy, tangent]
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [tangent, inner_add_right, inner_smul_right, inner_project, ih, energy_cons,
      Complex.sub_conj]
    push_cast
    ring

/-- The rational response tends to the reference at both ends of the axis. -/
theorem run_limit (p : Train E) (v : E) :
    Tendsto (fun x : ℝ => run p x v) atTop (𝓝 v) ∧
    Tendsto (fun x : ℝ => run p x v) atBot (𝓝 v) := by
  have h : Tendsto (fun t => reciprocalRun p t v) (𝓝 (0 : ℂ)) (𝓝 v) := by
    simpa only [reciprocalRun_zero] using (reciprocalRun_deriv p v).continuousAt.tendsto
  have e (x : ℝ) (hx : x ≠ 0) : reciprocalRun p (x⁻¹ : ℝ) v = run p x v := by
    rw [reciprocalRun_inv p (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx)),
      Complex.ofReal_inv, inv_inv]
  have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have h2 := (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal
  rw [Complex.ofReal_zero] at h1 h2
  constructor
  · refine (h.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using e x hx.ne'
  · refine (h.comp h2).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx using e x hx.ne

/-- Cayley frequency coordinate. -/
def cayley (κ x : ℝ) : ℂ := phase κ x

/-- `inverseFrequency` is given by `(z - 1) / (I * κ * (z + 1))`. -/
def inverseFrequency (κ : ℝ) (z : ℂ) : ℂ := (z - 1) / (I * κ * (z + 1))

theorem inverseFrequency_one (κ : ℝ) : inverseFrequency κ 1 = 0 := by
  simp [inverseFrequency]

theorem inverseFrequency_deriv {κ : ℝ} (hκ : 0 < κ) :
    HasDerivAt (inverseFrequency κ) (2 * I * κ)⁻¹ 1 := by
  have hn : I * κ * ((1 : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')) (by norm_num)
  refine (((hasDerivAt_id' (1 : ℂ)).sub_const 1).div
    (((hasDerivAt_id' (1 : ℂ)).add_const 1).const_mul (I * κ)) hn).congr_deriv ?_
  simp only [sub_self, zero_mul, sub_zero, one_mul]
  have he : 2 * I * κ = I * κ * (1 + 1) := by ring
  rw [he]
  field_simp

/-- Use the polynomial quotient directly to include the zero-frequency
point z = -1 in the disk chart. -/
def diskPhase (κ : ℝ) (a : Pole) (z : ℂ) : ℂ :=
  (I * κ * (z + 1) - conj (a : ℂ) * (z - 1)) /
  (I * κ * (z + 1) - (a : ℂ) * (z - 1))

theorem diskPhase_reciprocal {κ : ℝ} (hκ : 0 < κ) (a : Pole) {z : ℂ} (hz : z + 1 ≠ 0) :
    diskPhase κ a z = reciprocalPhase a (inverseFrequency κ z) := by
  have hn := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')) hz
  have h (w : ℂ) : 1 - w * inverseFrequency κ z =
      (I * κ * (z + 1) - w * (z - 1)) / (I * κ * (z + 1)) := by
    rw [inverseFrequency]
    field_simp
  rw [reciprocalPhase, h, h, div_div_div_cancel_right₀ hn]
  rfl

theorem diskPhase_cayley {κ : ℝ} (hκ : 0 < κ) (a : Pole) (x : ℝ) :
    diskPhase κ a (cayley κ x) = allpass a x := by
  have hn := denom_ne hκ x
  have hc : 2 * I * κ / ((x : ℂ) - I * κ) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hκ.ne')) hn
  have h (w : ℂ) : I * κ * (cayley κ x + 1) - w * (cayley κ x - 1) =
      ((x : ℂ) - w) * (2 * I * κ / ((x : ℂ) - I * κ)) := by
    rw [cayley, phase]
    field_simp
    ring
  rw [diskPhase, h, h, mul_div_mul_right _ _ hc]
  rfl

/-- `diskRun` in cost of a train of projections. -/
def diskRun (κ : ℝ) : Train E → ℂ → E → E
  | [], _, v => v
  | (a, K) :: p, z, v => gate K (diskPhase κ a z) (diskRun κ p z v)

theorem diskRun_cayley {κ : ℝ} (hκ : 0 < κ) (p : Train E) (x : ℝ) (v : E) :
    diskRun κ p (cayley κ x) v = run p x v := by
  induction p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [diskRun, diskPhase_cayley hκ, run, ih]

theorem diskRun_reciprocal {κ : ℝ} (hκ : 0 < κ) (p : Train E) {z : ℂ}
    (hz : z + 1 ≠ 0) (v : E) :
    diskRun κ p z v = reciprocalRun p (inverseFrequency κ z) v := by
  induction p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [diskRun, diskPhase_reciprocal hκ a hz, reciprocalRun, ih]

theorem diskRun_one {κ : ℝ} (hκ : 0 < κ) (p : Train E) (v : E) : diskRun κ p 1 v = v := by
  rw [diskRun_reciprocal hκ _ (by norm_num), inverseFrequency_one, reciprocalRun_zero]

theorem diskRun_deriv {κ : ℝ} (hκ : 0 < κ) (p : Train E) (v : E) :
    HasDerivAt (fun z => diskRun κ p z v) ((2 * I * κ)⁻¹ • tangent p v) 1 := by
  refine ((reciprocalRun_deriv p v).scomp_of_eq 1 (inverseFrequency_deriv hκ)
    (inverseFrequency_one κ).symm).congr_of_eventuallyEq ?_
  have h : ∀ᶠ z : ℂ in 𝓝 1, z + 1 ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne (by norm_num)
  exact h.mono fun z hz => diskRun_reciprocal hκ p hz v

/-- The reference cost equals the derivative quadratic form, as a complex
identity. In particular the form is real and nonnegative. -/
theorem disk_cost {κ : ℝ} (hκ : 0 < κ) (p : Train E) (v : E) :
    (energy p v : ℂ) = 2 * κ *
      ⟪diskRun κ p 1 v, deriv (fun z => diskRun κ p z v) 1⟫_ℂ := by
  rw [diskRun_one hκ, (diskRun_deriv hκ p v).deriv, inner_smul_right, reciprocal_cost]
  have hn := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hi := Complex.I_ne_zero
  field_simp

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
