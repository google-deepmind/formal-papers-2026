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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTilt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common variance bound for weighted binary observations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open scoped Classical in
/-- Fields of `Proxy` for A common variance bound for weighted binary observations: `one`,
`nonneg`, `weight`, `variance`, `rare`. -/
structure Proxy (B : BinaryDevice) (A q w : ℝ) (p : Set.Icc (0 : ℝ) 1) : Prop where
  /-- `Proxy.one` has type `1 ≤ A`. -/
  one : 1 ≤ A
  /-- `Proxy.nonneg` has type `0 ≤ w`. -/
  nonneg : 0 ≤ w
  /-- `Proxy.weight` has type `w ≤ A`. -/
  weight : w ≤ A
  /-- `Proxy.variance` has type `w^2*(B.ρ+p.val) ≤ A*(B.ρ+q)`. -/
  variance : w^2*(B.ρ+p.val) ≤ A*(B.ρ+q)
  /-- `Proxy.rare` has type `(w = 1 ∧ p.val ≤ A*q) ∨ w ≤ A*q`. -/
  rare : (w = 1 ∧ p.val ≤ A*q) ∨ w ≤ A*q

open scoped Classical in
theorem Proxy.moment (h : Proxy B A q w p) (j : ℕ) (hk : 0 < k)
    (ht : 0 < t) (h₀ : 1 ≤ k * B.κ * t) (h₁ : B.ρ + q ≤ k * B.κ * t ^ 2) :
    (shots B p k).avg (fun z => (w*|reading B z - p.val|)^j) ≤
      factorialBound j * (A*t)^j := by
  have hA : 0 < A := zero_lt_one.trans_le h.one
  refine reading_moment j hk (by positivity) h.nonneg ?_ (h.variance.trans ?_)
  · linarith [h.weight,mul_le_mul_of_nonneg_left h₀ hA.le]
  have hκ := B.contrast
  refine (mul_le_mul_of_nonneg_left h₁ hA.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by decide : (2:ℕ) ≠ 0))
    (by positivity : 0 ≤ k*B.κ*t^2)]

open scoped Classical in
theorem Proxy.quadratic (h : Proxy B A q w p) (ht : 0 < t) (hR : 0 ≤ R)
    (hc : 1 ≤ k * B.κ * t) (h₀ : R ≤ k * B.κ * t)
    (h₁ : R * (B.ρ + q) ≤ 2 * (k * B.κ) * t ^ 2) :
    (shots B p k).avg (fun z => mark (2*(4*A*t) < w*|reading B z - p.val|)) ≤
      2 * Real.exp (-R) := by
  have hA : 0 < A := zero_lt_one.trans_le h.one
  have hw := h.nonneg
  have hc' : 0 < (k:ℝ)*B.κ*t := zero_lt_one.trans_le hc
  have hκ : 0 < (k:ℝ)*B.κ := pos_of_mul_pos_left hc' ht.le
  have hbk := B.contrast
  have hk : 0 < (k:ℝ) := pos_of_mul_pos_left hκ hbk.le
  let x := R*w/(k*B.κ*t*A)
  have hx : 0 ≤ x := div_nonneg (by positivity) (by positivity)
  have hx' : |x| ≤ 1 := by
    rw [abs_of_nonneg hx]
    exact (div_le_one (by positivity)).mpr (mul_le_mul h₀ h.weight hw hc'.le)
  refine scaled_tail k hx hw ?_ ?_ (by positivity)
  · have he := Real.abs_exp_sub_one_le hx'
    rw [abs_of_nonneg hx] at he
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he)
      (mul_nonneg hw (add_nonneg B.rho_nonneg p.property.1))).trans ?_
    have h₁' := mul_le_mul_of_nonneg_left h₁ hA.le
    have h₂ := mul_le_mul_of_nonneg_left h.variance hR
    unfold x
    field_simp
    linarith [mul_le_mul_of_nonneg_right h.one
      (by positivity : 0 ≤ k*B.κ*t^2*A)]
  unfold x
  field_simp
  linarith [mul_nonneg hR hw]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
