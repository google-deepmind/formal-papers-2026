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

public import Papers.quantum_learning_and_measurement.UnitaryMeter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Outcome probabilities, stopping and coordinate derivatives
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable [Fintype F] {Y : H → (Fin p → ℝ) → F → ℂ}

/-- Distribute all lost mass to a distinct stopping symbol. -/
def completeLaw (Y : H → (Fin p → ℝ) → F → ℂ) (θ : Fin p → ℝ) :
    Option (H × F) → ℝ
  | none => 1 - ∑ w : H × F, ‖Y w.1 θ w.2‖^2
  | some w => ‖Y w.1 θ w.2‖^2

theorem Meter.valid (hy : Meter K m E Y) (hk : Adapted K D) (θ : Fin p → ℝ) :
    (∀ y, 0 ≤ completeLaw Y θ y) ∧ ∑ y, completeLaw Y θ y = 1 := by
  constructor
  · rintro (_|w)
    · exact sub_nonneg.mpr (hy.mass hk θ)
    exact sq_nonneg _
  simp [Fintype.sum_option,completeLaw]

/-- `settle` in outcome probabilities, stopping and coordinate derivatives. -/
def settle (T : Fin h → H → ℝ) (i : Fin h) : Option H → ℝ
  | none => 0
  | some w => T i w

omit [Fintype F] in
theorem RealResponse.outcome {X : (Fin p → ℝ) → F → ℂ} {x : F → ℝ}
    {b : Fin r → F → ℝ} (hx : RealResponse D X x b) (i : Fin p) (j : F) :
    HasDerivAt (fun t : ℝ => ‖X (Pi.single i t) j‖^2)
      (2*x j * ∑ a, b a j * D a i) 0 := by
  obtain ⟨v,hv,he⟩ := hx.diff i j
  convert norm_sq_derivative hv using 1
  rw [VectorMemory.slope,Pi.single_zero,hx.nominal,← he]
  simp only [RCLike.inner_apply,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Fields of `Readout` for outcome probabilities, stopping and coordinate derivatives:
`responses`. -/
structure Readout (D : Matrix (Fin r) (Fin p) ℝ)
    (Y : H → (Fin p → ℝ) → F → ℂ) (a : H × F → ℝ) (b : H × F → Fin r → ℝ) :
    Prop where
  /-- `Readout.responses` has type `∀ w, RealResponse D (Y w) (fun j => a (w,j)) (fun t j => b
  (w,j) t)`. -/
  responses : ∀ w, RealResponse D (Y w) (fun j => a (w,j)) (fun t j => b (w,j) t)

variable {a : H × F → ℝ} {b : H × F → Fin r → ℝ}

omit [Fintype H] [Fintype F] in
theorem Readout.nominal (hy : Readout D Y a b) (w : H × F) : ‖Y w.1 0 w.2‖^2 = a w ^ 2 := by
  simp [(hy.responses w.1).nominal,Complex.norm_real,Real.norm_eq_abs]

theorem Readout.no_loss {q : ℝ} (hy : Readout D Y a b) (hc : Columns q a b) :
    completeLaw Y 0 none = 0 := by
  simp only [completeLaw,hy.nominal,hc.mass,sub_self]

omit [Fintype H] [Fintype F] in
theorem Readout.variation (hy : Readout D Y a b) (i : Fin p) (w : H × F) :
    HasDerivAt (fun t : ℝ => ‖Y w.1 (Pi.single i t) w.2‖^2)
      (2 * a w * ∑ j, b w j * D j i) 0 := (hy.responses _).outcome i _

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
