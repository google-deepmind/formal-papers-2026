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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}

variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real

/-- `wave` is given by `a + cos t * x + sin t * y`. -/
def wave (a x y t : ℝ) := a + cos t * x + sin t * y

lemma wave_zero (a x y : ℝ) : wave a x y 0 = a + x := by simp [wave]

lemma wave_pi (a x y : ℝ) : wave a x y π = a - x := by simp [wave,sub_eq_add_neg]

lemma wave_shift (a x y θ : ℝ) :
    ∃ b c, ∀ t, wave a x y (θ+t) = wave a b c t := by
  refine ⟨cos θ*x + sin θ*y, -sin θ*x + cos θ*y,fun t => ?_⟩
  rw [wave,wave,cos_add,sin_add]
  ring

theorem wave_cone (h : ∀ t, 0 ≤ wave a x y t) : x^2 + y^2 ≤ a^2 := by
  let z : ℂ := ⟨-x,-y⟩
  have he : ‖z‖^2 = x^2 + y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (-x)*(-x) + (-y)*(-y) = _
    ring
  rw [← he]
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact sq_nonneg _ |>.trans' (by norm_num)
  have hp := norm_pos_iff.mpr hz
  have h' := h z.arg
  rw [wave,Complex.cos_arg hz,Complex.sin_arg,
    show z.re = -x from rfl,show z.im = -y from rfl] at h'
  field_simp at h'
  have hle := le_of_mul_le_mul_right (show ‖z‖ * ‖z‖ ≤ a * ‖z‖ by
    nlinarith only [he,h']) hp
  exact pow_le_pow_left₀ hp.le hle _

lemma wave_derivative (h : ∀ t, 0 ≤ wave a x y t) :
    HasDerivAt (wave a x y) y 0 ∧ y^2 ≤ wave a x y 0 * wave a x y π := by
  constructor
  · simpa using! (((hasDerivAt_cos 0).mul_const x).const_add a).add
      ((hasDerivAt_sin 0).mul_const y)
  · rw [wave_zero,wave_pi]
    nlinarith only [wave_cone h]

/-- Fields of `Harmonic` for the companion construction: `physical`, `coeff`. -/
structure Harmonic (V : Submodule ℝ (Mat n)) (F : ℝ → Mat n) : Prop where
  /-- `Harmonic.physical` has type `∀ t, proc V (F t)`. -/
  physical : ∀ t, proc V (F t)
  /-- `Harmonic.coeff` has type `∀ L : Mat n →ₗ[ℝ] ℝ, ∃ a x y, ∀ t, L (F t) = wave a x y t`. -/
  coeff : ∀ L : Mat n →ₗ[ℝ] ℝ, ∃ a x y, ∀ t, L (F t) = wave a x y t

omit [Nonempty n] [Fintype n] in
lemma Harmonic.shift (h : Harmonic V F) (L : Mat n →ₗ[ℝ] ℝ) (θ : ℝ) :
    ∃ a x y, ∀ t, L (F (θ+t)) = wave a x y t := by
  obtain ⟨a,b,c,he⟩ := h.coeff L
  obtain ⟨x,y,hs⟩ := wave_shift a b c θ
  exact ⟨a,x,y,fun t => (he _).trans (hs _)⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
