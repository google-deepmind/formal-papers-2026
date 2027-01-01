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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignTrain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An affine realization of each quadrupole readout
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `apparatus` in an affine realization of each quadrupole readout. -/
def apparatus (R : Sensor E Bool) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (c : E → E → ℝ) (M : Instrument H F Bool),
    AffineRun E H f c ∧ (∀ x y, c x y ≤ ‖x-y‖) ∧ ∀ x, R.law x = outcome M (f x)

theorem centered_of_apparatus {R : Sensor E Bool} (h : apparatus.{u} R) : centered R := by
  obtain ⟨H,F,hH,iH,hF,iF,f,c,M,r,hc,he⟩ := h
  intro x d
  simp only [signs,he]
  exact affine_centered r hc M x d

/-- `quadLinear` in an affine realization of each quadrupole readout. -/
def quadLinear (u : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun := quadrupole u
  map_add' x y := by
    simp only [quadrupole,projection,mul_add,Complex.add_re]
  map_smul' r x := by
    simp only [quadrupole,projection_cartesian,RingHom.id_apply,smul_eq_mul,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

variable {ι : Type*} [Fintype ι]

theorem prescribed {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) :
    apparatus.{0} (tideReading hu M) := by
  let r := fun i => (quadLinear (u i)).comp (PiLp.projₗ 1 (𝕜:=ℝ) (fun _ : ι => ℂ) i)
  refine ⟨Qubit,Qubit,_,_,_,_,_,_,implement M,affine_train r Finset.univ,?_,fun _ => rfl⟩
  intro x y
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun i _ => size_limit (hu i) (x i) (y i))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
