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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockCreation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiating powers and annihilating particles
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

namespace Sector
variable (S : Sector E n)

/-- `scale` is given by `√(n+1:ℝ)`. -/
def scale (n : ℕ) : ℂ := √(n+1:ℝ)

theorem scale_sq (n : ℕ) : scale n * scale n = (n:ℂ)+1 := by
  rw [scale,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  norm_cast

theorem scale_ne (n : ℕ) : scale n ≠ 0 := by
  unfold scale
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- `destroy` is given by `(S.create f).adjoint`. -/
def destroy (f : E) := (S.create f).adjoint

theorem destroy_power (f x : E) :
    S.destroy f (S.higher.power x) = (scale n * inner ℂ f x) • S.power x := by
  apply ext_inner_right ℂ
  intro u
  rw [destroy,ContinuousLinearMap.adjoint_inner_left,S.create_inner,inner_smul_left,
    map_mul,scale,Complex.conj_ofReal,inner_conj_symm,mul_assoc]

/-- `tangent` is given by `deriv (fun t : ℂ => S.power (x + t • f)) 0`. -/
def tangent (x f : E) := deriv (fun t : ℂ => S.power (x + t • f)) 0

theorem has_tangent (x f : E) :
    HasDerivAt (fun t : ℂ => S.power (x + t • f)) (S.tangent x f) 0 :=
  (S.smooth x f).hasDerivAt

theorem derivative (x f : E) :
    S.higher.tangent x f = scale n • (S.create f (S.power x)) := by
  apply S.higher.detects
  intro y
  have h := (innerSL ℂ (S.higher.power y)).hasFDerivAt.comp_hasDerivAt 0 (S.higher.has_tangent x f)
  have h₁ : HasDerivAt (fun t : ℂ => inner ℂ y x + t * inner ℂ y f) (inner ℂ y f) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (inner ℂ y f)).const_add (inner ℂ y x)
  have he := h₁.pow (n+1)
  change HasDerivAt (fun t : ℂ => inner ℂ (S.higher.power y) (S.higher.power (x + t • f)))
    (inner ℂ (S.higher.power y) (S.higher.tangent x f)) 0 at h
  simp only [S.higher.kernel,inner_add_right,inner_smul_right] at h
  rw [h.unique he,inner_smul_right,S.create_inner,S.kernel,Nat.add_sub_cancel,
    zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
  change _ = scale n * (scale n * _)
  rw [← mul_assoc (scale n),scale_sq]
  ring


end Sector
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
