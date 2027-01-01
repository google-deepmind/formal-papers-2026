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

public import Papers.quantum_learning_and_measurement.StopBridgeEigen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Controlled preparations and a common nominal output

A known unitary decoding is chosen separately on each control arm.
The overlap of the two physical discarded states has the required
complex first derivative for every direction.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open CombFactor
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Gate

variable (a : Gate E)

/-- `reference` is given by `basisKet (Classical.choice a.inhabited)`. -/
def reference : Ket a.space := basisKet (Classical.choice a.inhabited)

theorem reference_norm : ‖a.reference‖ = 1 := basisKet_norm _

theorem align (u : a.Probe) :
    ∃ M : Mat a.space, Isometric M ∧ act M (act (a.U 0) u.val) = a.reference := by
  let col (x : Ket a.space) : Matrix a.space Unit ℂ := Matrix.of fun i _ => x i
  let w := act (a.U 0) u.val
  have he : ⟪w,w⟫_ℂ = ⟪a.reference,a.reference⟫_ℂ := by
    rw [show w = act (a.U 0) u.val from rfl,act_isometric (a.unitary 0),
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,u.property,a.reference_norm]
  have hg : (col w)ᴴ * col w = (col a.reference)ᴴ * col a.reference := by
    ext i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm,dotProduct_comm a.reference.ofLp] at he
    exact he
  obtain ⟨M,hm,hc⟩ := equal_gram_extension _ _ hg
  exact ⟨M,hm,by ext i; exact congrArg (fun Z => Z i ()) hc⟩

/-- `undo` is given by `Classical.choose (a.align u)`. -/
def undo (u : a.Probe) := Classical.choose (a.align u)

theorem undo_iso (u : a.Probe) : Isometric (a.undo u) :=
  (Classical.choose_spec (a.align u)).1

/-- `arm` is given by `act (a.undo u) (act V u.val)`. -/
def arm (u : a.Probe) (V : Mat a.space) := act (a.undo u) (act V u.val)

theorem arm_zero (u : a.Probe) : a.arm u (a.U 0) = a.reference :=
  (Classical.choose_spec (a.align u)).2

/-- `coefficient` is given by `⟪a.arm w (a.U x),a.arm u (a.U x)⟫_ℂ`. -/
def coefficient (u w : a.Probe) (x : E) : ℂ :=
  ⟪a.arm w (a.U x),a.arm u (a.U x)⟫_ℂ

theorem coefficient_zero (u w : a.Probe) : a.coefficient u w 0 = 1 := by
  rw [coefficient,arm_zero,arm_zero,inner_self_eq_norm_sq_to_K,a.reference_norm]
  simp

theorem arm_deriv (u : a.Probe) (v : E) :
    HasDerivAt (fun t => a.arm u (a.path v t)) (a.arm u (a.W v)) 0 := by
  have hd := (a.path_deriv v).const_mul (a.undo u)
  have hv : HasDerivAt (fun t => (a.undo u * a.path v t) *ᵥ u.val.ofLp)
      ((a.undo u * a.W v) *ᵥ u.val.ofLp) 0 :=
    hasDerivAt_pi.mpr fun i => HasDerivAt.fun_sum fun j _ =>
      (derivative_entry hd i j).mul_const (u.val j)
  have hh := ((EuclideanSpace.equiv a.space ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
    ).hasFDerivAt.comp_hasDerivAt 0 hv
  simp only [arm,← act_mul]
  exact hh

variable [FiniteDimensional ℝ E]

theorem arm_slope (u : a.Probe) (v : E) :
    ⟪a.reference,a.arm u (a.W v)⟫_ℂ = -Complex.I * (a.slope u v : ℂ) := by
  rw [← a.arm_zero u,arm,arm,act_isometric (a.undo_iso u),act_inner,a.slope_coe,expect,
    G,StopHull.Unitary.generator,smul_mulVec,dotProduct_smul,smul_eq_mul,
    ← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem coefficient_deriv (u w : a.Probe) (v : E) :
    HasDerivAt (fun t : ℝ => a.coefficient u w (t • v))
      (-Complex.I * ((a.slope u v : ℂ) - (a.slope w v : ℂ))) 0 := by
  refine (HasDerivAt.inner ℂ (a.arm_deriv w v) (a.arm_deriv u v)).congr_deriv ?_
  rw [path_origin,arm_zero,arm_zero,arm_slope,← inner_conj_symm,arm_slope,map_mul,
    map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring

end Gate


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
