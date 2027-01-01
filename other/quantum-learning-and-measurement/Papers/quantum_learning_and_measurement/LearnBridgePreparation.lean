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

public import Papers.quantum_learning_and_measurement.LearnBridgeSynthesis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Eigenstate preparations and compression of effects
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `prepZ` is given by `join 1 0`. -/
def prepZ : E →L[ℂ] Q E := join 1 0

/-- `prepX` is given by `join (halfRoot • (1:Op E)) (halfRoot • (1:Op E))`. -/
def prepX : E →L[ℂ] Q E := join (halfRoot • (1:Op E)) (halfRoot • (1:Op E))

omit [CompleteSpace E] in
theorem prepZ_apply (v : E) : (prepZ v).fst = v ∧ (prepZ v).snd = 0 :=
  ⟨rfl,rfl⟩

omit [CompleteSpace E] in
theorem prepX_apply (v : E) :
    (prepX v).fst = halfRoot • v ∧ (prepX v).snd = halfRoot • v := ⟨rfl,rfl⟩

theorem prepZ_adjoint (v : Q E) : ContinuousLinearMap.adjoint prepZ v = v.fst := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_apply, (prepZ_apply w).1, (prepZ_apply w).2,
    inner_zero_left, add_zero]

theorem prepX_adjoint (v : Q E) :
    ContinuousLinearMap.adjoint prepX v = halfRoot • (v.fst + v.snd) := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_apply, (prepX_apply w).1, (prepX_apply w).2,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_add_right,
    show conj halfRoot = halfRoot from halfRoot_real, mul_add]

omit [CompleteSpace E] in
theorem norm_prepZ : ‖(prepZ : E →L[ℂ] Q E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, (prepZ_apply v).1, (prepZ_apply v).2]
  simp

omit [CompleteSpace E] in
theorem norm_prepX : ‖(prepX : E →L[ℂ] Q E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have he : ‖halfRoot‖^2 = (2:ℝ)⁻¹ := by
    rw [sq, ← norm_mul, halfRoot_sq, norm_inv, Complex.norm_ofNat]
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, (prepX_apply v).1, (prepX_apply v).2, norm_smul, mul_pow, he]
  exact le_of_eq (by ring)

/-- `pull` is given by `(ContinuousLinearMap.adjoint P).comp (D.comp P)`. -/
def pull (P : E →L[ℂ] Q E) (D : Op (Q E)) : Op E :=
  (ContinuousLinearMap.adjoint P).comp (D.comp P)

theorem pull_bound {P : E →L[ℂ] Q E} (hp : ‖P‖ ≤ 1) (D : Op (Q E)) :
    ‖pull P D‖ ≤ ‖D‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le D P).trans (mul_le_of_le_one_right (norm_nonneg _) hp)

theorem pull_sub (P : E →L[ℂ] Q E) (D H : Op (Q E)) :
    pull P (D-H) = pull P D - pull P H := by
  apply ContinuousLinearMap.ext
  intro v
  exact map_sub (ContinuousLinearMap.adjoint P) (D (P v)) (H (P v))


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
