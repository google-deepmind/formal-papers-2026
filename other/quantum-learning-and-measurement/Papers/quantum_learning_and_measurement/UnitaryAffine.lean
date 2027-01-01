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

public import Papers.quantum_learning_and_measurement.UnitaryJet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reporting arbitrary linear combinations of the coordinate estimates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable {P : (Fin p → ℝ) → H → ℝ} {T : Fin r → H → ℝ}
  {V : Matrix (Fin r) (Fin r) ℝ}

/-- `mix` is given by `∑ j, M u j * T j w`. -/
def mix (M : Matrix (Fin h) (Fin r) ℝ) (T : Fin r → H → ℝ) (u : Fin h) (w : H) :=
  ∑ j, M u j * T j w

theorem mix_mean (P : H → ℝ) (T : Fin r → H → ℝ) (M : Matrix (Fin h) (Fin r) ℝ) (u : Fin h) :
    ∑ w, P w * mix M T u w = ∑ j, M u j * ∑ w, P w * T j w := by
  simp only [mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _

theorem Estimates.transform {G : Matrix (Fin r) (Fin p) ℝ} (he : Estimates P T G V)
    (M : Matrix (Fin h) (Fin r) ℝ) :
    Estimates P (mix M T) (M * G) (M * V * Mᵀ) := by
  constructor
  · intro u
    rw [mix_mean]
    simp [he.centered]
  · intro u v
    rw [mix_mean (fun w => P 0 w * Phase.UnitaryMemory.mix M T u w) T M v]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [transpose_apply,mul_comm (M v j),Matrix.mul_apply]
    congr 1
    simp only [Phase.UnitaryMemory.mix,Finset.mul_sum,Finset.sum_mul,← he.covariance]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
  intro u i
  simp_rw [mix_mean,Matrix.mul_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (he.response j i).const_mul (M u j)

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
