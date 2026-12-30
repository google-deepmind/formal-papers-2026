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

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Papers.quantum_learning_and_measurement.CombFactorCommon
public import Papers.quantum_learning_and_measurement.PulseDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matrix gates acting on Euclidean vectors
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace

/-- Abbreviation for `EuclideanSpace ℂ A`. -/
abbrev Ket (A : Type) := EuclideanSpace ℂ A

variable {A B E : Type} [Fintype A] [Fintype B]

open Polynomial

/-- `act` is given by `WithLp.toLp 2 (U *ᵥ x.ofLp)`. -/
def act (U : Matrix B A ℂ) (x : Ket A) : Ket B :=
  WithLp.toLp 2 (U *ᵥ x.ofLp)

omit [Fintype B] in
theorem act_smul (U : Matrix B A ℂ) (x : Ket A) (c : ℂ) :
    act (c • U) x = c • act U x := by
  rw [act, Matrix.smul_mulVec, WithLp.toLp_smul, act]

theorem act_inner (U V : Matrix B A ℂ) (x y : Ket A) :
    ⟪act U x, act V y⟫_ℂ = star x.ofLp ⬝ᵥ (Uᴴ * V) *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, act, act, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem act_isometric [DecidableEq A] {U : Matrix B A ℂ} (h : Isometric U) (x y : Ket A) :
    ⟪act U x, act U y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [act_inner, h, one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem act_polynomial {n : ℕ} (P : Matrix B A ℂ[X]) (hp : ∀ i j, (P i j).natDegree ≤ n)
    (x : Ket A) : Pulse.PolyVec n (fun z => act (value P z) x) := by
  intro y
  refine ⟨∑ i, ∑ j, P i j * C (x j * conj (y i)), ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      natDegree_sum_le_of_forall_le _ _ (fun j _ =>
        (natDegree_mul_C_le _ _).trans (hp i j)))
  · intro z
    simp only [EuclideanSpace.inner_eq_star_dotProduct, act, dotProduct, Matrix.mulVec,
        eval_finsetSum, eval_mul, eval_C, Finset.sum_mul,
      Pi.star_apply, Complex.star_def, value_apply, mul_assoc]

theorem act_slope {B : Type} [Finite B] {U : ℂ → Matrix B A ℂ}
    (h : HasSlope U (slope U)) (x : Ket A) :
    let _ := Fintype.ofFinite B
    HasDerivAt (fun z => act (U z) x) (act (slope U) x) 1 := by
  let _ := Fintype.ofFinite B
  have hf : HasDerivAt (fun z => U z *ᵥ x.ofLp) (slope U *ᵥ x.ofLp) 1 := by
    apply hasDerivAt_pi.mpr
    intro i
    exact HasDerivAt.fun_sum fun j _ => (h i j).mul_const (x j)
  exact (EuclideanSpace.equiv B ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hf

variable [Fintype E]

/-- `ketColumn` is given by `WithLp.toLp 2 (ξ.col e)`. -/
def ketColumn (ξ : Matrix A E ℂ) (e : E) : Ket A :=
  WithLp.toLp 2 (ξ.col e)

theorem gateCost_sum (κ : ℝ) (U : ℂ → Matrix B A ℂ) (ξ : Matrix A E ℂ) :
    gateCost κ U ξ =
      ∑ e, 2 * κ * (⟪act (U 1) (ketColumn ξ e), act (slope U) (ketColumn ξ e)⟫_ℂ).re := by
  simp only [gateCost, overlap, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Finset.mul_sum, act_inner, ketColumn,
    Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.col_apply]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
