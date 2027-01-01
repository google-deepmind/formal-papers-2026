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

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.quantum_learning_and_measurement.BlockResolvent
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiating the chart

The Fréchet derivative acts by a two-sided resolvent product, followed by
Hermitian projection. It is a contraction up to the chosen chart scale.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ]


/-- `pairL` in differentiating the chart. -/
def pairL (B : Mat d) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := pair B
    map_add' := fun X Y => by simp only [pair, mul_add, trace_add, Complex.add_re]
    map_smul' := fun r X => by
      change pair B (r • X) = r * pair B X
      rw [pair, mul_smul_comm, trace_smul, Complex.smul_re, smul_eq_mul, pair]
  }

/-- `hermL` is given by `LinearMap.toContinuousLinearMap herm`. -/
def hermL : Mat d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap herm

variable (q : Coordinates d κ) (β : ℝ)

/-- `assembleL` in differentiating the chart. -/
def assembleL : (κ → ℝ) →L[ℝ] Mat d :=
  LinearMap.toContinuousLinearMap {
    toFun := assemble q
    map_add' := fun x y => by simp only [assemble, Pi.add_apply, add_smul, sum_add_distrib]
    map_smul' := fun r x => by
      change assemble q (r • x) = r • assemble q x
      simp only [assemble, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  }

/-- `model` is given by `chart β (assemble q x)`. -/
def model (x : κ → ℝ) : Mat d := chart β (assemble q x)

theorem model_smooth : ContDiff ℝ 1 (model q β) := by
  let a := assembleL q
  have ha : ContDiff ℝ 1 a := a.contDiff
  have hd := (contDiff_const (c := (1 : Mat d))).add (ha.const_smul Complex.I)
  have hr : ContDiff ℝ 1 (fun x => res (assemble q x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hi := contDiffAt_ringInverse (n := 1) ℝ (unit_denom (assemble_self q x)).unit
    exact hi.comp x (f := fun x => denom (assemble q x)) hd.contDiffAt
  have hc := (hr.sub (contDiff_const (c := (1 : Mat d)))).const_smul Complex.I
  exact ((hermL (d := d)).contDiff.comp hc).const_smul β

theorem model_deriv (x u : κ → ℝ) :
    fderiv ℝ (model q β) x u =
      β • herm (res (assemble q x) * assemble q u * res (assemble q x)) := by
  let z := (unit_denom (assemble_self q x)).unit
  have h₀ := (((assembleL q).hasFDerivAt (x := x)).const_smul Complex.I).const_add (1 : Mat d)
  have h₁ := (hasFDerivAt_ringInverse (𝕜 := ℝ) z).comp x h₀
  have h₂ := (hermL.hasFDerivAt.comp x ((h₁.sub_const 1).const_smul Complex.I)).const_smul β
  rw [show fderiv ℝ (model q β) x = _ from h₂.fderiv]
  have he : (↑(z⁻¹) : Mat d) = res (assemble q x) := (Ring.inverse_unit z).symm
  rw [he]
  change β • herm (Complex.I • (-(res (assemble q x) * (Complex.I • assemble q u) *
    res (assemble q x)))) = _
  rw [mul_smul_comm, smul_mul_assoc, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem model_deriv_self (x u : κ → ℝ) :
    IsSelfAdjoint (fderiv ℝ (model q β) x u) := by
  rw [model_deriv]
  exact IsSelfAdjoint.smul (star_trivial _) (herm_self _)

theorem model_deriv_bound (x u : κ → ℝ) :
    hs (fderiv ℝ (model q β) x u) ≤ β ^ 2 * ∑ i, u i ^ 2 := by
  have h := res_norm (assemble_self q x)
  rw [model_deriv, hs_smul, ← hs_assemble q u]
  exact mul_le_mul_of_nonneg_left
    ((hs_herm _).trans ((hs_right h _).trans (hs_left h _))) (sq_nonneg _)

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
