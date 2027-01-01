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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorInterior

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

omit [DecidableEq κ] in
theorem root_smooth (h : ℝ) : Differentiable ℝ (root (κ := κ) h) := by
  have hd (S : Finset κ) : Differentiable ℝ (fun x : κ → ℝ => ∏ i ∈ S, wave h (x i)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (((wave_smooth h).differentiable one_ne_zero).comp (differentiable_apply i)).mul ih
  exact hd _

theorem ae_cut (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    ∀ᵐ x, DifferentiableAt ℝ (cut s q h) x := by
  let r := radius (Fintype.card D) h
  have hd : LipschitzWith ‖r⁻¹‖₊ (fun t : ℝ => t/r) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq,Real.dist_eq,← sub_div,div_eq_mul_inv,abs_mul,coe_nnNorm,
      Real.norm_eq_abs,mul_comm]
  have hn := (perturb s q).lipschitzWith.norm
  have hc := (((LipschitzWith.const 2).sub (hd.comp hn)).min
    (LipschitzWith.const 1)).max (LipschitzWith.const 0)
  exact hc.ae_differentiableAt

theorem ae_amp (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    ∀ᵐ x, DifferentiableAt ℝ (amp s q h) x := by
  filter_upwards [ae_cut s q h] with x hx
  exact (root_smooth h x).mul hx

omit [Fintype κ] in
theorem has_part [Finite κ] {f : (κ → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (i : κ) :
    HasDerivAt (axis f x i) (part f x i) (x i) := by
  let _ := Fintype.ofFinite κ
  have hd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact hd.comp_hasDerivAt _ (update_deriv x i _)

theorem amp_part (hc : DifferentiableAt ℝ (cut s q h) x) (i : κ) :
    part (amp s q h) x i = grad s q h x i := by
  have hd := has_part (f := amp s q h) ((root_smooth h x).mul hc) i
  have hc' : HasDerivAt (axis (cut s q h) x i) (dc s q h x i) (x i) :=
    (has_part hc i).differentiableAt.hasDerivAt
  have he := (root_axis_deriv h x i (x i)).fun_mul hc'
  simp only [axis, Function.update_eq_self] at he
  exact hd.unique he

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
