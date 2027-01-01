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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorInformation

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


omit [Fintype κ] in
private theorem singleton_coordinate (μ : Measure ℝ) (i : κ) [ti : Fintype {j // j
    = i}]
    (f : (κ → ℝ) → ℝ) (y : {j : κ // ¬j = i} → ℝ)
    (hf : ∀ x, (∫ t, f (Function.update x i t) ∂μ) = 0) :
    (∫ t, f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ)
      (fun j => j = i)).symm (t,y)) ∂Measure.pi (fun _ : {j // j = i} => μ)) = 0 := by
  let : Unique {j // j = i} := Set.uniqueSingleton i
  let e := MeasurableEquiv.piUnique (fun _ : {j // j = i} => ℝ)
  let P := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) (fun j => j = i)
  let x : κ → ℝ := P.symm (0,y)
  have hμ := (@measurePreserving_piUnique {j // j = i} ti (fun _ => ℝ) _ _ (fun _ => μ)).symm
  refine (hμ.integral_comp' (fun t => f (P.symm (t,y)))).symm.trans ?_
  have he (t : ℝ) : P.symm (e.symm t,y) = Function.update x i t := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      simp [P]
      rfl
    · rw [Function.update_of_ne hj]
      simp [P,x,hj]
  change (∫ t, f (P.symm (e.symm t,y)) ∂μ) = 0
  simp_rw [he]
  exact hf x

private theorem sphere_zero (μ : Measure ℝ) [SigmaFinite μ] (i : κ) {f : (κ → ℝ) → ℝ}
    (hi : Integrable f (Measure.pi fun _ => μ))
    (hf : ∀ x, (∫ t, f (Function.update x i t) ∂μ) = 0) :
    (∫ x, f x ∂Measure.pi (fun _ => μ)) = 0 := by
  have hμ := (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => μ) (fun j => j = i)).symm
  refine (hμ.integral_comp' f).symm.trans ?_
  refine (integral_prod_symm _ (hμ.integrable_comp_of_integrable hi)).trans ?_
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => @singleton_coordinate κ _ μ i
    (Subtype.fintype (fun j => j = i)) f y hf)) ?_
  exact integral_zero _ _

theorem coordinate_zero (i : κ) {f : (κ → ℝ) → ℝ}
    (hi : IntegrableOn f (box κ h))
    (hf : ∀ x, (∫ t in Icc (-h) h, f (Function.update x i t)) = 0) :
    (∫ x in box κ h, f x) = 0 := by
  rw [IntegrableOn,box_eq] at hi
  rw [box_eq]
  exact sphere_zero _ i hi hf

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
