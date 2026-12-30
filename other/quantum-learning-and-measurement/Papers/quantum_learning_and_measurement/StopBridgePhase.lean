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

public import Papers.quantum_learning_and_measurement.StopBridgeNuisance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace PhaseGate

open CombFactor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E →L[ℝ] ℝ)

/-- `proj` is given by `Matrix.single 0 0 1`. -/
def proj : Mat (Fin 2) := Matrix.single 0 0 1

/-- `angle` is given by `(-Complex.I) • (Complex.ofRealCLM.comp a)`. -/
def angle : E →L[ℝ] ℂ := (-Complex.I) • (Complex.ofRealCLM.comp a)

/-- `evolution` is given by `(1 : Mat (Fin 2)) + (Complex.exp (angle a x) - 1) • proj`. -/
def evolution (x : E) := (1 : Mat (Fin 2)) + (Complex.exp (angle a x) - 1) • proj

theorem norm_exp (x : E) : ‖Complex.exp (angle a x)‖ = 1 := by
  have he : angle a x = ((-a x : ℝ) : ℂ) * Complex.I := by
    change -Complex.I * ↑(a x) = _
    rw [Complex.ofReal_neg]; ring
  rw [he, Complex.norm_exp_ofReal_mul_I]

theorem unitary (x : E) : (evolution a x)ᴴ * evolution a x = 1 := by
  have hz : conj (Complex.exp (angle a x)) * Complex.exp (angle a x) = 1 := by
    rw [Complex.conj_mul', norm_exp]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, evolution, proj, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.one_apply, hz]

theorem tangent : HasFDerivAt (evolution a) ((angle a).smulRight proj) 0 := by
  have h := ((((angle a).hasFDerivAt (x := 0)).cexp.sub_const 1).smul_const proj).const_add
    (1 : Mat (Fin 2))
  unfold evolution
  simp only [map_zero, Complex.exp_zero, one_smul] at h
  exact h

/-- `gate` in the companion construction. -/
def gate : Gate E where
  space := Fin 2
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  U := evolution a
  W := (angle a).smulRight proj
  unitary := unitary a
  tangent := tangent a

theorem generator (v : E) : (gate a).G v = (a v : ℂ) • proj := by
  change Complex.I • ((evolution a 0)ᴴ * ((angle a).smulRight proj v)) = _
  have he : evolution a 0 = 1 := by simp [evolution]
  rw [he, conjTranspose_one, one_mul, ContinuousLinearMap.smulRight_apply,smul_smul]
  have hi : Complex.I * angle a v = (a v : ℂ) := by
    change Complex.I * (-Complex.I * (a v : ℂ)) = _
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hi]

theorem projector (u : Ket (Fin 2)) :
    star u.ofLp ⬝ᵥ (proj *ᵥ u.ofLp) = (‖u.ofLp 0‖ : ℂ)^2 := by
  simp [proj, Matrix.single_mulVec, dotProduct, Fin.sum_univ_two, Complex.conj_mul']

variable [FiniteDimensional ℝ E]

theorem slope (u : (gate a).Probe) (v : E) :
    (gate a).slope u v = a v * ‖u.val.ofLp (0 : Fin 2)‖^2 := by
  change ((gate a).expect u v).re = _
  rw [Gate.expect, generator]
  let w : Ket (Fin 2) := u.val
  change (star w.ofLp ⬝ᵥ (((a v : ℂ) • proj) *ᵥ w.ofLp)).re = a v * ‖w.ofLp 0‖ ^ 2
  rw [Matrix.smul_mulVec, dotProduct_smul, projector,smul_eq_mul]
  norm_cast

theorem width (v : E) : (gate a).width v = |a v| := by
  apply le_antisymm
  · obtain ⟨u, hu⟩ := (gate a).extremes v
    have hb (b : Bool) : ‖(u b).val.ofLp (0 : Fin 2)‖^2 ≤ 1 := by
      have ht := EuclideanSpace.norm_sq_eq (u b).val
      have h := (u b).property
      rw [h, one_pow] at ht
      exact (single_le_sum (f := fun i => ‖(u b).val.ofLp i‖^2) (fun i _ => sq_nonneg _)
        (mem_univ (0 : Fin 2))).trans_eq ht.symm
    rw [← hu, Gate.gain]
    change (gate a).slope _ v - (gate a).slope _ v ≤ _
    rw [slope, slope, ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hb true, sq_nonneg ‖(u false).val.ofLp (0 : Fin 2)‖],
       by linarith [hb false, sq_nonneg ‖(u true).val.ofLp (0 : Fin 2)‖]⟩)
  · let u : (gate a).Pair := fun b =>
      ⟨basisKet (A := Fin 2) (if b then 1 else 0), basisKet_norm (A := Fin 2) _⟩
    have hh := (gate a).gain_abs u v
    change |(gate a).slope (u false) v - (gate a).slope (u true) v| ≤ _ at hh
    simpa [slope,u,basisKet_apply] using hh

end PhaseGate
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
