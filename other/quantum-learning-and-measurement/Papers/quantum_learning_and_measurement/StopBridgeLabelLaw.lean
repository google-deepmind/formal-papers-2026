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

public import Papers.quantum_learning_and_measurement.StopBridgePanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p m h l : ℕ} {K : MatrixPath r p} {D : Matrix (Fin r) (Fin p) ℝ}
  {M : Matrix (Fin l) (Direction r) ℝ}

/-- `labelSlope` is given by `Matrix.of fun w i => 2 * M w none * ∑ a, (j:ℝ) * M w (some a) * D a
i`. -/
def labelSlope (M : Matrix (Fin l) (Direction r) ℝ)
    (D : Matrix (Fin r) (Fin p) ℝ) (j : ℕ) := Matrix.of fun w i =>
  2 * M w none * ∑ a, (j:ℝ) * M w (some a) * D a i

theorem Adapted.read_empty (hk : Adapted K D) (M : Matrix (Fin l) (Direction r) ℝ)
    (j : ℕ) (w : Fin l) : reading K M j 0 w = M w none ^ 2 := by
  rw [reading,((hk.vacuum j).fixed _).nominal,at_basis]
  simp [Complex.norm_real,Real.norm_eq_abs]

theorem Adapted.read_label (hk : Adapted K D) (M : Matrix (Fin l) (Direction r) ℝ)
    (j : ℕ) (w : Fin l) (i : Fin p) :
    HasDerivAt (fun t : ℝ => reading K M j (Pi.single i t) w) (labelSlope M D j w i) 0 := by
  have hd := ((hk.vacuum j).fixed M).outcome i w
  simpa only [reading,labelSlope,Matrix.of_apply,Matrix.mulVec_smul,Pi.smul_apply,at_basis,
      smul_eq_mul] using hd

theorem Adapted.labels (hk : Adapted K D) (hm : Mᵀ * M = 1) (m : ℕ) :
    Matches (fun w => M w none ^ 2) (labelSlope M D m) (repeatedLaw K M m) := by
  constructor
  · intro θ w
    exact sum_nonneg fun j _ => mul_nonneg
      (renewed_nonneg (survival_init K θ) (hk.survival_decreases θ) m j) (sq_nonneg _)
  · intro θ
    unfold repeatedLaw
    rw [sum_comm]
    simp only [← Finset.mul_sum,read_sum hm]
    exact renewed_sum (survival_init K θ) m
  · ext w
    simp [repeatedLaw,renewed_nominal hk.survival_nominal,hk.read_empty,ite_mul]
  intro i w
  have hd := HasDerivAt.fun_sum (u := range (m+1)) fun j _ =>
    (renewed_diff (z := fun t => survival K (Pi.single i t)) (hk.survival_diff i) m j).mul
      (hk.read_label M j w i)
  simpa only [repeatedLaw,Pi.mul_apply,Pi.single_zero,renewed_nominal hk.survival_nominal,
    zero_mul,zero_add,ite_mul,one_mul,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_self,
    ite_true] using hd

/-- `ratioReport` is given by `R a w / M w none`. -/
def ratioReport (M : Matrix (Fin l) (Direction r) ℝ) (R : Matrix (Fin h) (Fin l) ℝ)
    (a : Fin h) (w : Fin l) := R a w / M w none

variable {R : Matrix (Fin h) (Fin l) ℝ} {B : Matrix (Fin h) (Fin r) ℝ}

theorem label_response (hn : ∀ w, M w none ≠ 0) (hr : R * M = expanded B)
    (D : Matrix (Fin r) (Fin p) ℝ) (m : ℕ) (a : Fin h) (i : Fin p) :
    ∑ w, labelSlope M D m w i * ratioReport M R a w =
      (B * (((2:ℝ)*m) • D)) a i := by
  have hh (j : Fin r) : ∑ w, R a w * M w (some j) = B a j :=
    Matrix.ext_iff.mpr hr a (some j)
  rw [Matrix.mul_apply]
  simp only [labelSlope,Matrix.of_apply,ratioReport,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← hh j,Finset.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  have hh' := hn w
  field_simp

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
