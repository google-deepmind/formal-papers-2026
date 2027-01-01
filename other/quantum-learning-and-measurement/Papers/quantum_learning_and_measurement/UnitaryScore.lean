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

public import Papers.quantum_learning_and_measurement.UnitaryOutcomes
public import Papers.quantum_learning_and_measurement.UnitaryAffine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The realized covariance and every nuisance derivative
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H J : Type} [Fintype E] [DecidableEq E] [Fintype H] [Fintype J]

variable {a : H → ℝ} {b : H → Fin r → ℝ} {q : ℝ}

/-- `scaledCol` is given by `b w i / (2 * q * a w)`. -/
def scaledCol (q : ℝ) (a : H → ℝ) (b : H → Fin r → ℝ) (i : Fin r) (w : H) :=
  b w i / (2 * q * a w)

theorem Columns.zeroMean (hc : Columns q a b) (i : Fin r) :
    ∑ w, a w ^ 2 * scaledCol q a b i w = 0 := by
  calc
    _ = (∑ w, a w * b w i) / (2*q) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      have ha := hc.nz w
      simp only [scaledCol,← mul_div_assoc]
      rw [show a w ^ 2 * b w i = (a w * b w i) * a w by ring,mul_div_mul_right _ _ ha]
    _ = 0 := by rw [hc.center,zero_div]

theorem Columns.cov (hc : Columns q a b) (hq : 0 < q) (i j : Fin r) :
    ∑ w, a w ^ 2 * scaledCol q a b i w * scaledCol q a b j w =
      (((1/(4*q)) : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) i j := by
  calc
    _ = (∑ w, b w i * b w j) / (4*q^2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      have ha := hc.nz w
      unfold scaledCol
      field_simp
      ring
    _ = _ := by
      rw [hc.gram,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split <;> field_simp
      simp

theorem Columns.gain (hc : Columns q a b) (hq : 0 < q) (D : Matrix (Fin r) (Fin p) ℝ)
    (i : Fin r) (j : Fin p) :
    ∑ w, (2*a w*(∑ t, b w t * D t j)) * scaledCol q a b i w = D i j := by
  calc
    _ = (∑ t, (∑ w, b w i * b w t) * D t j) / q := by
      simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
      have ha := hc.nz w
      unfold scaledCol
      field_simp
    _ = _ := by
      simp [hc.gram,ite_mul,hq.ne']

theorem Readout.estimates [Fintype F] {Y : H → (Fin p → ℝ) → F → ℂ}
    {a : H × F → ℝ} {b : H × F → Fin r → ℝ} (hy : Readout D Y a b)
    (hc : Columns q a b) (hq : 0 < q) :
    Estimates (completeLaw Y) (settle (scaledCol q a b)) D ((1/(4*q) : ℝ) • 1) := by
  constructor
  · intro i
    rw [Fintype.sum_option]
    simp only [settle,completeLaw,mul_zero,zero_add,hy.nominal]
    exact hc.zeroMean i
  · intro i j
    rw [Fintype.sum_option]
    simp only [settle,completeLaw,mul_zero,zero_add,hy.nominal]
    exact hc.cov hq i j
  intro i j
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun w _ => (hy.variation j w).mul_const (scaledCol q a b i w))
  rw [hc.gain hq D i j] at hd
  simp only [Fintype.sum_option,settle,completeLaw,mul_zero,zero_add]
  exact hd

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
