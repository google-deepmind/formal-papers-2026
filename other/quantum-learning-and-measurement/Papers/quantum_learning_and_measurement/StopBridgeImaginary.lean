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

public import Papers.quantum_learning_and_measurement.StopBridgeFirstColumn

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}


/-- `indiv` is given by `1 / (4 * (m:ℝ)^2)`. -/
def indiv (m : ℕ) : ℝ := 1 / (4 * (m:ℝ)^2)
/-- `unitReport` is given by `((1/(2*m):ℝ) : ℂ) • field a`. -/
def unitReport (m : ℕ) (a : Axes n) := ((1/(2*m):ℝ) : ℂ) • field a

theorem unitReport_anchor (m : ℕ) (a : Axes n) :
    ⟪unitReport m a,anchor n⟫_ℂ = 0 := by
  rw [unitReport,inner_smul_left,field_anchor,mul_zero]

theorem unitReport_response (hm : 0 < m) (a b : Axes n) :
    2*(m:ℝ)*(⟪unitReport m a,field b⟫_ℂ).re = if a = b then 1 else 0 := by
  rw [unitReport,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,field_real]
  split <;> field_simp

theorem unitReport_norm (m : ℕ) (a : Axes n) :
    ⟪unitReport m a,unitReport m a⟫_ℂ = (indiv m : ℂ) := by
  rw [unitReport,inner_smul_left,inner_smul_right,field_unit,Complex.conj_ofReal]
  simp only [indiv,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

theorem unitReport_gram (m : ℕ) (a b : Axes n) :
    (⟪unitReport m a,unitReport m b⟫_ℂ).re =
      (indiv m • (1 : Matrix (Axes n) (Axes n) ℝ)) a b := by
  by_cases he : a = b
  · subst b
    rw [unitReport_norm]
    simp
  rw [unitReport,unitReport,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.mul_re,Complex.mul_re,Complex.ofReal_im,field_real,ite_eq_right he]
  simp [he]

theorem real_positive {d : Type} [Finite d] {X : Mat d} (hx : X.PosSemidef) :
    (X.map Complex.re).PosSemidef := by
  let _ := Fintype.ofFinite d
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    have hh := congrArg Complex.re (Matrix.ext_iff.mpr hx.isHermitian.eq a b)
    simpa using hh
  intro v
  have hh := (hx.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))).1
  simpa [dotProduct,Matrix.mulVec,Complex.re_sum,Complex.mul_re] using hh

theorem discarded_imaginary (n : ℕ) (hm : 0 < m) :
    ∃ (ρ : Mat (Modes n)) (L : Matrix (Axes n) (Option (Axes n)) ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (fromBlocks (indiv m • (1 : Matrix (Axes n) (Axes n) ℝ)) L Lᵀ
        ((Q (A n) ρ).map Complex.re)).PosSemidef ∧
      (∀ a, L a none = 0) ∧ (∀ a b, 2*m*L a (some b) = if a = b then 1 else 0) := by
  let L := Matrix.of fun a i => (⟪unitReport m a,pureKet (ground n) (A n i)⟫_ℂ).re
  have hh := Matrix.posSemidef_conjTranspose_mul_self (ground n)ᴴ
  rw [conjTranspose_conjTranspose] at hh
  refine ⟨_,L,hh,ground_trace n,?_,?_,fun a b => unitReport_response hm a b⟩
  · let X := pureColumns (Sum.elim (unitReport m (n:=n))
      (fun i => pureKet (ground n) (A n i)))
    convert real_positive (Matrix.posSemidef_conjTranspose_mul_self X) using 1
    ext (a|a) (i|i) <;> rw [Matrix.map_apply,show X = _ from rfl,pureColumns_gram]
    · exact (unitReport_gram m a i).symm
    · rfl
    · change (⟪unitReport m i,pureKet (ground n) (A n a)⟫_ℂ).re =
        (⟪pureKet (ground n) (A n a),unitReport m i⟫_ℂ).re
      rw [← inner_conj_symm,Complex.conj_re]
    · rw [Sum.elim_inr,Sum.elim_inr,pureKet_inner]
      rfl
  · intro a
    change (⟪unitReport m a,anchor n⟫_ℂ).re = _
    rw [unitReport_anchor,Complex.zero_re]

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
