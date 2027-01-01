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

public import Papers.quantum_learning_and_measurement.UnitaryPureRegion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The average insertion on the entire complex matrix space

A purified experiment has a single matrix K. Its sole effect Kᴴ K
is required to be normalized on independent channels. Conditioning at
each slot of the nominal unitary and averaging gives one input density
dominating the entire averaged insertion map, including its phases.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n h : Type} [Fintype n] [DecidableEq n] {m : ℕ}
  {K : Matrix h (Slots m n) ℂ} {U V X : Mat n}

/-- Purified output retaining all registers of the tester. -/
def echoState (K : Matrix h (Slots m n) ℂ) (V : Mat n) : Ket h :=
  WithLp.toLp 2 (K *ᵥ productKet m V)

/-- Matrix of the arithmetic average of the single-insertion maps. -/
def echoMean (K : Matrix h (Slots m n) ℂ) (U : Mat n) : Matrix h (n × n) ℂ :=
  matrixMean fun b : Fin m => K * attachSlot b U

/-- `echoInsert` is given by `WithLp.toLp 2 (echoMean K U *ᵥ choiKet X)`. -/
def echoInsert (K : Matrix h (Slots m n) ℂ) (U X : Mat n) : Ket h :=
  WithLp.toLp 2 (echoMean K U *ᵥ choiKet X)

theorem echoInsert_nominal (hm : 0 < m) (K : Matrix h (Slots m n) ℂ) (U : Mat n) :
    echoInsert K U U = echoState K U := by
  simp only [echoInsert, echoMean, echoState, matrixMean, Matrix.smul_mulVec, Matrix.sum_mulVec,
    ← Matrix.mulVec_mulVec, attach_nominal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')]

omit [Fintype n] in
lemma echo_carry_mean (ρ : Fin m → Mat n) :
    carry n (matrixMean ρ)ᵀ = matrixMean fun b => carry n (ρ b)ᵀ := by
  ext i j
  simp only [matrixMean, carry, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

variable [Fintype h]

theorem echoState_unit (ht : JointTester (fun _ : Unit => Kᴴ * K)) (hv : Vᴴ * V = 1) :
    ‖echoState K V‖ = 1 := by
  have hx : (Kᴴ * K * copies m (choiOp V)).trace = 1 := by
    simpa only [Fintype.sum_unique, copies] using ht.normalized _ (fun _ => unitary_channel V hv)
  rw [product_outer, trace_outer] at hx
  have hy : ‖echoState K V‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change RCLike.re ⟪act K (WithLp.toLp 2 (productKet m V)),act K (WithLp.toLp 2
      (productKet m V))⟫_ℂ = 1
    rw [act_inner, WithLp.ofLp_toLp, hx]
    rfl
  nlinarith [norm_nonneg (echoState K V)]

theorem echo_density (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) :
    ∃ ρ : Mat n, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (carry n ρᵀ - (echoMean K U)ᴴ * echoMean K U).PosSemidef := by
  classical
  have := ht.nonempty_input hm
  choose ρ hp ht' he using (fun b => conditional_density ht b hu)
  refine ⟨matrixMean ρ,matrixMean_positive hm ρ hp,matrixMean_trace hm ρ ht',?_⟩
  have hg (b : Fin m) :
      (K * attachSlot b U)ᴴ * (1 : Mat h) * (K * attachSlot b U) = carry n (ρ b)ᵀ := by
    rw [conjTranspose_mul, Matrix.mul_one, ← he]
    simp only [Fintype.sum_unique, Matrix.mul_assoc]
  have ha := mean_gram_bound hm (Matrix.PosSemidef.one (n := h) (R := ℂ))
    (fun b => K * attachSlot b U)
  rw [echo_carry_mean]
  simp only [hg] at ha
  rw [Matrix.mul_one] at ha
  exact ha

theorem echoInsert_bound {ρ : Mat n}
    (hg : (carry n ρᵀ - (echoMean K U)ᴴ * echoMean K U).PosSemidef) (X : Mat n) :
    ‖echoInsert K U X‖ ^ 2 ≤ (ρ * Xᴴ * X).trace.re := by
  have hq := hg.re_dotProduct_nonneg (choiKet X)
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, density_pairing, ← act_inner,
    inner_self_eq_norm_sq] at hq
  exact sub_nonneg.mp hq


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
