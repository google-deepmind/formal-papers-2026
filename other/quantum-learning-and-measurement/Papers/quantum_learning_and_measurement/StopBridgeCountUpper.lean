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

public import Papers.quantum_learning_and_measurement.StopBridgeCountLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

/-- `proposal` is given by `(m : ℂ)⁻¹ • (Θ + correction (c • (1 : Mat n)))`. -/
def proposal (m : ℕ) (c : ℂ) (Θ : Operation n n) :=
  (m : ℂ)⁻¹ • (Θ + correction (c • (1 : Mat n)))

theorem proposal_apply {m : ℕ} (hm : 0 < m) (c : ℂ) (Θ : Operation n n) (X : Mat n) :
    (m : ℂ) • proposal m c Θ X = Θ X + (c * X.trace) • (1 : Mat n) := by
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [proposal,LinearMap.smul_apply,smul_smul,mul_inv_cancel₀ hn,one_smul,
    LinearMap.add_apply,correction_apply,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,
    smul_eq_mul]

theorem proposal_UCP (hm : 0 < m) {σ c : ℂ} (hu : Θ 1 = σ • (1 : Mat n))
    (he : σ + c * Fintype.card n = m) (hp : (choi Θ + c • (1 : Mat (n × n))).PosSemidef) :
    UCP (proposal m c Θ) := by
  constructor
  · apply smul_right_injective _ (show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')
    dsimp only
    rw [proposal_apply hm,hu,Matrix.trace_one,← add_smul,he]
  rw [proposal,choi_smul,choi_add,correction_choi,transpose_smul,Matrix.transpose_one,
    smul_kronecker,one_kronecker_one]
  exact hp.smul (inv_nonnegative _)

theorem Full.proposal_transforms (hf : Full H) (hm : 0 < m) {c : ℂ}
    (hp : UCP (proposal m c Θ)) : Transforms m H (Θ ∘ H) := by
  refine ⟨_,hp,fun i => ⟨0,?_⟩⟩
  simp [proposal_apply hm,hf.traceless]

variable [Nonempty n]

theorem inverse_design (hs : 2 ≤ Fintype.card n) :
    UCP (proposal (Fintype.card n ^ 2 - 1) (Fintype.card n) (inverseTask n)) := by
  have h : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  apply proposal_UCP (by omega) inverse_one
  · rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one]; ring
  change (-bell n + (Fintype.card n : ℂ) • (1 : Mat (n × n))).PosSemidef
  rw [add_comm,← sub_eq_add_neg]
  exact perpendicular

omit [Nonempty n] in
theorem transpose_design : UCP (proposal (Fintype.card n + 1) 1 (transposeMap n)) := by
  apply proposal_UCP (by omega) transpose_one
  · simp [add_comm]
  rw [one_smul,add_comm]
  exact symmetric

omit [Nonempty n] in
theorem conjugate_design (hs : 2 ≤ Fintype.card n) :
    UCP (proposal (Fintype.card n - 1) 1 (conjugateTask n)) := by
  apply proposal_UCP (by omega) conjugate_one
  · rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  rw [one_smul,add_comm]
  exact antisymmetric

end Queries
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
