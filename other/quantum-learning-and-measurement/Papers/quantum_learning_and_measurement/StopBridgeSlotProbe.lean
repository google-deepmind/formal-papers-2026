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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotMarginal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {P : ι → Matrix (B × A) (D × D) ℂ}
  {F : Operation (D × D) (B × A)}

/-- `Preserves` is given by `∀ C, Channel C → marginal B A (F C) = 1`. -/
def Preserves (F : Operation (D × D) (B × A)) : Prop :=
  ∀ C, Channel C → marginal B A (F C) = 1

omit [DecidableEq ι] [DecidableEq B] in
omit [Fintype A] in
theorem packed_gram [Finite A] (hp : Preserves (applyK P)) :
    ∃ G : Mat (D × A), G.PosSemidef ∧ (packed P)ᴴ * packed P = carry D G := by
  let _ := Fintype.ofFinite A
  apply channel_gram_factor
  intro x hx
  by_cases hd : Nonempty D
  · have ht (C) (hc : Channel C) :
        ((channelPin (packed P) x)ᴴ * channelPin (packed P) x * C).trace = 1 := by
      rw [marginal_pin,hp C hc,Matrix.one_mulVec,dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hx]
      simp
    obtain ⟨ρ,_,_,he⟩ := single_slot_density (posSemidef_conjTranspose_mul_self _) ht
    exact ⟨ρᵀ,he⟩
  have : IsEmpty D := not_nonempty_iff.mp hd
  refine ⟨0,?_⟩
  ext u
  exact isEmptyElim u.1

omit [DecidableEq ι] [Fintype ι] [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem packed_apply (P : ι → Matrix (B × A) (D × D) ℂ) (X : Mat D)
    (i : ι) (u : B × A) :
    (packed P * channelEmbed (a:=A) X) (u.1,i) u.2 = (P i *ᵥ choiKet X) u := by
  simp [Matrix.mul_apply,packed,channelEmbed,Fintype.sum_prod_type,
    Matrix.mulVec,dotProduct,choiKet,mul_ite]

omit [DecidableEq ι] [DecidableEq D] [DecidableEq B] [Fintype B] in
theorem packed_reduced (P : ι → Matrix (B × A) (D × D) ℂ) (X : Mat D) :
    reduced (packed P * channelEmbed X) = applyK P (choiOp X) := by
  rw [reduced,operator,applyK_eval]
  refine sum_congr rfl fun i _ => ?_
  rw [choiOp,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  simp only [vectorChoi,split,Matrix.of_apply,packed_apply]

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
