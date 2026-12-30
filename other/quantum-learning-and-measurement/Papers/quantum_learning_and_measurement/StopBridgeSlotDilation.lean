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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotProbe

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

variable {L : Matrix (D × R) A ℂ} {J : Matrix (B × ι) (D × R) ℂ}

/-- Fields of `Resolves` for the companion construction: `probe`, `readout`, `action`. -/
structure Resolves (P : ι → Matrix (B × A) (D × D) ℂ) (L : Matrix (D × R) A ℂ)
    (J : Matrix (B × ι) (D × R) ℂ) : Prop where
  /-- `Resolves.probe` has type `Lᴴ * L = 1`. -/
  probe : Lᴴ * L = 1
  /-- `Resolves.readout` has type `Jᴴ * J = 1`. -/
  readout : Jᴴ * J = 1
  /-- `Resolves.action` has type `∀ X : Mat D, J * (channelTail (r:=R) X * L) = packed P *
  channelEmbed X`. -/
  action : ∀ X : Mat D, J * (channelTail (r:=R) X * L) = packed P * channelEmbed X

omit [DecidableEq ι] [DecidableEq B] in
theorem dilation (hp : Preserves (applyK P)) :
    ∃ (r : ℕ) (L : Matrix (D × Fin r) A ℂ) (J : Matrix (B × ι) (D × Fin r) ℂ),
      r ≤ Fintype.card D * Fintype.card A ∧ Minimal L ∧ Resolves P L J := by
  obtain ⟨G,hg,he⟩ := packed_gram hp
  obtain ⟨L,J,hl,hj,ha⟩ := thin_probe hg he
  refine ⟨G.rank,L,J,(rank_le_card_width _).trans_eq (Fintype.card_prod _ _),
    hl,?_,hj,ha⟩
  have hh := hp _ (unitary_channel (1:Mat D) (by simp))
  rw [← packed_reduced,← ha,Matrix.one_kronecker_one,Matrix.one_mul,
    marginal_reduced,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Lᴴ,
    hj,Matrix.mul_one] at hh
  exact hh

/-- `Resolves.sim` in the companion construction. -/
def Resolves.sim (h : Resolves P L J) : Simulator D A B where
  R := R
  κ := ι
  prep := L
  post := split J
  isometry := h.probe
  complete := (split_gram J).trans h.readout

omit [DecidableEq B] [DecidableEq ι] in
theorem Resolves.response (h : Resolves P L J) (i : ι) (X : Mat D) :
    h.sim.wire i *ᵥ choiKet X = P i *ᵥ choiKet X := by
  refine (h.sim.wire_apply i X).trans ?_
  funext u
  change (split J i * (channelTail (r:=R) X * L)) u.1 u.2 = _
  rw [← packed_apply]
  change (J * (channelTail (r:=R) X * L)) (u.1,i) u.2 = _
  rw [h.action]

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
