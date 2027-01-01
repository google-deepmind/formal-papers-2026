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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotDilation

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

omit [DecidableEq B] [DecidableEq ι] in
theorem Resolves.wires (h : Resolves P L J) : (fun i : ι => h.sim.wire i) = P := by
  funext i
  apply Matrix.mulVec_injective
  funext x
  exact h.response i (Matrix.of fun i j => x (i,j))

omit [DecidableEq B] [DecidableEq ι] in
theorem Resolves.transform (h : Resolves P L J) : h.sim.transform = applyK P := by
  change applyK (fun i : ι => h.sim.wire i) = _
  exact congrArg applyK h.wires

omit [DecidableEq B] in
theorem machine (hf : Complete F) (hp : Preserves F) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      Minimal S.prep ∧ S.transform = F := by
  classical
  obtain ⟨P,rfl⟩ := kraus hf.positive
  obtain ⟨r,L,J,he,hm,hh⟩ := dilation hp
  refine ⟨hh.sim,?_,hm,hh.transform⟩
  exact (Fintype.card_fin r).trans_le he

omit [Fintype A] [DecidableEq B] in
theorem machine_complete (S : Simulator D A B) : Complete S.transform :=
  applyK_complete S.wire

omit [DecidableEq B] [Fintype A] in
theorem machine_preserves [Finite A] (S : Simulator D A B) : Preserves S.transform := by
  classical
  let _ := Fintype.ofFinite A
  exact fun _ hc => ((valid_iff _).mp (S.physical hc)).2

omit [DecidableEq B] [Fintype A] in
theorem machine_iff [Finite A] (F : Operation (D × D) (B × A)) :
    (Complete F ∧ Preserves F) ↔ ∃ S : Simulator D A B, S.transform = F := by
  classical
  let _ := Fintype.ofFinite A
  constructor
  · rintro ⟨hf,hp⟩
    obtain ⟨S,_,_,hS⟩ := machine hf hp
    exact ⟨S,hS⟩
  rintro ⟨S,rfl⟩
  exact ⟨machine_complete S,machine_preserves S⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
