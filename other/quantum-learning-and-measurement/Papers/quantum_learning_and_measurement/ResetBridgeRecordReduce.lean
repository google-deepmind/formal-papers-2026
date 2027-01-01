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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordSelect

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}

omit [Fintype J] in
theorem Program.reduce [Finite J] (h : Program B D Ω S U) (f : J → E) (hf : ∀ j, f j ∈ D) :
    ∃ T, FiniteProgram B S T ∧ ∀ j ω, T ω (f j) = U ω (f j) := by
  let _ := Fintype.ofFinite J
  induction h with
  | read hs hh => exact ⟨_,measurement B hs hh,fun _ _ => rfl⟩
  | next i hr _ ih =>
    obtain ⟨T,ht,he⟩ := ih
    exact ⟨_,ht.step hr,fun j ω => by rw [he]⟩
  | split hc _ ih =>
    choose W hw he using ih
    exact ⟨_,FiniteProgram.process hc hw,fun j => collapse_agree _ _ (fun i => he i j)⟩
  | record hc hw _ ih => exact integrated_reduce hw hc f hf ih

theorem Program.reduce_on (h : Program B D Ω S U) (F : Set E) (hF : F.Finite) (hD : F ⊆ D) :
    ∃ T, FiniteProgram B S T ∧ ∀ e ∈ F, ∀ ω, T ω e = U ω e := by
  let _ := hF.fintype
  obtain ⟨T,hT,he⟩ := h.reduce (fun j : F => j.val) (fun j => hD j.prop)
  exact ⟨_,hT,fun e h => he ⟨e,h⟩⟩

/-- `Archive` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (ρ : Mat α) (U : Ω → E
→ Mat α →ₗ[ℝ] ℝ), ρ.PosSemidef ∧ ρ.trace = 1 ∧ Program B D Ω S U ∧ ∀ ω e, U ω e ρ = P ω e`. -/
def Archive (B : Declared.Blocks I E) (D : Set E) (S : Set (List I)) (P : Ω → E → ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (ρ : Mat α)
      (U : Ω → E → Mat α →ₗ[ℝ] ℝ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ Program B D Ω S U ∧ ∀ ω e, U ω e ρ = P ω e

theorem from_finite (h : Declared.Physical B S P) (D : Set E) : Archive B D S P := by
  obtain ⟨α,_,_,ρ,hρ,h1,hp⟩ := h
  obtain ⟨W,hw,he⟩ := program_of_protocol hp D
  exact ⟨α,_,_,ρ,W,hρ,h1,hw,he⟩

omit [Fintype J] in
theorem Archive.reduce [Finite J] (h : Archive B D S P) (f : J → E) (hf : ∀ j, f j ∈ D) :
    ∃ Q, Declared.Physical B S Q ∧ ∀ j ω, Q ω (f j) = P ω (f j) := by
  let _ := Fintype.ofFinite J
  obtain ⟨α,_,_,ρ,U,hρ,h1,hp,hU⟩ := h
  obtain ⟨T,hT,he⟩ := hp.reduce f hf
  exact ⟨_,⟨α,_,_,ρ,hρ,h1,hT (fun _ => ρ)⟩,fun j ω => by rw [he,hU]⟩

theorem Archive.endpoints (h : Archive B D S P) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ Q, Declared.Physical B S Q ∧ (∀ ω, Q ω x = P ω x) ∧ (∀ ω, Q ω y = P ω y) := by
  obtain ⟨Q,hQ,he⟩ := h.reduce (fun i : Bool => if i then x else y)
    (by intro i;split <;> assumption)
  exact ⟨Q,hQ,he true,he false⟩

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
