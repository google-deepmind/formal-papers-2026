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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantSample

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
theorem lift {U : J → Mat α} {R : Ω → J → ℝ}
    (h : Protocol (sampled B₀ ρ) Ω S U R) (hx : U = X ∘ ρ) :
    ∃ P, Protocol B₀ Ω S X P ∧ ∀ y j, P y (ρ j) = R y j := by
  induction h with
  | @measure α _ _ S U H hl hh =>
    rw [hx]
    exact ⟨_,.measure X hl hh,fun _ _ => rfl⟩
  | @process α H _ _ _ A _ _ C S U G hc _ ih =>
    choose P hp he using fun i => ih i (X:=(C i).push ∘ X) (by rw [hx];rfl)
    exact ⟨_,.process hc hp,fun y j => sum_congr rfl fun i _ => he i y j⟩
  | @step α β _ _ _ _ S U Y G i hy _ ih =>
    obtain ⟨Y₀,h₀,rfl⟩ := hy
    obtain ⟨P,hp,he⟩ := ih (X:=fun x => X x ⊗ₖ Y₀ x) (by rw [hx];rfl)
    exact ⟨P,.step i h₀ hp,he⟩

/-- `Local` is given by `∀ (J : Type) [Fintype J] (ρ : J → E), ∃ Q, Declared.Physical B S Q ∧ ∀ y
j, Q y (ρ j) = P y (ρ j)`. -/
def Local (B : Blocks I E) (S : Set (List I)) (P : Ω → E → ℝ) :=
  ∀ (J : Type) [Fintype J] (ρ : J → E),
    ∃ Q, Declared.Physical B S Q ∧ ∀ y j, Q y (ρ j) = P y (ρ j)

theorem local_of_measured (hb : Honest B₀) (hs : S.Finite)
    (h : Schedules.Realizable B₀ S P) : Local B₀ S P := by
  intro J _ ρ
  obtain ⟨α,_,_,Z,hz,ht,hp⟩ := simulate hb hs h ρ
  obtain ⟨Q,hq,he⟩ := lift hp (X:=fun _ => Z) rfl
  exact ⟨Q,⟨α,_,_,Z,hz,ht,hq⟩,he⟩

theorem local_of_archive (h : Reset.Reuse.Records.Archive B₀ Set.univ S P) :
    Local B₀ S P := by
  intro J _ ρ
  obtain ⟨Q,hq,he⟩ := h.reduce ρ (fun _ => Set.mem_univ _)
  exact ⟨Q,hq,fun y j => he j y⟩

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
