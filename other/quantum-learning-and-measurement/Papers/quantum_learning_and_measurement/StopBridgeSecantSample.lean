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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantWords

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
/-- Restriction of the entire set of available instruments to finitely
many parameter values. The physical choice remains independent of
which parameter supplied the inputs. -/
def sampled (B : Blocks I E) (ρ : J → E) : Blocks I J :=
  fun i α _ _ Z => ∃ Y, B i α Y ∧ Z = Y ∘ ρ

/-- `Honest` is given by `∀ i {β : Type} [Fintype β] [DecidableEq β] {Y : E → Mat β}, B i β Y → (∀
x, (Y x).PosSemidef) ∧ (∀ x, (Y x).trace = 1)`. -/
def Honest (B : Blocks I E) :=
  ∀ i {β : Type} [Fintype β] [DecidableEq β] {Y : E → Mat β},
    B i β Y → (∀ x, (Y x).PosSemidef) ∧ (∀ x, (Y x).trace = 1)

theorem sampled_model [Finite J] (hb : Honest B₀) (ρ : J → E) :
    Schedules.Model (sampled B₀ ρ) (fun _ => ⊤) := by
  let _ := Fintype.ofFinite J
  refine ⟨fun _ => Module.Finite.fg_top,?_⟩
  rintro i β _ _ _ ⟨Y,hy,rfl⟩
  exact ⟨fun j => (hb i hy).1 (ρ j),fun j => (hb i hy).2 (ρ j),
    fun _ => Submodule.mem_top⟩

theorem restrict (h : Schedules.Program B₀ Ω S X P) (ρ : J → E) :
    Schedules.Program (sampled B₀ ρ) Ω S (X ∘ ρ) (fun y => P y ∘ ρ) := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | @process α H _ _ _ μ _ good A _ _ C S X G hn hg hm _ ih =>
    exact .process (G:=fun i y => G i y ∘ ρ) hn hg (fun y j => hm y (ρ j)) ih
  | step i hy _ ih => exact .step i ⟨_,hy,rfl⟩ ih
  | @report α β _ _ _ _ S X Y M G i hy ha hg _ ih =>
    exact .report (M:=M) (Y:=Y ∘ ρ) (G:=fun i y => G i y ∘ ρ)
      i (fun j => hy (ρ j)) (fun C he => ⟨_,ha C he,rfl⟩)
      (fun y j => hg y (ρ j)) ih

theorem simulate [Finite J] (hb : Honest B₀) (hs : S.Finite)
    (h : Schedules.Realizable B₀ S P) (ρ : J → E) :
    Declared.Physical (sampled B₀ ρ) S (fun y => P y ∘ ρ) := by
  let _ := Fintype.ofFinite J
  obtain ⟨α,_,_,Z,hz,ht,hp⟩ := h
  exact ⟨α,_,_,Z,hz,ht,(restrict hp ρ).reduce (sampled_model hb ρ) hs (fun _ => hz)⟩

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
