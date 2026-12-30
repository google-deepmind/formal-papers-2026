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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantCompact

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
/-- Block outputs described by exact implementation on every finite
set of parameter values. The implementation may depend on the set. -/
def Closure (B : Blocks I E) : Blocks I E :=
  fun i α _ _ Y => ∀ (J : Type) [Fintype J] (ρ : J → E), sampled B ρ i α (Y ∘ ρ)

theorem Honest.closure (hb : Honest B₀) : Honest (Closure B₀) := by
  intro i β _ _ Y hy
  constructor
  · intro x
    obtain ⟨Z,hz,he⟩ := hy Unit (fun _ => x)
    rw [show Y x = Z x from congrFun he ()]
    exact (hb i hz).1 x
  intro x
  obtain ⟨Z,hz,he⟩ := hy Unit (fun _ => x)
  rw [show Y x = Z x from congrFun he ()]
  exact (hb i hz).2 x

theorem sampled_closure [Finite J] (ρ : J → E) :
    sampled (Closure B₀) ρ = sampled B₀ ρ := by
  let _ := Fintype.ofFinite J
  funext i α hα dα Z
  apply propext
  constructor
  · rintro ⟨Y,hy,rfl⟩
    exact hy J ρ
  rintro ⟨Y,hy,rfl⟩
  exact ⟨Y,fun _ _ _ => ⟨Y,hy,rfl⟩,rfl⟩

theorem local_closure (hb : Honest B₀) (hs : S.Finite)
    (h : Schedules.Realizable (Closure B₀) S P) : Local B₀ S P := by
  intro J _ ρ
  have hh := simulate hb.closure hs h ρ
  rw [sampled_closure] at hh
  obtain ⟨α,_,_,Z,hz,ht,hp⟩ := hh
  obtain ⟨Q,hq,he⟩ := lift hp (X:=fun _ => Z) rfl
  exact ⟨Q,⟨α,_,_,Z,hz,ht,hq⟩,he⟩

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
