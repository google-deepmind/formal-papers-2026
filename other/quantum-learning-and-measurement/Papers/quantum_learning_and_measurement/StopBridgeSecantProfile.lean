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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantControl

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
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
variable (T : Declared.Schedules I)
/-- `All` is given by `∀ i, ∀ j < (σ i).length, ∀ v, Regular ((σ i).menu j) v`. -/
def All (σ : I → Segment E) := ∀ i, ∀ j < (σ i).length, ∀ v, Regular ((σ i).menu j) v

/-- `localTests` is given by `fun _ _ P => Local (Flexible σ) T.paths P`. -/
def localTests (σ : I → Segment E) (T : Declared.Schedules I) : Procedures E :=
  fun _ _ P => Local (Flexible σ) T.paths P

theorem local_bound (h : All σ) (hp : Local (Flexible σ) T.paths P) :
    LawBound P (T.value σ) :=
  hp.law (fun v => uniform fun i j hj => h i j hj v) (honest (flexible_bound σ))
    T.finite (fun _ hQ => hQ.lawBound (flexible_bound σ) (T.dominates σ))

theorem local_benchmark (h : All σ) :
    Benchmark (T.simple σ) (localTests σ T) (T.attainable σ) (T.value σ) :=
  ⟨(T.flexible σ).toSupports,(T.flexible σ).realized,
    fun hp => Local.finite ((T.flexible σ).allows hp),
    fun hp => local_bound T h hp⟩

theorem benchmark (h : All σ) :
    Benchmark (T.simple σ) (Schedules.Settings.settings σ T) (T.attainable σ) (T.value σ) := by
  refine ⟨(T.flexible σ).toSupports,(T.flexible σ).realized,?_,?_⟩
  · intro Ω _ P hp
    obtain ⟨α,_,_,Z,hz,ht,hQ⟩ := (T.flexible σ).allows hp
    exact ⟨α,_,_,Z,hz,ht,Schedules.Program.finite hQ⟩
  · intro Ω _ P hp
    exact local_bound T h (local_of_measured (honest (flexible_bound σ)) T.finite hp)

theorem maximum (h : All σ) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Schedules.Realizable (Flexible σ) T.paths P ∧ StopFilter.information (observe v P) = z}
      (T.value σ v) := by
  constructor
  · obtain ⟨Ω,_,P,⟨α,_,_,Z,hz,ht,hQ⟩,he⟩ := (T.menu_maximum σ v).1
    exact ⟨Ω,_,P,⟨α,_,_,Z,hz,ht,Schedules.Program.finite hQ⟩,he⟩
  · rintro _ ⟨Ω,_,P,hQ,rfl⟩
    exact ((benchmark T h).upper_law hQ).info v

theorem precision (h : All σ) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (Schedules.Settings.settings σ T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (Schedules.Settings.settings σ T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) :=
  (benchmark T h).exact g hg

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
