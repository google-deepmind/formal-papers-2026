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

public import Papers.quantum_learning_and_measurement.StopBridgeFeedPlan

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
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
namespace Feed
open QuantumLearning.StopBridge.MeasurablePolicy.Packet (view on off decode instrument)
variable [Fintype J] {U : J → Mat α} {V : J → Mat β} {L : Ω → J → ℝ}
variable [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ] {good : ι → Prop}
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  {C : ∀ j, Operation α (A j)} {Q : ι → Ω → J → ℝ}

omit [Fintype J] in
theorem outside [Finite J] (hu : ∀ j, (U j).PosSemidef)
    (hc : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
    (hm : ∀ y j, AEStronglyMeasurable (fun i => Q i y j) μ)
    (h : ∀ i, good i → Protocol (sampled (Flexible σ) ρ) Ω S ((C i).push ∘ U) (Q i)) :
    Protocol (sampled (Flexible σ) ρ) Ω S U (Aggregate μ Q) := by
  let _ := Fintype.ofFinite J
  have hs := sampled_model (honest (flexible_bound σ)) ρ
  exact select (R:=@Declared.Protocol J I (sampled (Flexible σ) ρ) Ω _ S)
    (fun h k => .process h k) (fun h w _ => Schedules.scale h w)
    hc hg hm (show (⊤ : Submodule ℝ (J → ℝ)).FG from Module.Finite.fg_top)
    (fun _ _ _ => Submodule.mem_top)
    (fun i hi => Schedules.distribution (h i hi) hs (fun j => (C i).push_psd (hu j))) h

omit [Fintype J] in
theorem positive (hy : controls σ i β Y) (x : E) : (Y x).PosSemidef :=
  ((honest (flexible_bound σ)).closure i (covered σ i hy)).1 x

omit [Fintype J] in
theorem supply [Finite J] {M : Report β} {G : M.events.X → Ω → E → ℝ}
    (hs : S.Finite) (hu : ∀ j, (U j).PosSemidef) (hy : ∀ x, (Y x).PosSemidef)
    (ha : Schedules.Allowed (controls σ) i Y M) (hg : M.Measurable G)
    (h : ∀ k, M.events.good k → Protocol (sampled (Flexible σ) ρ) Ω (Declared.after S i)
      (fun j => U j ⊗ₖ M.output Y k (ρ j)) (fun y => G k y ∘ ρ)) :
    Protocol (sampled (Flexible σ) ρ) Ω S U (fun y => M.expected G y ∘ ρ) := by
  let _ := Fintype.ofFinite J
  refine Schedules.supply (M:=M) (Y:=Y ∘ ρ) (G:=fun k y => G k y ∘ ρ) (i:=i)
    (sampled_model (honest (flexible_bound σ)) ρ) hs hu (fun j => hy (ρ j))
    (fun B he => covered σ i (ha B he) J ρ) (fun y j => hg y (ρ j)) h

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
