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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedFits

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
variable [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {good : ι → Prop} {Q : ι → E → Mat β}
omit [IsFiniteMeasure μ] in
theorem envelope (hx : ∀ x, (X x).PosSemidef)
    (hn : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
    (hm : ∀ x, AEStronglyMeasurable (fun j => Q j x) μ)
    (hr : ∀ j, good j → Fits s₀ k₀ ((C j).push ∘ X) (Q j)) (x : E) :
    Integrable (fun j => Q j x) μ := by
  refine ((pairMap (X x)).toContinuousLinearMap.integrable_comp hn.integrable).mono'
    (hm x) ?_
  filter_upwards [hg] with j hj
  change ‖Q j x‖ ≤ rp (X x) ((C j).pull 1)
  rw [rp_comm,rp,← (C j).trace_push]
  exact Fits.bound (hr j hj) x ((C j).push_psd (hx x))

theorem Fits.process (hx : ∀ x, (X x).PosSemidef)
    (hn : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
    (hm : ∀ x, AEStronglyMeasurable (fun j => Q j x) μ)
    (hr : ∀ j, good j → Fits s₀ k₀ ((C j).push ∘ X) (Q j)) :
    Fits s₀ k₀ X (fun x => ∫ j, Q j x ∂μ) := by
  intro J _ ρ
  obtain ⟨n,b,w,hb,hw,_,he,ht⟩ := simultaneous hg hn.integrable
    (G:= fun i j => Q j (ρ i)) (fun i => envelope hx hn hg hm hr _)
  let F := fun i => rescale (w i) (C (b i))
  have hc : Complete F := by
    unfold Complete
    simp only [F,rescale_pull (hw _)]
    exact he.trans hn.total
  choose D hd heq using fun i => hr (b i) (hb i) ρ
  refine ⟨Packet.split D F,Packet.split_valid D F hc hd,fun j => ?_⟩
  rw [Packet.split_act]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (ht j)
  rw [rescale_push (hw i),Packet.act,Packet.run_scale]
  exact congrArg (fun M => w i • M) (heq i j)

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
