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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantProfile
public import Papers.quantum_learning_and_measurement.StopBridgeSettings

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

variable {T V : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : T → ℝ → V}
/-- A continuous derivative along the chosen direction, jointly at
each setting and the operating point. -/
structure SmoothFamily (f g : T → ℝ → V) : Prop where
  /-- `SmoothFamily.diff` has type `∀ᶠ r in 𝓝 (0:ℝ), ∀ w, HasDerivAt (f w) (g w r) r`. -/
  diff : ∀ᶠ r in 𝓝 (0:ℝ), ∀ w, HasDerivAt (f w) (g w r) r
  /-- `SmoothFamily.value` has type `∀ w, ContinuousAt (fun p : T × ℝ => f p.1 p.2) (w,0)`. -/
  value : ∀ w, ContinuousAt (fun p : T × ℝ => f p.1 p.2) (w,0)
  /-- `SmoothFamily.slope` has type `∀ w, ContinuousAt (fun p : T × ℝ => g p.1 p.2) (w,0)`. -/
  slope : ∀ w, ContinuousAt (fun p : T × ℝ => g p.1 p.2) (w,0)

omit [CompactSpace T] [Nonempty T] [NormedSpace ℝ V] in
theorem nominal (h : ∀ w, ContinuousAt (fun p : T × ℝ => f p.1 p.2) (w,0)) :
    Continuous (fun w => f w 0) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  exact (h w).comp (f:=fun z : T => (z,(0:ℝ))) (continuous_id.prodMk continuous_const).continuousAt

omit [Nonempty T] [NormedSpace ℝ V] in
theorem uniform_near (h : ∀ w, ContinuousAt (fun p : T × ℝ => f p.1 p.2) (w,0))
    (he : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ w, ‖f w r - f w 0‖ ≤ ε := by
  let U : Set (T × ℝ) := {p | ‖f p.1 p.2 - f p.1 0‖ < ε}
  have hs : Set.univ ×ˢ ({0} : Set ℝ) ⊆ interior U := by
    rintro ⟨w,x⟩ ⟨_,hx⟩
    obtain rfl : x = 0 := hx
    apply mem_interior_iff_mem_nhds.mpr
    have hn := (h w).sub ((nominal h).comp continuous_fst).continuousAt
    exact hn.norm.eventually (gt_mem_nhds (by simpa only [Pi.sub_apply,Function.comp_apply,
      sub_self,norm_zero] using he))
  obtain ⟨U₁,U₂,_,ho,hu,hv,hs'⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x:=(0:ℝ))) isOpen_interior hs
  filter_upwards [ho.mem_nhds (hv (Set.mem_singleton 0))] with t ht
  intro w
  exact le_of_lt (show ‖f w t - f w 0‖ < ε from
    interior_subset (hs' (show (w,t) ∈ U₁ ×ˢ U₂ from ⟨hu (Set.mem_univ w),ht⟩)))

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
