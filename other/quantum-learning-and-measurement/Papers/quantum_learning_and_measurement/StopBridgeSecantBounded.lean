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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantMean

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
omit [Nonempty T] in
theorem SmoothFamily.bounded (h : SmoothFamily f g) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ p in pair,
      ∀ w, ‖f w 0‖ ≤ k ∧ ‖gradient (f w) p.1‖ ≤ k ∧ ‖gradient (f w) p.2‖ ≤ k ∧
        ‖gradient (f w) p.1 - gradient (f w) p.2‖ ≤ δ*k := by
  obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn (nominal h.value).continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn (nominal h.slope).continuousOn
  let k := max 1 (max a (1+b))
  have hk : 1 ≤ k := le_max_left _ _
  have ha' : a ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb' : 1+b ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨k,hk,?_⟩
  intro δ hd hd'
  have hs := h.estimate (show 0 < δ/2 by positivity)
  filter_upwards [hs.prod_mk hs] with p hp
  intro w
  have h₁ := hp.1 w
  have h₂ := hp.2 w
  have hg := hb w (Set.mem_univ _)
  change ‖g w 0‖ ≤ b at hg
  refine ⟨(ha w (Set.mem_univ _)).trans ha',?_,?_,?_⟩
  · linarith only [norm_sub_norm_le (gradient (f w) p.1) (g w 0),h₁,hg,hb',hd']
  · linarith only [norm_sub_norm_le (gradient (f w) p.2) (g w 0),h₂,hg,hb',hd']
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (g w 0) _).trans ?_
    rw [norm_sub_rev (g w 0)]
    exact (add_le_add h₁ h₂).trans (by linarith only [mul_le_mul_of_nonneg_left hk hd.le])

theorem of_norms (hp : ∀ b, IsSelfAdjoint (F b))
    (hb : ‖F none‖ ≤ k) (ht : ‖slope F false t‖ ≤ k) (hu : ‖slope F true u‖ ≤ k)
    (hd : ‖slope F false t - slope F true u‖ ≤ δ * k) :
    Contact 1 F t u δ k := by
  have hs (b : Bool) (r : ℝ) : IsSelfAdjoint (slope F b r) :=
    IsSelfAdjoint.smul (show IsSelfAdjoint r⁻¹ by simp [IsSelfAdjoint])
      ((hp _).sub (hp _))
  exact ⟨PosSemidef.one,Within.norm (hp _) hb,Within.norm (hs _ _) ht,
    Within.norm (hs _ _) hu,Within.norm ((hs _ _).sub (hs _ _)) hd⟩

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
