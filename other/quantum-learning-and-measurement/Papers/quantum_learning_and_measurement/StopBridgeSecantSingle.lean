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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantSmooth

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
variable [Nonempty α] {s : Settings E α T}
/-- `Qualified` is given by `∃ k : ℝ, 1 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ p in pair, Contact 1
(Choi a ∘ sample v p.1 p.2) p.1 p.2 δ k`. -/
def Qualified (a : Gate E) (v : E) :=
  ∃ k : ℝ, 1 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ᶠ p in pair, Contact 1 (Choi a ∘ sample v p.1 p.2) p.1 p.2 δ k

omit [FiniteDimensional ℝ E] in
theorem gate (a : Gate E) (v : E) : Qualified a v := by
  let K := max 1 (max ‖a.choi v 0‖ (1 + ‖a.velocity v‖))
  have hk : 1 ≤ K := le_max_left _ _
  have h₁ : ‖a.choi v 0‖ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : 1 + ‖a.velocity v‖ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  intro δ hd hd'
  have hl : Tendsto (gradient (a.choi v)) punctured (𝓝 (a.velocity v)) := by
    simpa only [zero_add,gradient,punctured] using! hasDerivAt_iff_tendsto_slope_zero.mp
        (a.choi_deriv v)
  have he := Metric.tendsto_nhds.mp hl (δ/2) (by positivity)
  filter_upwards [he.prod_mk he] with p hp
  have ht := hp.1.le
  have hu := hp.2.le
  rw [dist_eq_norm] at ht hu
  have hz : Choi a (0:E) = a.choi v 0 := by simp [Choi,Schedules.Settings.choi,Gate.choi,Gate.path]
  refine of_norms (fun b =>
    (StopHull.Unitary.physical (a.unitary (sample v p.1 p.2 b))).1.isHermitian.isSelfAdjoint)
    (by rw [Function.comp_apply,sample,hz];exact h₁) ?_ ?_ ?_
  · rw [slope,Function.comp_apply,Function.comp_apply,sample,hz]
    change ‖gradient (a.choi v) p.1‖ ≤ K
    linarith only [norm_sub_norm_le (gradient (a.choi v) p.1) (a.velocity v),ht,h₂,hd']
  · rw [slope,Function.comp_apply,Function.comp_apply,sample,hz]
    change ‖gradient (a.choi v) p.2‖ ≤ K
    linarith only [norm_sub_norm_le (gradient (a.choi v) p.2) (a.velocity v),hu,h₂,hd']
  · simp only [slope,Function.comp_apply,sample,hz]
    change ‖gradient (a.choi v) p.1 - gradient (a.choi v) p.2‖ ≤ _
    exact (norm_sub_le_norm_sub_add_norm_sub _ (a.velocity v) _).trans (by
      rw [norm_sub_rev (a.velocity v)]
      linarith only [ht,hu,mul_le_mul_of_nonneg_left hk hd.le])

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
