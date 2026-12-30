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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantBounded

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
open StopHull.Unitary

omit [Fintype α] in
theorem columns_continuous : Continuous (columns (d:=α)) := by
  apply continuous_matrix
  intro i j
  by_cases h : j.1 = j.2
  · simp only [columns,of_apply,ite_eq_left h,UnitaryMemory.choiKet]
    exact continuous_apply_apply _ _
  simp only [columns,of_apply,ite_eq_right h]
  exact continuous_const

omit [DecidableEq α] in
theorem matrix_continuous : Continuous (matrix (d:=α)) := by
  classical
  simp_rw [show (matrix (d:=α)) = (fun x => columns x * star (columns x)) from
    funext columns_factor]
  exact columns_continuous.mul columns_continuous.star

omit [CompactSpace T] [Nonempty T] in
theorem SmoothFamily.choi {F G : T → ℝ → Mat α} (h : SmoothFamily F G) :
    SmoothFamily (fun w t => matrix (F w t)) (fun w t => tangent (F w t) (G w t)) := by
  constructor
  · filter_upwards [h.diff] with r hr
    exact fun w => matrix_deriv (hr w)
  · exact fun w => matrix_continuous.continuousAt.comp (h.value w)
  intro w
  have h₁ := columns_continuous.continuousAt.comp (h.value w)
  have h₂ := columns_continuous.continuousAt.comp (h.slope w)
  exact (h₂.mul h₁.star).add (h₁.mul h₂.star)

variable [Nonempty α] {s : Settings E α T}

theorem regular_of_curves {G : T → ℝ → Mat α}
    (h : SmoothFamily (fun w t => s.U w (t • v)) G) :
    Regular s.menu v := by
  obtain ⟨k,hk,he⟩ := h.choi.bounded
  refine ⟨k,hk,?_⟩
  intro δ hd hd'
  filter_upwards [he δ hd hd'] with p hp
  rintro _ ⟨w,rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp w
  have hz : (0:ℝ) • v = 0 := zero_smul _ _
  simp only [hz] at h₁
  simp only [gradient,hz] at h₂ h₃ h₄
  exact of_norms (fun b => (StopHull.Unitary.physical (s.unitary w (sample v p.1 p.2
      b))).1.isHermitian.isSelfAdjoint)
    h₁ h₂ h₃ h₄

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
