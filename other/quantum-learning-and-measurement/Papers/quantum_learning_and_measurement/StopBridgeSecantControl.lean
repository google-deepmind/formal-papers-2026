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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantMenu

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
theorem tensor_one {a : ι → Type} [∀ j, DecidableEq (a j)] (T : Finset ι) :
    Stream.tensor (onWord T (fun j => (1 : Mat (a j)))) = 1 := Stream.tensor_one

theorem joint (h : Covers (σ i) v t u δ k) (hd : Close t u δ) (hk : 1 ≤ k) :
    control (Joint σ) i v t u δ ((4*k)^(σ i).length) := by
  intro α _ _ Y hy
  cases hy with
  | @run a ha B _ _ C hc =>
    let j := Declared.terminal (σ i) a
    have hs := branch (a:=a) (T:=range (σ i).length) h hd hk (card_range _).le
      (fun r hr => ⟨r,mem_range.mp hr,ha r⟩)
    refine ⟨_,?_,hs.push (C j)⟩
    have he := hc (fun _ => 1) (fun _ => proc_one _)
    erw [Fin.sum_univ_one] at he
    simp only [outputAt,tensor_one] at he
    exact he

theorem flexible (h : Covers (σ i) v t u δ k) (hd : Close t u δ) (hk : 1 ≤ k) :
    control (Flexible σ) i v t u δ ((4*k)^(σ i).length) := by
  intro α _ _ Y hy
  cases hy with
  | joint hx => exact joint h hd hk hx
  | @recorded J H _ _ _ S time a C ht ha hn =>
    have hs (y : H) := branch (a:=a) h hd hk (Schedules.Settings.card ht y)
      (fun j _ => ⟨time j,ht.before j,ha j⟩)
    refine ⟨_,?_,Contact.sum (fun y => (hs y).push (C y))⟩
    rw [trace_sum]
    have he := hn (fun _ => 1) (fun _ => proc_one _)
    simp only [Exclusive.branch,tensor_one] at he
    exact he

theorem uniform (h : ∀ i, ∀ j < (σ i).length, Regular ((σ i).menu j) v) :
    Uniform (Flexible σ) v := by
  intro i
  obtain ⟨k,hk,hu⟩ := combine (h i)
  refine ⟨(4*k)^(σ i).length,pow_nonneg (by linarith only [hk]) _,?_⟩
  intro δ hd hd'
  filter_upwards [near hd hd',hu δ hd hd'] with p hp h'
  exact flexible h' hp hk

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
