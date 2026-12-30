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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantAvailable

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
/-- `CompactMenus` is given by `∀ i, ∀ j < (σ i).length, Available E ((σ i).menu j)`. -/
def CompactMenus (σ : I → Segment E) := ∀ i, ∀ j < (σ i).length, Available E ((σ i).menu j)

theorem CompactMenus.all (h : CompactMenus σ) : All σ :=
  fun i j hj v => (h i j hj).regular v

open Schedules.Settings

theorem optimal (h : CompactMenus σ) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Schedules.Realizable (Flexible σ) T.paths P ∧ StopFilter.information (observe v P) = z}
      (T.value σ v) := maximum T h.all v

theorem profile (h : CompactMenus σ) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value σ v ≤ T.value σ w) ∧
      ((T.value σ v = 0 ∧ risks (settings σ T) g = ∅) ∨
       (0 < T.value σ v ∧ IsLeast (risks (settings σ T) g) (1 / T.value σ v) ∧
         1 / T.value σ v ∈ risks (Draw (T.simple σ)) g)) :=
  precision T h.all g hg

theorem attain (h : CompactMenus σ) {g : E →L[ℝ] ℝ} (hv : g v = 1)
    (hp : 0 < T.value σ v) (hm : ∀ w, g w = 1 → T.value σ v ≤ T.value σ w) :
    ∃ (ι : Type) (_ : Fintype ι) (Ω : ι → Type) (_ : ∀ i, Fintype (Ω i))
      (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (Y : (Σ i, Ω i) → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, T.simple σ (Ω i) (P i)) ∧
      Schedules.Realizable (Flexible σ) T.paths (mixed w P) ∧ Calibrated (mixed w P) Y g ∧
      risk (mixed w P) Y = 1 / T.value σ v := by
  obtain ⟨Ω,_,P,Y,hd,hy,he⟩ := (benchmark T h.all).attain hv hp hm
  have hh := (benchmark T h.all).allows hd
  cases hd with
  | @mix ι f Z d w P hc hw ht hp =>
    exact ⟨ι,f,Z,d,w,P,Y,hc,hw,ht,hp,hh,hy,he⟩

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
