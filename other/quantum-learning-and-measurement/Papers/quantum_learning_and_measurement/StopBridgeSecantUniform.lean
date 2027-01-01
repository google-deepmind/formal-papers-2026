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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantMixture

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
/-- `control` is given by `∀ {β : Type} [Fintype β] [DecidableEq β] {Y : E → Mat β}, B i β Y → ∃ Z
: Mat β, Z.trace = 1 ∧ Contact Z (Y ∘ sample v t u) t u δ k`. -/
def control (B : Blocks I E) (i : I) (v : E) (t u δ k : ℝ) :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] {Y : E → Mat β}, B i β Y →
    ∃ Z : Mat β, Z.trace = 1 ∧ Contact Z (Y ∘ sample v t u) t u δ k

/-- `Uniform` is given by `∀ i, ∃ k : ℝ, 0 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ p in pair, control B
i v p.1 p.2 δ k`. -/
def Uniform (B : Blocks I E) (v : E) :=
  ∀ i, ∃ k : ℝ, 0 ≤ k ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ᶠ p in pair, control B i v p.1 p.2 δ k

theorem fallback (hb : Honest B₀) (i : I) (v : E) (h : Close t u δ) :
    control B₀ i v t u δ (large t u δ) := by
  intro β _ _ Y hy
  obtain ⟨hp,ht⟩ := hb i hy
  exact ⟨reference (Y ∘ sample v t u),reference_trace (fun j => ht _),universal h (fun j => hp _)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem charge_eq {a c : I → ℝ} {l : List I} (h : ∀ i ∈ l, a i = c i) :
    charge a l = charge c l :=
  congrArg List.prod (List.map_congr_left fun i hi => congrArg (4 * ·) (h i hi))

/-- `used` is given by `⋃ l ∈ S, {i | i ∈ l}`. -/
def used (S : Set (List I)) := ⋃ l ∈ S, {i | i ∈ l}

theorem used_finite (hs : S.Finite) : (used S).Finite :=
  hs.biUnion fun l _ => l.finite_toSet

theorem Uniform.prices (h : Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᶠ p in pair, Close p.1 p.2 δ ∧ ∃ c : I → ℝ,
        (∀ i, 0 ≤ c i) ∧ (∀ l ∈ S, charge c l ≤ r) ∧
        envelope (sampled B₀ (sample v p.1 p.2)) c p.1 p.2 δ := by
  classical
  choose k hk hu using h
  obtain ⟨r,hr⟩ := (hs.image (charge k)).bddAbove
  refine ⟨max 1 r,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro δ hd hd'
  have hl : ∀ᶠ p in pair, ∀ i ∈ used S, control B₀ i v p.1 p.2 δ (k i) :=
    (eventually_all_finite (used_finite hs)).mpr fun i _ => hu i δ hd hd'
  filter_upwards [near hd hd',hl] with p hp hc
  let c := fun i => if i ∈ used S then k i else large p.1 p.2 δ
  refine ⟨hp,c,?_,?_,?_⟩
  · intro i
    unfold c
    split
    · exact hk i
    · exact large_pos hp
  · intro l hL
    have he : charge c l = charge k l := charge_eq (fun i hi =>
      ite_eq_left (Set.mem_iUnion₂.mpr ⟨l,hL,hi⟩ : i ∈ used S))
    rw [he]
    exact (hr (Set.mem_image_of_mem _ hL)).trans (le_max_right _ _)
  · rintro i β _ _ _ ⟨Y,hy,rfl⟩
    unfold c
    split
    · exact hc i (by assumption) hy
    · exact fallback hb i v hp hy

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
