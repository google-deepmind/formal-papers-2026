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

public import Papers.quantum_learning_and_measurement.BlockLift
public import Papers.quantum_learning_and_measurement.BlockTradeoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Multi-block learning with physical data only

The experiment is supplied on the set of deterministic last channels.
A common smooth law on the signed subfamily is constructed from the
laboratory simulation, independently at every feedback node. There is
no regularity assumption on the learner's estimator.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P]

variable {r : ℕ} {Ω : Type v} [Fintype Ω] {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ}
  {ε : ℝ} {Y : Ω → Mat (B × P)}

/-- Reset the quantum laboratory between blocks. The next experiment may
depend on the entire previous record and use a different memory type. -/
inductive Survey (B P : Type u) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    (r : ℕ) : {Ω : Type v} → [Fintype Ω] → (Mat (B × P) → Ω → ℝ) → (Ω → ℕ) → Prop
  | stop : Survey B P r (Ω := PUnit.{v+1}) (fun _ _ => 1) (fun _ => 0)
  | step {Ω : Type v} [Fintype Ω] {M : Type u} [Fintype M] [DecidableEq M]
      {σ : Mat M} (hσ : 0 ≤ σ) (ht : Matrix.trace σ = 1)
      {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ}
      (block : Laboratory r p c 0 univ (fun _ => σ))
      {Γ : Ω → Type v} [∀ y, Fintype (Γ y)]
      (f : ∀ y, Mat (B × P) → Γ y → ℝ) (g : ∀ y, Γ y → ℕ)
      (next : ∀ y, Survey B P r (f y) (g y)) :
      Survey B P r (Ω := Σ y, Γ y) (fun X z => p X z.1 * f z.1 X z.2)
        (fun z => c z.1 + g z.1 z.2)

namespace Survey

theorem realize (h : Survey B P r p c) :
    ∃ w, Scheme B P r w c ∧ ∀ H, Admissible H → w H = p ((split P (halves B)).base H) := by
  induction h with
  | stop => exact ⟨_, .stop, fun _ _ => rfl⟩
  | @step Ω _ M _ _ σ hσ ht p c block Γ _ f g next ih =>
    obtain ⟨b, hb, he⟩ := block.realize hσ ht
    choose w hw hm using ih
    have hcap : Fintype.card (Slot.{v} r) ≤ r := by simp [Slot]
    refine ⟨fun H z => b.prob H z.1 * w z.1 H z.2, ?_, ?_⟩
    · have hc : c = fun y => (b.live y).card := funext fun y => (hb y).symm
      rw [hc]
      exact .step b hcap w g hw
    · intro H ha
      funext z
      dsimp only
      rw [hm z.1 H ha, BlockRun.prob, he _ _ (valid (halves B) H ha)]

/-- Restriction to the signed family is justified from the device
trace and positivity constraints. -/
theorem signed (h : Survey B P r p c)
    (hs : ∀ X, Device X → Succeeds (p X) (fun y => BinaryClose X (Y y) ε)) :
    ∃ w, Scheme B P r w c ∧ Learns (split P (halves B)) w Y ε ∧
      ∀ H, Admissible H → w H = p ((split P (halves B)).base H) := by
  obtain ⟨w, hw, he⟩ := h.realize
  refine ⟨w, hw, ?_, he⟩
  intro H ha
  rw [he H ha]
  exact hs _ (valid _ H ha)

theorem tradeoff_expected (h : Survey B P r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ X, Device X → ∑ y, p X y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : ∀ X, Device X → Succeeds (p X) (fun y => BinaryClose X (Y y) ε)) :
    (Fintype.card (B × P) : ℝ) ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    (Fintype.card (B × P) : ℝ) ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  obtain ⟨w, hw, hg, hprob⟩ := h.signed hs
  refine hw.tradeoff_expected hb ?_ he he' hg
  intro H ha
  rw [hprob H ha]
  exact hc _ (valid _ H ha)

theorem tradeoff (h : Survey B P r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : ∀ X, Device X → Succeeds (p X) (fun y => BinaryClose X (Y y) ε)) :
    (Fintype.card (B × P) : ℝ) ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    (Fintype.card (B × P) : ℝ) ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  obtain ⟨w, hw, hg, _⟩ := h.signed hs
  exact hw.tradeoff hb hc he he' hg

end Survey
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
