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

public import Papers.quantum_learning_and_measurement.BlockCoherentRun
public import Papers.quantum_learning_and_measurement.BlockSample

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Both terms of the coherent block tradeoff

A single formal argument covers pathwise and expected sample budgets. The
bound without a block-size factor follows by summing the uncut information
estimate instead of truncating eigenvalues.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {R : ℕ} {Ω : Type v} [Fintype Ω] {p : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}
  {ε : ℝ} {Y : Ω → Mat (B × P)}

theorem Protocol.coherent {H : Mat (Half B × P)} {ha : Admissible H}
    {q : Coordinates (Half B × P) κ} {e : Experiment κ Ω}
    (h : Protocol H ha q R e c) :
    e.info ≤ 2 * Fintype.card (Half B × P) * e.mean c := by
  induction h with
  | stop => simp [Experiment.info_eq, Experiment.mean, Experiment.empty]
  | @step Ω I _ _ _ M _ _ r cap Γ _ f g next ih =>
    let b := r.experiment H ha q
    rw [Experiment.chain_rule, Experiment.mean_chain b f (fun y => (r.live y).card) g, mul_add]
    apply add_le_add (r.coherent H ha q)
    rw [Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih y) (b.nonneg y)

namespace Scheme

theorem coherent (h : Scheme B P R p c) (q : Coordinates (Half B × P) κ)
    {N : ℝ} (hc : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N) :
    Regular q p (2 * Fintype.card (Half B × P) * N) := by
  apply h.regular q
  intro H ha e hp he
  apply hp.coherent.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Experiment.mean, he.base]
  exact hc H ha

theorem coherent_lower (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 := by
  let : Nonempty (Half B) := half_nonempty hb
  have hi := operational (h.coherent (Coordinates.canonical _) hc) (doubles P (halves B))
    (dimension P hb) he he' hs
  have hd : 0 < (Fintype.card (Half B × P) : ℝ) := by positivity
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (real_dimension P hb) 2)
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hi]

/-- With a uniform bound on expected sample count, including arbitrary
intermediate stopping decisions. -/
theorem tradeoff_expected (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    (Fintype.card (B × P) : ℝ) ^ 3 < 324 * scale ^ 2 * N * Real.sqrt R * ε ^ 2 :=
  ⟨h.coherent_lower hb hc he he' hs, h.lower_expected hb hc he he' hs⟩

/-- Both lower bounds for every finite scheme of maximum sample count N. -/
theorem tradeoff (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    (Fintype.card (B × P) : ℝ) ^ 3 < 324 * scale ^ 2 * N * Real.sqrt R * ε ^ 2 := by
  refine h.tradeoff_expected hb ?_ he he' hs
  intro H ha
  obtain ⟨e, _, hpt⟩ := h.experiment H ha (Coordinates.canonical _)
  rw [← hpt.base]
  exact e.mean_le hc

end Scheme
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
