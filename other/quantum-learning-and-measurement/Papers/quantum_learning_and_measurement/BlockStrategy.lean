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

public import Papers.quantum_learning_and_measurement.BlockEffects

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The strategy seminorm over positive normalized tester effects

Its definition uses binary effects only. Grouping a general finite
measurement by the signs of its responses proves the equivalent
finite-outcome formulation. Every response is bounded by the trace norm.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y : Mat (B × T × A)}

/-- `responses` is given by `{z | ∃ E F, Binary pre E F ∧ z = |pair E X| + |pair F X|}`. -/
def responses (pre : Earlier T) (X : Mat (B × T × A)) : Set ℝ :=
  {z | ∃ E F, Binary pre E F ∧ z = |pair E X| + |pair F X|}

/-- `strategyNorm` is given by `sSup (responses pre X)`. -/
def strategyNorm (pre : Earlier T) (X : Mat (B × T × A)) := sSup (responses pre X)

theorem response_bound (pre : Earlier T) (X : Mat (B × T × A)) :
    ∀ z ∈ responses pre X, z ≤ traceNorm X := by
  rintro z ⟨E, F, h, rfl⟩
  exact sum_bound h.1 h.2.1 h.bounded X

omit [DecidableEq B] in
theorem Binary.le (h : Binary pre E F) (X : Mat (B × T × A)) :
    |pair E X| + |pair F X| ≤ strategyNorm pre X := by
  classical
  exact le_csSup (s := responses pre X) ⟨traceNorm X, fun z hz => response_bound pre X z hz⟩
    ⟨E, F, h, rfl⟩

omit [DecidableEq B] in
theorem Effects.binary {f : Ω → Mat (B × T × A)} (h : Effects pre f) (X : Mat (B × T × A)) :
    ∃ E F, Binary pre E F ∧ ∑ y, |pair (f y) X| = |pair E X| + |pair F X| := by
  let good := fun y => 0 ≤ pair (f y) X
  let a := univ.filter good
  let b := univ.filter (fun y => ¬good y)
  have he : ∑ y ∈ a, f y + ∑ y ∈ b, f y = ∑ y, f y :=
    sum_filter_add_sum_filter_not _ good _
  have hg (y : Ω) (hy : y ∈ a) : 0 ≤ pair (f y) X := (mem_filter.mp hy).2
  have hb (y : Ω) (hy : y ∈ b) : pair (f y) X ≤ 0 :=
    le_of_not_ge (show ¬good y from (mem_filter.mp hy).2)
  refine ⟨∑ y ∈ a, f y, ∑ y ∈ b, f y,
    ⟨sum_nonneg (fun y _ => h.1 y), sum_nonneg (fun y _ => h.1 y), by rw [he]; exact h.2⟩, ?_⟩
  have hs (s : Finset Ω) : pair (∑ y ∈ s, f y) X = ∑ y ∈ s, pair (f y) X := by
    simp only [pair, Finset.sum_mul, trace_sum, Complex.re_sum]
  rw [hs, hs, abs_of_nonneg (sum_nonneg hg), abs_of_nonpos (sum_nonpos hb),
    ← sum_filter_add_sum_filter_not univ good, ← sum_neg_distrib]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun y hy => abs_of_nonneg (hg y hy)))
    (sum_congr rfl (fun y hy => abs_of_nonpos (hb y hy)))

omit [DecidableEq B] in
theorem Effects.le {f : Ω → Mat (B × T × A)} (h : Effects pre f) (X : Mat (B × T × A)) :
    ∑ y, |pair (f y) X| ≤ strategyNorm pre X := by
  classical
  obtain ⟨_, _, ht, he⟩ := h.binary X
  rw [he]
  exact ht.le _

variable [Nonempty A] [Nonempty B]

omit [DecidableEq B] in
theorem responses_nonempty (pre : Earlier T) (X : Mat (B × T × A)) :
    (responses pre X).Nonempty := by
  classical
  have h := bell_binary pre (zero_le_one (α := Mat (B × T × A)))
    (le_refl (0 : Mat (B × T × A))) (add_zero _)
  exact ⟨_, _, _, h, rfl⟩

omit [DecidableEq B] in
theorem strategy_le_iff {t : ℝ} :
    strategyNorm pre X ≤ t ↔ ∀ E F, Binary pre E F → |pair E X| + |pair F X| ≤ t := by
  classical
  constructor
  · exact fun h _ _ hf => (hf.le _).trans h
  · intro h
    apply csSup_le (responses_nonempty pre X)
    rintro _ ⟨E, F, hf, rfl⟩
    exact h E F hf

theorem strategy_le_trace (pre : Earlier T) (X : Mat (B × T × A)) :
    strategyNorm pre X ≤ traceNorm X :=
  csSup_le (responses_nonempty pre X) (fun z hz => response_bound pre X z hz)

theorem strategy_lower (pre : Earlier T) (hx : IsSelfAdjoint X) :
    traceNorm (normalized X) ≤ strategyNorm pre X := by
  have hm : IsSelfAdjoint (normalized X) :=
    IsSelfAdjoint.smul (invCard_nonneg _).isSelfAdjoint hx
  obtain ⟨E, he, ht⟩ := helstrom hm
  have h := (bell_binary pre he.nonneg he.one_sub_nonneg (add_sub_cancel _ _)).le X
  rwa [bell_pair, bell_pair, ht] at h

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
