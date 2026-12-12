/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.EqualTail
public import Papers.arxiv_2611_30220.OptimalGuessingBound

/-!
# Equality and attainment for the sharp guessing bound

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix MeasureTheory Set Representations ClassicalCurve Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- The distinguished prior may be any maximizing label, including at the uniform endpoint. -/
@[expose] def extremalPure (m : ℕ) (p : X → ℝ) (ρ : X → Matrix B B ℂ) (e : ℝ) : Prop :=
  ∃ (i : X) (u : B → ℂ), amplitude u u = 1 ∧ (∀ x, ρ x = projector u) ∧
    p i = 1 - e ∧ ∀ j, j ≠ i → p j = e / (m + 1 : ℕ)

omit [DecidableEq B] in
theorem projector_density (u : B → ℂ) (hu : amplitude u u = 1) :
    (projector u).PosSemidef ∧ (projector u).trace = 1 := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  simpa only [projector, Matrix.trace_vecMulVec, amplitude, dotProduct_comm] using hu

theorem positive_equality_iff (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1)
    (he : 0 < 1 - guessingProbability (signalBlocks p ρ)) :
    let A := signalBlocks p ρ
    conditionalQ A = phi m (1 - guessingProbability A) ↔
      extremalPure m p ρ (1 - guessingProbability A) := by
  let A := signalBlocks p ρ
  obtain ⟨hp_nonneg, hp_sum⟩ := mem_simplexWeights.mp hp
  have hr := optimal_error_range m hn p hp ρ hρ
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  constructor
  · intro h
    obtain ⟨M, hM, hopt⟩ := exists_optimal i A
    obtain ⟨hA, ht⟩ := blocks_density p hp ρ hρ
    obtain ⟨hb, hpost⟩ := optimal_povm_guessing_bound m hn A hA ht M hM hopt
    have hpos : 0 < conditionalQ A := h.symm ▸ phi_pos m he hr.2
    obtain ⟨_, _, hpositiveEquality, _⟩ := proposition_six.{_, _, _, 0} p hp ρ hρ M hM
    obtain ⟨u, hu, hcommon⟩ := (hpositiveEquality hpos).mp
      (le_antisymm hb.2 (hpost.trans_eq h.symm))
    have hblocks : A = signalBlocks p (fun _ ↦ projector u) := by
      funext x
      by_cases hx : 0 < p x
      · exact congrArg (p x • ·) (hcommon x hx)
      · simp [A, signalBlocks, le_antisymm (le_of_not_gt hx) (hp_nonneg x)]
    have hg : guessingProbability A = p i := by
      rw [hblocks]
      exact guessing_identical p _ (projector_density u hu).1 (projector_density u hu).2 i
        (fun x ↦ hmax x (Finset.mem_univ _))
    have hc : conditionalQ A = classicalSubentropy p := by
      rw [hblocks]
      exact conditional_identical p hp_sum u hu
    have hh : classicalSubentropy p = phi m (1 - p i) := by
      rw [← hc, ← hg]
      exact h
    have htail := (classical_coordinate_eq_iff m hn p hp i).mp hh
    have hpi : 0 < p i := by
      have hr' := hr.2
      change 1 - guessingProbability A ≤ 1 - 1 / ((m + 2 : ℕ) : ℝ) at hr'
      rw [hg] at hr'
      linarith [show (0 : ℝ) < 1 / (m + 2 : ℕ) by positivity]
    change extremalPure m p ρ (1 - guessingProbability A)
    rw [hg]
    refine ⟨i, u, hu, ?_, by ring, htail⟩
    intro x
    apply hcommon
    by_cases hx : x = i
    · simpa only [hx] using hpi
    · rw [htail x hx]
      exact div_pos (hg ▸ he) (by positivity)
  · rintro ⟨j, u, hu, hρu, hj, htail⟩
    have hc : conditionalQ A = classicalSubentropy p := by
      have hblocks : A = signalBlocks p (fun _ ↦ projector u) :=
        funext fun x ↦ congrArg (p x • ·) (hρu x)
      rw [hblocks]
      exact conditional_identical p hp_sum u hu
    have he' : 1 - p j = 1 - guessingProbability A := by linarith
    change conditionalQ A = phi m (1 - guessingProbability A)
    rw [hc, ← he']
    exact (classical_coordinate_eq_iff m hn p hp j).mpr
      (fun k hk ↦ (htail k hk).trans (congrArg (fun t : ℝ ↦ t / (m + 1 : ℕ)) he'.symm))

/-- Every admissible error is attained on the given label and signal spaces. -/
theorem curve_attainable [Nonempty B] (m : ℕ) (hn : Fintype.card X = m + 2)
    (r : ℝ) (hr : r ∈ Icc 0 (uniformError m)) :
    ∃ (w : X → ℝ) (σ : X → Matrix B B ℂ), w ∈ Set.range (simplexCoordinates X) ∧
      (∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) ∧
      1 - guessingProbability (signalBlocks w σ) = r ∧
      conditionalQ (signalBlocks w σ) = phi m r := by
  classical
  let f : X ≃ Option (Fin (m + 1)) := Fintype.equivOfCardEq (by simp [hn, Nat.add_assoc])
  let w := extremalVector m r ∘ f
  have hw := simplex_reindex _ (extremal_probability_admissible m hr) f
  let i := f.symm none
  have hi : w i = 1 - r := by simp [w, i, extremalVector]
  have hmax (x : X) : w x ≤ w i := by
    simpa only [w, i, Function.comp_apply, Equiv.apply_symm_apply] using
      extremal_none_largest m hr (f x)
  let b₀ : B := Classical.arbitrary B
  let v (b : B) : ℂ := if b = b₀ then 1 else 0
  have hv : amplitude v v = 1 := by simp [amplitude, dotProduct, v]
  obtain ⟨hP, ht⟩ := projector_density v hv
  refine ⟨w, fun _ ↦ projector v, hw, fun _ ↦ ⟨hP, ht⟩, ?_, ?_⟩
  · rw [guessing_identical w _ hP ht i hmax, hi]
    ring
  · exact (conditional_identical w (mem_simplexWeights.mp hw).2 v hv).trans
      (classical_subentropy_reindex _ f)

end Papers.arxiv_2611_30220.Measurement
