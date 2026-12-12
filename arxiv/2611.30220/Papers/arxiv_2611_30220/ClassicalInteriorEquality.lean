/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalContinuity
public import Papers.arxiv_2611_30220.SharpGuessingEquality

/-!
# Interior equality for the classical modulus

On the strictly increasing branch, equality in maximal coupling forces equality in
the sharp guessing bound. The common signal is then pure and the prior has equal tails.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Set Representations Measurement ClassicalCurve Continuity Pinching
open scoped BigOperators MatrixOrder ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem table_ensemble (p q : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (J : X → X → ℝ) (hJ : ∀ i j, 0 ≤ J i j) (hr : ∀ i, ∑ j, J i j = p i)
    (hc : ∀ j, ∑ i, J i j = q j) :
    ∃ ρ : X → Matrix X X ℂ, (∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1) ∧
      conditionalQ (signalBlocks p ρ) =
        classicalSubentropy (fun z : X × X ↦ J z.1 z.2) - classicalSubentropy q ∧
      matrixSubentropy (∑ x, signalBlocks p ρ x) = classicalSubentropy q ∧
      ∑ i, J i i ≤ guessingProbability (signalBlocks p ρ) := by
  classical
  let b i j := if p i = 0 then p j else J i j / p i
  have hb i : b i ∈ Set.range (simplexCoordinates X) := by
    by_cases hz : p i = 0
    · simpa [b, hz] using hp
    · apply mem_simplexWeights.mpr
      refine ⟨fun j ↦ by simp [b, hz, div_nonneg (hJ i j) ((mem_simplexWeights.mp hp).1 i)], ?_⟩
      simp [b, hz, ← Finset.sum_div, hr]
  have hab i j : p i * b i j = J i j := by
    by_cases hz : p i = 0
    · have hle := Finset.single_le_sum (s := Finset.univ) (fun k _ ↦ hJ i k) (Finset.mem_univ j)
      rw [hr, hz] at hle
      simp [hz, le_antisymm hle (hJ i j)]
    · simp only [hz, ↓reduceIte, b]
      field_simp
  let ρ i := diagonal (fun j ↦ (b i j : ℂ))
  let A := signalBlocks p ρ
  have block i : A i = diagonal (fun j ↦ (J i j : ℂ)) := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [A, ρ, signalBlocks, Matrix.smul_apply, Complex.real_smul, ← Complex.ofReal_mul, hab]
    · simp [A, ρ, signalBlocks, Matrix.smul_apply, h]
  have avg : (∑ i, A i) = diagonal (fun j ↦ (q j : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [block, h, Matrix.sum_apply, ← Complex.ofReal_sum, hc]
  have joint : jointState A = diagonal (fun z : X × X ↦ (J z.1 z.2 : ℂ)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k <;> by_cases g : j = l <;> simp [jointState, block, h, g]
  let F (i : X) := diagonal (fun j ↦ if j = i then (1 : ℂ) else 0)
  have hF : QuantumCounterexample.IsPOVM F := by
    constructor
    · intro i
      apply PosSemidef.diagonal
      intro j
      by_cases h : j = i <;> simp [h]
    · ext i j
      by_cases h : i = j
      · subst j
        simp [F, Matrix.sum_apply]
      · simp [F, h, Matrix.sum_apply]
  refine ⟨ρ, fun i ↦ diagonal_density (hb i), ?_, ?_, ?_⟩
  · change conditionalQ A = _
    rw [conditionalQ, joint, avg]
    rfl
  · change matrixSubentropy (∑ i, A i) = _
    rw [avg]
    rfl
  · have h := success_le_guessing A F hF
    simpa [success, F, block, diagonal_mul_diagonal, trace_diagonal, ite_mul] using h

/-- Oriented equality at an interior radius forces the smaller entropy to vanish
and the larger law to have the distinguished coordinate and equal tail of Theorem 13. -/
theorem classical_interior_equality (m : ℕ) (hn : Fintype.card X = m + 2)
    (p q : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (hq : q ∈ Set.range (simplexCoordinates X))
    {δ : ℝ} (h0 : 0 < δ) (hu : δ < uniformError m) (ht : totalVariation p q ≤ δ)
    (he : classicalSubentropy p - classicalSubentropy q = phi m δ) :
    classicalSubentropy q = 0 ∧ ∃ i, p i = 1 - δ ∧ ∀ j, j ≠ i → p j = δ / (m + 1 : ℕ) := by
  obtain ⟨J, hJ, hr, hc, _, herr⟩ := exists_maximal_coupling p q hp hq
  obtain ⟨ρ, hρ, hcond, havg, hsuccess⟩ := table_ensemble p q hp J hJ hr hc
  have rev := (classical_joint_guessing m hn q p hq (fun i j ↦ J j i)
    (fun i j ↦ hJ j i) hc hr).1
  let w := fun z : X × X ↦ J z.1 z.2
  have swap := classical_subentropy_reindex w (Equiv.prodComm X X)
  change classicalSubentropy (fun z : X × X ↦ J z.2 z.1) = classicalSubentropy w at swap
  rw [swap] at rev
  let A := signalBlocks p ρ
  change conditionalQ A = classicalSubentropy w - classicalSubentropy q at hcond
  have hb := (optimal_discrimination_bound m hn p hp ρ hρ).2.1
  have hrange := optimal_error_range m hn p hp ρ hρ
  have hle : 1 - guessingProbability A ≤ δ := by linarith only [hsuccess, herr, ht]
  have hlow : phi m δ ≤ conditionalQ A := by linarith only [rev, hcond, he]
  have hEq : 1 - guessingProbability A = δ := by
    apply le_antisymm hle
    by_contra! hlt
    exact ((phi_strictMono m hrange ⟨h0.le, hu.le⟩ hlt).not_ge) (hlow.trans hb)
  change conditionalQ A ≤ phi m (1 - guessingProbability A) at hb
  rw [hEq] at hb
  have H := (positive_equality_iff m hn p hp ρ hρ (hEq.symm ▸ h0)).mp
    (by change conditionalQ A = phi m (1 - guessingProbability A); rw [hEq]; exact hb.antisymm hlow)
  change extremalPure m p ρ (1 - guessingProbability A) at H
  rw [hEq] at H
  obtain ⟨i, u, hv, hcommon, hi, hj⟩ := H
  have hsum : (∑ x, signalBlocks p ρ x) = projector u := by
    simp only [signalBlocks, hcommon, ← Finset.sum_smul, (mem_simplexWeights.mp hp).2, one_smul]
  have hz : matrixSubentropy (projector u) = 0 := matrixSubentropy_pure _ hv
  rw [hsum, hz] at havg
  exact ⟨havg.symm, i, hi, hj⟩

end Papers.arxiv_2611_30220.SpectralContinuity
