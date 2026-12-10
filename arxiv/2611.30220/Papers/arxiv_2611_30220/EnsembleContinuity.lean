/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MixedQubitExample
public import Papers.arxiv_2611_30220.ErrorCurveMonotonicity

/-!
# Compactness and continuity on the space of finite ensembles

Priors range over the closed simplex and signals over all density matrices. Adapted from
the author's Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.CompactStability

open Matrix Set Representations ClassicalCurve Measurement
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

/-- Normalized ensembles on the two fixed finite registers. -/
abbrev Ensemble (X B : Type*) [Fintype X] [Fintype B] :=
  ↥(probabilitySimplex X) × (X → {A : Matrix B B ℂ // A.PosSemidef ∧ A.trace = 1})

variable {X B : Type*} [Fintype X] [Fintype B]

private theorem compact_priors (X : Type*) [Fintype X] : IsCompact (probabilitySimplex X) := by
  have box := isCompact_pi_infinite (fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
  apply box.of_isClosed_subset
  · change IsClosed ({p : X → ℝ | ∀ i, 0 ≤ p i} ∩ {p | ∑ i, p i = 1})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro p hp i
    refine ⟨hp.1 i, ?_⟩
    rw [← hp.2]
    exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)

private theorem compact_signals (B : Type*) [Fintype B] :
    IsCompact {A : Matrix B B ℂ | A.PosSemidef ∧ A.trace = 1} := by
  classical
  apply (isCompact_effect_interval (B := B)).of_isClosed_subset
  · change IsClosed ({A : Matrix B B ℂ | A.PosSemidef} ∩ {A | A.trace = 1})
    apply IsClosed.inter
    · simpa only [← Matrix.nonneg_iff_posSemidef] using
        (isClosed_le continuous_const continuous_id : IsClosed {A : Matrix B B ℂ | 0 ≤ A})
    · exact isClosed_eq (by fun_prop) continuous_const
  · rintro A ⟨hA, ht⟩
    refine ⟨hA.nonneg, ?_⟩
    let p := hA.isHermitian.eigenvalues
    let T := Unitary.conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary
    obtain ⟨hp, hs⟩ := spectral_prob hA ht
    have hle (i : B) : p i ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
    have hdiag : (1 - diagonal (fun i ↦ (p i : ℂ))).PosSemidef := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
      apply Matrix.PosSemidef.diagonal
      intro i
      exact sub_nonneg.mpr (by simpa [Complex.le_def] using hle i)
    have h := map_nonneg T hdiag.nonneg
    rw [map_sub, map_one, ← show A = T (diagonal (fun i ↦ (p i : ℂ))) from
      hA.isHermitian.spectral_theorem] at h
    exact sub_nonneg.mp h

theorem compact_ensembles : CompactSpace (Ensemble X B) := by
  let : CompactSpace ↥(probabilitySimplex X) := isCompact_iff_compactSpace.mp (compact_priors X)
  let : CompactSpace {A : Matrix B B ℂ // A.PosSemidef ∧ A.trace = 1} :=
    isCompact_iff_compactSpace.mp (compact_signals B)
  infer_instance

/-- Subnormalized signal matrices of the ensemble. -/
@[expose] def blocks (E : Ensemble X B) := signalBlocks E.1.val (fun x ↦ (E.2 x).val)

private theorem blocks_continuous (x : X) : Continuous (fun E : Ensemble X B ↦ blocks E x) := by
  exact ((continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd))

variable [DecidableEq B]

/-- Optimal discrimination error, using all label-indexed POVMs. -/
@[expose] def error (E : Ensemble X B) := 1 - guessingProbability (blocks E)

theorem error_continuous : Continuous (error (X := X) (B := B)) := by
  let f (E : Ensemble X B) (M : X → Matrix B B ℂ) := success (blocks E) M
  have hc : Continuous ↿f := by
    change Continuous (fun z : Ensemble X B × (X → Matrix B B ℂ) ↦
      ∑ x, (z.2 x * blocks z.1 x).trace.re)
    apply continuous_finsetSum
    intro x _
    have hb := (blocks_continuous (B := B) x).comp (continuous_fst (Y := X → Matrix B B ℂ))
    fun_prop (disch := assumption)
  exact continuous_const.sub (isCompact_labelled_povms.continuous_sSup hc)

variable [DecidableEq X]

/-- Difference between the sharp curve and the conditional subentropy of the ensemble. -/
@[expose] def gap (m : ℕ) (E : Ensemble X B) := phi m (error E) - conditionalQ (blocks E)

omit [DecidableEq B] in
theorem record_continuous : Continuous (fun E : Ensemble X B ↦ jointState (blocks E)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun E : Ensemble X B ↦ if i.1 = j.1 then blocks E i.1 i.2 j.2 else 0)
  split_ifs
  · exact (continuous_apply j.2).comp ((continuous_apply i.2).comp (blocks_continuous i.1))
  · exact continuous_const

omit [DecidableEq B] in
/-- The joint state of a finite ensemble is positive semidefinite and has unit trace. -/
theorem record_density (E : Ensemble X B) :
    let A := blocks E
    (jointState A).PosSemidef ∧ (jointState A).trace = 1 := by
  intro A
  obtain ⟨hA, ht⟩ := blocks_density E.1.val E.1.property (fun x ↦ (E.2 x).val)
    (fun x ↦ (E.2 x).property)
  let W (x : X) := diagonal (fun j : X ↦ if j = x then (1 : ℂ) else 0)
  have hw x : (W x).PosSemidef := Matrix.PosSemidef.diagonal fun j ↦ by split_ifs <;> simp
  have hj : jointState A = ∑ x, W x ⊗ₖ A x := by
    ext ⟨x, b⟩ ⟨y, c⟩
    by_cases h : x = y
    · subst y
      simp [W, jointState, Matrix.sum_apply, Matrix.kroneckerMap_apply, ite_mul]
    · simp [W, jointState, Matrix.sum_apply, Matrix.kroneckerMap_apply, h]
  constructor
  · rw [hj]
    exact Matrix.posSemidef_sum _ fun x _ ↦ (hw x).kronecker (hA x)
  · calc
      (jointState A).trace = ∑ x, (A x).trace := by
        simp [Matrix.trace, jointState, Fintype.sum_prod_type]
      _ = 1 := (Matrix.trace_sum _ _).symm.trans ht

theorem gap_continuous (m : ℕ) (hn : Fintype.card X = m + 2) :
    Continuous (gap (X := X) (B := B) m) := by
  have hc := (phi_continuous m).comp_continuous error_continuous (fun E : Ensemble X B ↦ by
    have hr := optimal_error_range m hn E.1.val E.1.property _ (fun x ↦ (E.2 x).property)
    exact ⟨hr.1, hr.2.trans (uniformError_mem m).2⟩)
  have havg : Continuous (fun E : Ensemble X B ↦ ∑ x, blocks E x) :=
    continuous_finsetSum _ fun x _ ↦ blocks_continuous x
  have hd (E : Ensemble X B) : (∑ x, blocks E x).PosSemidef ∧ (∑ x, blocks E x).trace = 1 := by
    obtain ⟨hA, ht⟩ := blocks_density E.1.val E.1.property _ (fun x ↦ (E.2 x).property)
    exact ⟨Matrix.posSemidef_sum _ (fun x _ ↦ hA x), ht⟩
  exact hc.sub ((continuousOn_matrixSubentropy.comp_continuous record_continuous record_density).sub
    (continuousOn_matrixSubentropy.comp_continuous havg hd))

theorem gap_nonneg (m : ℕ) (hn : Fintype.card X = m + 2) (E : Ensemble X B) : 0 ≤ gap m E :=
  sub_nonneg.mpr (optimal_discrimination_bound m hn E.1.val E.1.property _
    (fun x ↦ (E.2 x).property)).2.1

end Papers.arxiv_2611_30220.CompactStability
