/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TwoDeletedRoots
public import Papers.arxiv_2612_50207.DeletedGap
import Mathlib.Tactic

/-! # Gaussian root comparison for all double deletions

For each root the full-fit score maximum ranges over rows, and the omitted-score
maximum ranges over ordered pairs. Reversing the pair tests its other omitted row
against exactly the same deleted Gram matrix. Both Grams have divisor n.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- Some two distinct omissions change one of the two leading signed roots by more than t. -/
def twoDeletionRootChangeExceeds (dim : 2 ≤ N) (x y t : ℝ) (r : Fin n → E) : Prop :=
  let Z := design r
  ∃ i j : Fin n, i ≠ j ∧ ∃ k : Fin 2,
    t < |selectedRidgeRoot x y (k.castLE dim) (leaveTwoOutGram Z i j) -
      selectedRidgeRoot x y (k.castLE dim) (empiricalGram Z)|

/-- Every doubly deleted Gram is measurable in the original sample. -/
theorem measurable_leaveTwoOutGram_rows (i j : Fin n) :
    Measurable (fun r : Fin n → E ↦ leaveTwoOutGram (design r) i j) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  change Measurable (fun r : Fin n → E ↦ (n:ℝ)⁻¹ *
    ∑ l : ↥((Finset.univ.erase i).erase j), r l a * r l b)
  fun_prop

/-- The simultaneous two-root exceedance event is Borel in the observed rows. -/
theorem measurableSet_twoDeletionRootChangeExceeds (dim : 2 ≤ N) (x y t : ℝ) :
    MeasurableSet {r : Fin n → E | twoDeletionRootChangeExceeds dim x y t r} := by
  have hG : Measurable (fun r : Fin n → E ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  simp only [twoDeletionRootChangeExceeds, ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.inter ?_ ?_
  · by_cases h : i = j <;> simp [h]
  refine MeasurableSet.iUnion fun k ↦ ?_
  let f := measurable_selectedRidgeRoot x y (k.castLE dim)
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((f.comp (measurable_leaveTwoOutGram_rows i j)).sub (f.comp hG)))

private theorem twoDeletion_root_change_of_scores (dim : 2 ≤ N) {x y b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (r : Fin n → E) (hb : 4*b^2 ≤ 1/2)
    (hf : ∀ k : Fin 2, ∀ l, ‖fittedRowScore (selectedRidgeDirection x y (k.castLE dim))
      (observationColumns r) l‖ ≤ b)
    (hd : ∀ k : Fin 2, ∀ ij : Fin n × Fin n, ‖omittedScore n
      (selectedRidgeDirection x y (k.castLE dim) (leaveTwoOutGram (design r) ij.1 ij.2))
      (r ij.1)‖ ≤ b) :
    ¬ twoDeletionRootChangeExceeds dim x y (16*b^2) r := by
  rintro ⟨i, j, hij, k, hbad⟩
  let Z := design r
  let T := leaveTwoOutGram Z i j
  let score := fun l w ↦ rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) w l
  let idx := k.castLE dim
  obtain ⟨F, hFr, hFw⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef Z) hx hy
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun l ↦ Z l.val) id
  obtain ⟨D, hDr, hDw⟩ := selectedRidgeBasis_spec T hT hx hy
  let f l := ∑ a, ‖score l (F.leading idx a)‖^2
  let d l := ∑ a, ‖score l (D.leading idx a)‖^2
  have hs (w : I → ℝ) (l : Fin n) : score l w = omittedScore n w (r l) := by
    have e : toLp 2 (Sum.elim ((Z.submatrix id Sum.inl) l) ((Z.submatrix id Sum.inr) l)) = r l := by
      ext (a|a) <;> rfl
    exact e ▸ (omittedScore_eq_rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) w l).symm
  have hf' (l : Fin n) : f l ≤ 2*b^2 := F.topTwo_leading_score_sum_le dim k (score l) fun a ↦ by
    rw [hFw]; exact hf a l
  have hd' (l : Fin n) (hl : l = i ∨ l = j) : d l ≤ 2*b^2 := by
    apply D.topTwo_leading_score_sum_le dim k (score l)
    intro a
    rw [hDw, hs]
    rcases hl with hi | hj
    · subst l
      exact hd a (i,j)
    · subst l
      have h := hd a (j,i)
      change ‖omittedScore n (selectedRidgeDirection x y _ (leaveTwoOutGram Z j i)) (r j)‖ ≤ b at h
      rw [leaveTwoOutGram_comm Z j i] at h
      exact h
  have hδ : f i + f j ≤ 4*b^2 := by linarith only [hf' i, hf' j]
  have hη : d i + d j ≤ 4*b^2 := by linarith only [hd' i (Or.inl rfl), hd' j (Or.inr rfl)]
  have hnon : 0 ≤ f i + f j := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhalf := hδ.trans hb
  have hlt : f i + f j < 1 := by linarith only [hhalf]
  obtain ⟨hlo, hup⟩ := leaveTwoOut_ordered_root_comparison Z hij hx hy idx F D hlt
  change F.root idx - 2*(f i+f j)/(1-(f i+f j)) ≤ D.root idx at hlo
  change D.root idx ≤ F.root idx + 2*(d i+d j) at hup
  have hdiv : 2*(f i+f j)/(1-(f i+f j)) ≤ 4*(f i+f j) := by
    apply (div_le_iff₀ (sub_pos.mpr hlt)).2
    nlinarith only [mul_nonneg hnon (sub_nonneg.mpr hhalf)]
  change 16*b^2 < |selectedRidgeRoot x y idx T - selectedRidgeRoot x y idx (empiricalGram Z)| at hbad
  rw [← hDr idx, ← hFr idx] at hbad
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith only [hlo, hdiv, hδ],
    by linarith only [hup, hη, sq_nonneg b]⟩)) hbad

/-- A full gap of size g and a common root error ε give a positive leading root and
a separated leading pair after each double deletion whenever ε is small enough. -/
theorem twoDeletedRidgeBounds_of_gap (dim : 2 ≤ N) {x y g ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (r : Fin n → E) (hg : g ≤ leadingRidgeGap dim x y (empiricalGram (design r)))
    (hroot : ¬ twoDeletionRootChangeExceeds dim x y ε r) {i j : Fin n} (hij : i ≠ j) :
    let T := leaveTwoOutGram (design r) i j
    g/2-ε ≤ selectedRidgeRoot x y ((0 : Fin 2).castLE dim) T ∧
      g-2*ε ≤ leadingRidgeGap dim x y T := by
  let S := empiricalGram (design r)
  let T := leaveTwoOutGram (design r) i j
  have hb (k : Fin 2) : |selectedRidgeRoot x y (k.castLE dim) T -
      selectedRidgeRoot x y (k.castLE dim) S| ≤ ε :=
    le_of_not_gt fun e ↦ hroot ⟨i, j, hij, k, e⟩
  have h₁ := (abs_le.mp (hb 0)).1
  have h₂ := (abs_le.mp (hb 1)).2
  have hp := half_leadingRidgeGap_le_root S (empiricalGram_posSemidef _) dim hx hy
  change g ≤ leadingRidgeGap dim x y S at hg
  change g/2-ε ≤ selectedRidgeRoot x y _ T ∧ g-2*ε ≤ leadingRidgeGap dim x y T
  constructor
  · linarith only [hp, hg, h₁]
  · unfold leadingRidgeGap at hg ⊢
    linarith only [hg, h₁, h₂]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-sample comparison of the first two roots with every distinct double deletion.
The full scores and the two omitted scores each enter through a simultaneous tail bound. -/
theorem gaussian_twoDeletion_topTwoRoots_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (dim : 2 ≤ N) {x y σ ℓ : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hn : 0 < n) :
    let c := max 4 (√6*σ/√ℓ)
    let b := c*√(log n / n)
    4*b^2 ≤ 1/2 →
    P.real {ω | twoDeletionRootChangeExceeds dim x y (16*b^2) (fun i ↦ R i ω)} ≤ 16/n := by
  intro c b hb
  let F (j : Fin 2) := selectedRidgeDirection x y (j.castLE dim)
  let D (j : Fin 2) (ij : Fin n × Fin n) :=
    retainedRidgeDirection ((Finset.univ.erase ij.1).erase ij.2) x y (j.castLE dim)
  let A (j : Fin 2) := {ω | ∃ i, 4*√(log n/n) <
    ‖fittedRowScore (F j) (observationColumns (fun a ↦ R a ω)) i‖}
  let B (j : Fin 2) := {ω | ∃ ij : Fin n × Fin n, (√6*σ/√ℓ)*√(log n/n) <
    ‖omittedScore n (D j ij (retainedRows R ((Finset.univ.erase ij.1).erase ij.2) ω))
      (R ij.1 ω)‖}
  have hmA (j : Fin 2) : P.real (A j) ≤ 4/n := gaussian_fittedRowScore_log_bound P R S hi hlaw
    (F j) (measurable_selectedRidgeDirection _ _ _) (hℓ.le.trans hx) (hℓ.le.trans hy)
    (.of_forall fun _ ↦ fullRidgeDirection_normalized _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) _ _) hn
  have hmB (j : Fin 2) : P.real (B j) ≤ 4/n := gaussian_leaveTwoOutScore_log_bound P R S hS hi hlaw
    (D j) (fun _ ↦ measurable_retainedRidgeDirection _ _ _ _) hx hy hσ hM hℓ
    (fun _ ↦ .of_forall fun _ ↦
      retainedRidgeDirection_normalized _ _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) _ _) hn
  have hsub : {ω | twoDeletionRootChangeExceeds dim x y (16*b^2) (fun i ↦ R i ω)} ⊆
      ⋃ j, A j ∪ B j := by
    intro ω hω
    by_contra h
    have hab (j : Fin 2) := fun (hs : ω ∈ A j ∪ B j) ↦ h (mem_iUnion.mpr ⟨j, hs⟩)
    apply twoDeletion_root_change_of_scores dim (hℓ.trans_le hx) (hℓ.trans_le hy) _ hb _ _ hω
    · intro j i
      exact (le_of_not_gt fun e ↦ hab j (Or.inl ⟨i, e⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
    · intro j i
      exact (le_of_not_gt fun e ↦ hab j (Or.inr ⟨i, e⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin 2, (4/(n:ℝ) + 4/n) := Finset.sum_le_sum fun j _ ↦
      (measureReal_union_le _ _).trans (add_le_add (hmA j) (hmB j))
    _ = _ := by rw [Fin.sum_univ_two]; ring

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- For a triangular Gaussian array the probability of exceeding a fixed multiple of
log(n)/n tends to zero, simultaneously for every distinct pair of omissions and both leading roots. -/
theorem gaussian_twoDeletion_topTwoRoots_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n))
    (x y : ℕ → ℝ) {σ ℓ : ℝ} (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) :
    let c := max 4 (√6*σ/√ℓ)
    Tendsto (fun n ↦ (P n).real {ω | twoDeletionRootChangeExceeds (dim n) (x n) (y n)
      (16*c^2*(log n / n)) (fun i ↦ R n i ω)}) atTop (𝓝 0) := by
  intro c
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, 4*c^2*(log n/n) < 1/2 := by
    have h := hlog.const_mul (4*c^2)
    rw [mul_zero] at h
    exact h.eventually_lt_const (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (16 : ℝ))
  · exact .of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with n hn hs
    have hz : 0 ≤ log n / n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
    have he : (c*√(log n/n))^2 = c^2*(log n/n) := by rw [mul_pow, Real.sq_sqrt hz]
    have h := gaussian_twoDeletion_topTwoRoots_bound (P n) (R n) (S n) (hS n) (hi n) (hlaw n)
      (dim n) (hx n) (hy n) hℓ hσ (hM n) hn
    change 4*(c*√(log n/n))^2 ≤ 1/2 →
      (P n).real {ω | twoDeletionRootChangeExceeds (dim n) (x n) (y n)
      (16*(c*√(log n/n))^2) (fun i ↦ R n i ω)} ≤ 16/n at h
    simpa only [he, ← mul_assoc] using h (by rw [he, ← mul_assoc]; exact hs.le)

end Limit
end Papers.arxiv_2612_50207
