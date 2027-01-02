/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TwoDeletedDirection
public import Papers.arxiv_2612_50207.GaussianTwoDeletedRoots
public import Papers.arxiv_2612_50207.GaussianNormalizedBlocks
import Mathlib.Tactic

/-! # Uniform Gaussian direction bound after two deletions

The original divisor n is used throughout. The good event compares the full
leading direction with every doubly deleted leading direction. For each pair
one sign works in both views and also after normalizing the two blocks.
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

/-- Every pair of distinct deletions satisfies the two direction bounds with a common sign. -/
def allTwoDeletedDirectionsWithin (dim : 2 ≤ N) (x y t : ℝ) (r : Fin n → E) : Prop :=
  let Z := design r
  let k := (0 : Fin 2).castLE dim
  ∀ i j : Fin n, i ≠ j → commonSignDirectionsWithin
    (selectedRidgeDirection x y k (leaveTwoOutGram Z i j))
    (selectedRidgeDirection x y k (empiricalGram Z)) t t

theorem measurableSet_allTwoDeletedDirectionsWithin (dim : 2 ≤ N) (x y t : ℝ) :
    MeasurableSet {r : Fin n → E | allTwoDeletedDirectionsWithin dim x y t r} := by
  have hG : Measurable (fun r : Fin n → E ↦ empiricalGram (design r)) := by
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  let f := measurable_selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
  simp only [allTwoDeletedDirectionsWithin, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_commonSignDirectionsWithin (f.comp (measurable_leaveTwoOutGram_rows i j))
      (f.comp hG) t t

/-- Raw direction bound from two omitted scores of size at most a*u. -/
noncomputable def twoDeletedDirectionConstant (A a ℓ g : ℝ) : ℝ :=
  1 + √(2*(4*A*a)^2/(ℓ^2*(g/2)^2) + (a^2)^2/ℓ)

private theorem bound_of_two_scores (r : Fin n → E) {i j : Fin n} (hij : i ≠ j) (dim : 2 ≤ N)
    {x y ℓ g A a u : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hZ : ‖design r‖/√n ≤ A) :
    let Z := design r
    let k := (0 : Fin 2).castLE dim
    let v := selectedRidgeDirection x y k (leaveTwoOutGram Z i j)
    let w := selectedRidgeDirection x y k (empiricalGram Z)
    g ≤ leadingRidgeGap dim x y (empiricalGram Z) →
    ¬ twoDeletionRootChangeExceeds dim x y (g/2) r →
    ‖omittedScore n v (r i)‖ ≤ a*u → ‖omittedScore n v (r j)‖ ≤ a*u →
    min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤ twoDeletedDirectionConstant A a ℓ g * u := by
  intro Z k v w hgap hroot hi hj
  let X := Z.submatrix id Sum.inl
  let Y := Z.submatrix id Sum.inr
  let U := rowDeletionMatrix X Y
  let h := rowScore X Y v
  have hU (l : Fin n) : ‖U l‖ ≤ A := (rowDeletionMatrix_opNorm_le_design Z l).trans hZ
  have he (l : Fin n) : h l = omittedScore n v (r l) := by
    have eqr : toLp 2 (Sum.elim (X l) (Y l)) = r l := by ext (c|c) <;> rfl
    exact eqr ▸ (omittedScore_eq_rowScore X Y v l).symm
  rw [← he i] at hi
  rw [← he j] at hj
  have hr := leaveTwoOut_selectedResidual_norm_le Z hij k (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hr' := hr.trans (show 2*‖U i‖*‖h i‖ + 2*‖U j‖*‖h j‖ ≤ (4*A*a)*u by
    calc
      _ ≤ (2*A)*(a*u) + (2*A)*(a*u) := by gcongr <;> apply hU
      _ = _ := by ring)
  have hh : (‖h i‖^2 + ‖h j‖^2)/2 ≤ a^2*u := by
    calc
      _ ≤ ((a*u)^2 + (a*u)^2)/2 := by gcongr
      _ = a^2*u^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu1)])
        (sq_nonneg _)
  have hm := leaveTwoOut_direction_distance_le Z hij dim hℓ hx hy (show g/2 < g by linarith)
    hgap (le_of_not_gt fun e ↦ hroot ⟨i, j, hij, 0, e⟩)
  rw [show g-g/2 = g/2 by ring] at hm
  apply hm.trans
  calc
    _ ≤ √(2*((4*A*a)*u)^2/(ℓ^2*(g/2)^2) + (a^2*u)^2/ℓ) := by gcongr
    _ = √(2*(4*A*a)^2/(ℓ^2*(g/2)^2) + (a^2)^2/ℓ)*u := by
      rw [show 2*((4*A*a)*u)^2/(ℓ^2*(g/2)^2) + (a^2*u)^2/ℓ =
        (2*(4*A*a)^2/(ℓ^2*(g/2)^2) + (a^2)^2/ℓ)*u^2 by ring,
        sqrt_mul (by positivity), sqrt_sq hu]
    _ ≤ _ := by unfold twoDeletedDirectionConstant; nlinarith only [hu]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-sample bound. The three tails control the design, both leading roots,
and the two omitted scores of each fit. The latter two bounds already cover all pairs. -/
theorem gaussian_twoDeletedDirections_prob_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (dim : 2 ≤ N) {x y σ ℓ g D : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hg : 0 < g)
    (hD : 0 ≤ D) (hd : (N : ℝ) ≤ D*n) (hn : 0 < n) :
    let A := gaussianDesignBound D (σ^2)
    let a := √6*σ/√ℓ
    let u := √(log n/n)
    let b := max 4 a * u
    let m := g/(4*(1+A^2)*√(1/ℓ))
    let K := twoDeletedDirectionConstant A a ℓ g
    u ≤ 1 → 4*b^2 ≤ 1/2 → 16*b^2 ≤ g/2 → K*u < m →
    P.real {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))} -
      exp (-(n:ℝ)) - 20/n ≤ P.real {ω | allTwoDeletedDirectionsWithin dim x y
      ((max K ((2/m)*K))*u) (fun i ↦ R i ω)} := by
  intro A a u b m K hu hsmall hmove hclose
  let r (ω : Ω) (i : Fin n) := R i ω
  let G := {ω | g ≤ leadingRidgeGap dim x y (empiricalGram (rowData R ω))}
  let Large := {ω | A*√n < ‖rowData R ω‖}
  let B := {ω | twoDeletionRootChangeExceeds dim x y (16*b^2) (r ω)}
  let k := (0 : Fin 2).castLE dim
  let keep (ij : Fin n × Fin n) := (Finset.univ.erase ij.1).erase ij.2
  let V (ij : Fin n × Fin n) := retainedRidgeDirection (keep ij) x y k
  let H := {ω | ∃ ij : Fin n × Fin n, a*u <
    ‖omittedScore n (V ij (retainedRows R (keep ij) ω)) (R ij.1 ω)‖}
  let Good := {ω | allTwoDeletedDirectionsWithin dim x y ((max K ((2/m)*K))*u) (r ω)}
  have hZ : P.real Large ≤ exp (-(n:ℝ)) := gaussian_design_opNorm_tail hS R hi hlaw hD hd hM
  have hB : P.real B ≤ 16/n :=
    gaussian_twoDeletion_topTwoRoots_bound P R S hS hi hlaw dim hx hy hℓ hσ hM hn hsmall
  have hH : P.real H ≤ 4/n := gaussian_leaveTwoOutScore_log_bound P R S hS hi hlaw V
    (fun _ ↦ measurable_retainedRidgeDirection _ _ _ _) hx hy hσ hM hℓ
    (fun _ ↦ .of_forall fun _ ↦
      retainedRidgeDirection_normalized _ _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) _ _) hn
  have hsub : G ⊆ ((Good ∪ Large) ∪ B) ∪ H := by
    intro ω hgap
    by_cases hz : ω ∈ Large
    · exact Or.inl (Or.inl (Or.inr hz))
    by_cases hb : ω ∈ B
    · exact Or.inl (Or.inr hb)
    by_cases hs : ω ∈ H
    · exact Or.inr hs
    apply Or.inl ∘ Or.inl ∘ Or.inl
    intro i j hij
    let Z := rowData R ω
    let gram := empiricalGram Z
    let v := selectedRidgeDirection x y k (leaveTwoOutGram Z i j)
    let w := selectedRidgeDirection x y k gram
    have hnorm : ‖Z‖ ≤ A*√n := le_of_not_gt hz
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hgram : ‖gram‖ ≤ 1+A^2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [mul_pow, sq_sqrt hn'.le] at hp
      rw [show ‖gram‖ = (n:ℝ)⁻¹ * ‖Z‖^2 from empiricalGram_opNorm Z, ← div_eq_inv_mul]
      exact ((div_le_iff₀ hn').2 hp).trans (by linarith)
    have hm : 0 < m := by dsimp [m]; positivity
    obtain ⟨hL, hR⟩ := leadingDirection_block_norm_floor gram (empiricalGram_posSemidef Z)
      dim hx hy hℓ (by positivity : 0 < 1+A^2) hgram hgap
    have hscore (l t : Fin n) :
        ‖omittedScore n (selectedRidgeDirection x y k (leaveTwoOutGram Z l t)) (r ω l)‖ ≤ a*u :=
      le_of_not_gt fun e ↦ hs ⟨(l,t), e⟩
    have hj := hscore j i
    rw [leaveTwoOutGram_comm Z j i] at hj
    have hdist : min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤ K*u :=
      bound_of_two_scores (r ω) hij dim hx hy hℓ hg
        (by dsimp [A, gaussianDesignBound]; positivity) (sqrt_nonneg _) hu
        ((div_le_iff₀ (sqrt_pos.2 hn')).2 hnorm) hgap
        (fun ⟨l,t,hlt,k',e⟩ ↦ hb ⟨l,t,hlt,k',hmove.trans_lt e⟩) (hscore i j) hj
    obtain ⟨hv, hw, hsign⟩ := commonSignDirectionsWithin_of_distance v w hm hclose hL hR hdist
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left K ((2/m)*K)) (sqrt_nonneg (log n/n))
    have h₂ : (2/m)*(K*u) ≤ (max K ((2/m)*K))*u := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)
    exact ⟨hv, hw, hsign.imp (fun h ↦ ⟨h.1.trans h₁, h.2.trans h₂⟩)
      (fun h ↦ ⟨h.1.trans h₁, h.2.trans h₂⟩)⟩
  have h := (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl hZ)) hB)) hH))
  change P.real G - exp (-(n:ℝ)) - 20/n ≤ P.real Good
  rw [show 20/(n:ℝ) = 16/n + 4/n by ring]
  linarith only [h]

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- For known means and divisor n, all doubly deleted leading vectors are within
K√(log n/n) of the full vector with probability tending to one. For each omitted
pair the same sign also works after both coefficient blocks are normalized. -/
theorem gaussian_twoDeletedDirections_tendsto_one
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun n ↦ (P n).real {ω |
      allTwoDeletedDirectionsWithin (dim n) (x n) (y n) (K*√(log n/n)) (fun i ↦ R n i ω)})
      atTop (𝓝 1) := by
  let a := √6*σ/√ℓ
  let c := max 4 a
  let A := gaussianDesignBound D (σ^2)
  let m := g/(4*(1+A^2)*√(1/ℓ))
  let K := twoDeletedDirectionConstant A a ℓ g
  have hm : 0 < m := by dsimp [m]; positivity
  have hK : 0 < K := by dsimp [K, twoDeletedDirectionConstant]; positivity
  refine ⟨max K ((2/m)*K), hK.trans_le (le_max_left _ _), ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ log n / n) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ log t / t) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ ↦ √(log n/n)) atTop (𝓝 0) := by
    simpa only [sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlog
  have hb : Tendsto (fun n : ℕ ↦ (c*√(log n/n))^2) atTop (𝓝 0) := by
    simpa using (hu.const_mul c).pow 2
  have hKu : Tendsto (fun n : ℕ ↦ K*√(log n/n)) atTop (𝓝 0) := by simpa using hu.const_mul K
  have hlow := (hgap.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (20:ℝ))
  simp only [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ), hd, hu.eventually_lt_const zero_lt_one,
      hb.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num),
      hb.eventually_lt_const (show 0 < g/32 by positivity), hKu.eventually_lt_const hm]
      with n hn hdim hu' hs hr hc
    exact gaussian_twoDeletedDirections_prob_ge (P n) (R n) (S n) (hS n) (hi n) (hlaw n)
      (dim n) (hx n) (hy n) hℓ hσ (hM n) hg hD hdim hn hu'.le
      (by change 4*(c*√(log n/n))^2 ≤ 1/2; linarith only [hs])
      (by change 16*(c*√(log n/n))^2 ≤ g/2; linarith only [hr]) hc
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit
end Papers.arxiv_2612_50207
