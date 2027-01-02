/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreScaleTransfer
public import Papers.arxiv_2612_50207.GaussianNormalizedBlocks
import Mathlib.Tactic

/-! # Uniform block lengths after rescaling the deleted directions (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory Real Filter Set
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "J" => Fin (Fintype.card I)
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "design" r => viewData (observationColumns r) id
local notation "scale" => blockScale (p := p) (q := q)

private theorem scale_le_norm (v : I → ℝ) (l : Fin 2) : scale v l ≤ ‖toLp 2 v‖ := by
  have hs : ‖toLp 2 v‖^2 = ‖toLp 2 (v ∘ Sum.inl)‖^2 + ‖toLp 2 (v ∘ Sum.inr)‖^2 := by
    simp only [← dot_self_eq_normSq]
    exact dotProduct_block _ _
  fin_cases l
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [hs, sq_nonneg ‖toLp 2 (v ∘ Sum.inr)‖])
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [hs, sq_nonneg ‖toLp 2 (v ∘ Sum.inl)‖])

private theorem scale_lipschitz (v w : I → ℝ) (l : Fin 2) :
    |scale v l-scale w l| ≤ ‖toLp 2 (v-w)‖ := by
  have h := scale_le_norm (v-w) l
  fin_cases l
  · exact (abs_norm_sub_norm_le (toLp 2 (v ∘ Sum.inl)) (toLp 2 (w ∘ Sum.inl))).trans h
  · exact (abs_norm_sub_norm_le (toLp 2 (v ∘ Sum.inr)) (toLp 2 (w ∘ Sum.inr))).trans h

private theorem coordinate_abs_le {C B : Matrix I I ℝ} (F : OrderedPencilBasis C B)
    (j : J) {H : ℝ} (hH : 0 ≤ H) (hB : B ≤ H • 1) (u : I → ℝ) :
    |F.basis.repr u j| ≤ √H * ‖toLp 2 u‖ := by
  have energy (a : J → ℝ) : let z := ∑ k, a k • F.basis k
      z ⬝ᵥ (B *ᵥ z) = ∑ k, (a k)^2 := by
    simp [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, F.orth, mul_ite, sq]
  have hE : u ⬝ᵥ (B *ᵥ u) = ∑ k, (F.basis.repr u k)^2 := by
    simpa only [F.basis.sum_repr] using energy (F.basis.repr u)
  have hs := Finset.single_le_sum (f := fun k ↦ (F.basis.repr u k)^2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hb := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg u
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dot_self_eq_normSq, sub_nonneg] at hb
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow, sq_sqrt hH]
  rw [← hE] at hs
  exact hs.trans hb

private theorem rescaled_near_of_distance {C B : Matrix I I ℝ} (F : OrderedPencilBasis C B)
    (j : J) (v : I → ℝ) {H W t : ℝ} (hH : 0 ≤ H) (hB : B ≤ H • 1)
    (hw : ‖toLp 2 (F.basis j)‖ ≤ W) (hsmall : √H*t ≤ 1/2)
    (hd : min ‖toLp 2 (v-F.basis j)‖ ‖toLp 2 (v+F.basis j)‖ ≤ t) :
    let c := (F.basis j) ⬝ᵥ (B *ᵥ v)
    c ≠ 0 ∧ ‖toLp 2 (c⁻¹ • v - F.basis j)‖ ≤ (2*(1+√H*W))*t := by
  let w := F.basis j
  have near (z : I → ℝ) (hz : ‖toLp 2 (z-w)‖ ≤ t) :
      let c := w ⬝ᵥ (B *ᵥ z)
      c ≠ 0 ∧ ‖toLp 2 (c⁻¹ • z - w)‖ ≤ (2*(1+√H*W))*t := by
    intro c
    have hc : |c-1| ≤ √H*t := by
      have e := coordinate_abs_le F j hH hB (z-w)
      rw [← F.metric_coordinate, mulVec_sub, dotProduct_sub] at e
      have hn : w ⬝ᵥ (B *ᵥ w) = 1 := by simpa [w] using F.orth j j
      change |c - w ⬝ᵥ (B *ᵥ w)| ≤ _ at e
      rw [hn] at e
      exact e.trans (mul_le_mul_of_nonneg_left hz (sqrt_nonneg _))
    have hc' := (abs_le.mp (hc.trans hsmall)).1
    have hpos : 0 < c := by linarith
    let K := toLp 2 (c⁻¹ • z - w)
    have hvec : c • K = toLp 2 (z-w) + (1-c) • toLp 2 w := by
      change c • (c⁻¹ • toLp 2 z - toLp 2 w) = (toLp 2 z - toLp 2 w) + (1-c) • toLp 2 w
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, sub_smul, one_smul]
      abel
    have hlen : c*‖K‖ ≤ t+(√H*t)*W := calc
      _ = ‖c • K‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      _ ≤ ‖toLp 2 (z-w)‖ + ‖(1-c) • toLp 2 w‖ := hvec ▸ norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm 1 c]
        exact add_le_add hz (mul_le_mul hc hw (norm_nonneg _) ((abs_nonneg _).trans hc))
    exact ⟨hpos.ne', by
      change ‖K‖ ≤ _
      nlinarith only [hlen, mul_nonneg (show 0 ≤ c-1/2 by linarith) (norm_nonneg K)]⟩
  rcases min_le_iff.mp hd with h|h
  · exact near v h
  · have hh : ‖toLp 2 (-v-w)‖ ≤ t := by
      rw [show -v-w = -(v+w) by abel]
      change ‖-toLp 2 (v+w)‖ ≤ t
      simpa only [norm_neg] using h
    simpa only [mulVec_neg, dotProduct_neg, inv_neg, neg_smul, smul_neg, neg_neg, neg_ne_zero]
      using near (-v) hh

/-- Uniform control of the coefficient block lengths of the full fit and all
rescaled deleted fits, including existence of each rescaling. -/
def allDeletedBlockScalesWithin (dim : 2 ≤ Fintype.card I) (x y B t : ℝ) (r : Rows) : Prop :=
  let Z := design r
  let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (empiricalGram Z)
  (∀ k, scale w k ≤ B) ∧ ∀ i, deletedLeadingCoefficient dim x y Z i ≠ 0 ∧
    ∀ k, scale (rescaledDeletedDirection dim x y Z i) k ≤ B ∧
      |scale (rescaledDeletedDirection dim x y Z i) k - scale w k| ≤ t

/-- The coordinate bound is also the operator-norm bound on the difference Dᵢ−D. -/
theorem allDeletedBlockScalesWithin_diag_norm_le (dim : 2 ≤ Fintype.card I) {x y B t : ℝ}
    (r : Rows) (h : allDeletedBlockScalesWithin dim x y B t r) (i : Fin n) :
    let Z := design r
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (empiricalGram Z)
    ‖diagonal (scale (rescaledDeletedDirection dim x y Z i)) - diagonal (scale w)‖ ≤ t := by
  intro Z w
  rw [diagonal_sub, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (((h.2 i).2 0).2))).2
  exact fun k ↦ ((h.2 i).2 k).2

theorem measurableSet_allDeletedBlockScalesWithin (dim : 2 ≤ Fintype.card I) (x y B t : ℝ) :
    MeasurableSet {r : Rows | allDeletedBlockScalesWithin dim x y B t r} := by
  let j := (0 : Fin 2).castLE dim
  let G := fun r : Rows ↦ empiricalGram (design r)
  let w (r : Rows) := selectedRidgeDirection x y j (G r)
  let v (i : Fin n) (r : Rows) := selectedRidgeDirection x y j (leaveOneOutGram (design r) i)
  have hG : Measurable G := by
    apply measurable_jointGram.comp
    unfold observationColumns; fun_prop
  have hw : Measurable w := (measurable_selectedRidgeDirection _ _ _).comp hG
  have hv (i : Fin n) : Measurable (v i) :=
    (measurable_selectedRidgeDirection _ _ _).comp (measurable_leaveOneOutGram_rows i)
  have hB : Measurable (fun s : Matrix I I ℝ ↦ ridgeMatrix s.toBlocks₁₁ s.toBlocks₂₂ x y) := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    cases a <;> cases b <;> simp [ridgeMatrix,toBlocks₁₁,toBlocks₂₂] <;> fun_prop
  have hc (i : Fin n) : Measurable (fun r : Rows ↦ deletedLeadingCoefficient dim x y (design r) i) := by
    change Measurable (fun r ↦ (w r) ⬝ᵥ (ridgeMatrix (G r).toBlocks₁₁ (G r).toBlocks₂₂ x y *ᵥ v i r))
    simp only [dotProduct,mulVec]
    refine Finset.measurable_fun_sum _ fun a _ ↦ ((measurable_pi_apply a).comp hw).mul ?_
    refine Finset.measurable_fun_sum _ fun b _ ↦ Measurable.mul ?_ ((measurable_pi_apply b).comp (hv i))
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hB.comp hG))
  have hk (i : Fin n) : Measurable (fun r : Rows ↦ rescaledDeletedDirection dim x y (design r) i) :=
    (hc i).inv.smul (hv i)
  have hb {u : Rows → I → ℝ} (hu : Measurable u) (k : Fin 2) :
      Measurable (fun r ↦ scale (u r) k) := by
    have h {d : ℕ} (f : Fin d → I) : Measurable (fun r ↦ ‖toLp 2 (u r ∘ f)‖) := by
      apply Measurable.norm
      apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      exact .of_eval fun a ↦ (measurable_pi_apply (f a)).comp hu
    fin_cases k
    · exact h Sum.inl
    · exact h Sum.inr
  simp only [allDeletedBlockScalesWithin,ofPred_and,ofPred_forall]
  refine (MeasurableSet.iInter fun k ↦ measurableSet_le (hb hw k) measurable_const).inter ?_
  refine MeasurableSet.iInter fun i ↦ ((measurableSet_eq_fun (hc i) measurable_const).compl.inter ?_)
  exact MeasurableSet.iInter fun k ↦ (measurableSet_le (hb (hk i) k) measurable_const).inter
    (measurableSet_le (((hb (hk i) k).sub (hb hw k)).norm) measurable_const)

private theorem scales_of_close (dim : 2 ≤ Fintype.card I) {x y ℓ L C t : ℝ}
    (hx : x ∈ Icc ℓ L) (hy : y ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (r : Rows) (hgram : ‖empiricalGram (design r)‖ ≤ C)
    (hd : ∀ i, leaveOneOutDirectionDistance dim x y r i ≤ t)
    (hsmall : √(C+L)*t ≤ 1/2) (hsmall' : (2*(1+√(C+L)*√(1/ℓ)))*t ≤ 1) :
    allDeletedBlockScalesWithin dim x y (√(1/ℓ)+1) ((2*(1+√(C+L)*√(1/ℓ)))*t) r := by
  let G := empiricalGram (design r)
  let j := (0 : Fin 2).castLE dim
  let w := selectedRidgeDirection x y j G
  let B := ridgeMatrix G.toBlocks₁₁ G.toBlocks₂₂ x y
  let f : Fin p ↪ I := ⟨Sum.inl, Sum.inl_injective⟩
  let g : Fin q ↪ I := ⟨Sum.inr, Sum.inr_injective⟩
  have hg : maxMarginalNorm f g G ≤ C :=
    (max_le (marginal_opNorm_le _ f) (marginal_opNorm_le _ g)).trans hgram
  have hB := empirical_ridgeMatrix_uniform_bounds (design r) f g hℓ hg x hx y hy
  obtain ⟨F,_,hF⟩ := selectedRidgeBasis_spec G (empiricalGram_posSemidef _) (hℓ.trans_le hx.1) (hℓ.trans_le hy.1)
  have he : F.basis j = w := hF j
  have hnorm : w ⬝ᵥ (B *ᵥ w) = 1 := by simpa only [he,eq_self,ite_true] using F.orth j j
  have hlo : ℓ • 1 ≤ B := hB.1
  have hlen := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dot_self_eq_normSq, hnorm, sub_nonneg] at hlen
  have hw : ‖toLp 2 w‖ ≤ √(1/ℓ) := Real.le_sqrt_of_sq_le ((le_div_iff₀ hℓ).2 (by linarith only [hlen]))
  have hf (k : Fin 2) := (scale_le_norm w k).trans hw
  refine ⟨fun k ↦ (hf k).trans (by linarith),?_⟩
  intro i
  let v := selectedRidgeDirection x y j (leaveOneOutGram (design r) i)
  have h := rescaled_near_of_distance F j v (H := C+L) (W := √(1/ℓ)) (t := t)
    (add_nonneg hC ((hℓ.le.trans hx.1).trans hx.2)) hB.2.1 (he ▸ hw) hsmall (he ▸ hd i)
  dsimp only at h
  rw [he] at h
  change deletedLeadingCoefficient dim x y (design r) i ≠ 0 ∧
    ‖toLp 2 (rescaledDeletedDirection dim x y (design r) i-w)‖ ≤ _ at h
  refine ⟨h.1, fun k ↦ ?_⟩
  have hdiff := (scale_lipschitz (rescaledDeletedDirection dim x y (design r) i) w k).trans h.2
  exact ⟨by linarith only [(abs_le.mp hdiff).2,hf k,hsmall'],hdiff⟩

section Limit

variable {pDim qDim : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- With probability tending to one all block lengths are bounded and every Dᵢ
is within a fixed multiple of √(log n/n) of D, for one deterministic penalty pair. -/
theorem gaussian_deletedBlockScales_tendsto_one
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) (x n) (y n)
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ Tendsto (fun n ↦ (P n).real {ω |
      allDeletedBlockScalesWithin (dim n) (x n) (y n) B (K*√(log n/n)) (fun i ↦ R n i ω)})
      atTop (𝓝 1) := by
  obtain ⟨K,hK,hraw⟩ := gaussian_leaveOneOutDirectionDistance_tendsto_zero P R S hS hi hlaw
    dim x y (fun n ↦ (hx n).1) (fun n ↦ (hy n).1) hℓ hσ hM hg hD hd hgap
  let C := (gaussianDesignBound D (σ^2))^2
  let W := √(1/ℓ)
  let V := 2*(1+√(C+L)*W)
  let u (n : ℕ) := √(log n/n)
  have hW : 0 ≤ W := sqrt_nonneg _
  have hV : 0 < V := by dsimp only [V]; positivity
  have hu : Tendsto u atTop (𝓝 0) := by
    have hl : Tendsto (fun z : ℝ ↦ log z/z) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [u,Function.comp_def,sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (hl.comp tendsto_natCast_atTop_atTop)
  have hn₁ : Tendsto (fun n ↦ √(C+L)*(K*u n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hu.const_mul K).const_mul (√(C+L))
  have hn₂ : Tendsto (fun n ↦ V*(K*u n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hu.const_mul K).const_mul V
  refine ⟨W+1,V*K,by positivity,mul_pos hV hK,?_⟩
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).sub hraw).sub
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [hd,eventually_gt_atTop (0:ℕ),
      hn₁.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num), hn₂.eventually_lt_const zero_lt_one]
      with n hdim hn hs ht
    let r (ω : Ω n) (i : Fin n) := R n i ω
    let Bad := {ω | ∃ i, K*u n < leaveOneOutDirectionDistance (dim n) (x n) (y n) (r ω) i}
    let Large := {ω | C < ‖empiricalGram (rowData (R n) ω)‖}
    let Good := {ω | allDeletedBlockScalesWithin (dim n) (x n) (y n) (W+1) (V*K*u n) (r ω)}
    have hlarge : (P n).real Large ≤ exp (-(n:ℝ)) :=
      (measureReal_mono (fun _ h ↦ Or.inl h)).trans
        (gaussian_sampleCovariance_tail (hS n) hn (R n) (hi n) (hlaw n) hD hdim (hM n))
    have hsub : (Set.univ : Set (Ω n)) ⊆ (Good ∪ Bad) ∪ Large := by
      intro ω _
      by_cases hz : ω ∈ Large
      · exact Or.inr hz
      by_cases hb : ω ∈ Bad
      · exact Or.inl (Or.inr hb)
      apply Or.inl ∘ Or.inl
      change allDeletedBlockScalesWithin _ _ _ _ (V*K*u n) _
      rw [mul_assoc]
      exact scales_of_close (dim n) (hx n) (hy n) hℓ (sq_nonneg _) (r ω) (le_of_not_gt hz)
        (fun i ↦ le_of_not_gt fun h ↦ hb ⟨i,h⟩) hs.le ht.le
    have hh := (measureReal_mono (μ := P n) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _)) hlarge))
    rw [probReal_univ] at hh
    change 1-(P n).real Bad-exp (-(n:ℝ)) ≤ (P n).real Good
    linarith only [hh]
  · exact .of_forall fun _ ↦ measureReal_le_one

end Limit
end Papers.arxiv_2612_50207
