/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLeadingRootLowerBound
public import Papers.arxiv_2612_50207.TransformedColumnDeletion
public import Papers.arxiv_2612_50207.GaussianTransformedDeletion
public import Papers.arxiv_2612_50207.GaussianGramPosDef
public import Papers.arxiv_2612_50207.DeletedGap
import Mathlib.Tactic

/-! # The strong-signal gap conditional on the ordinary CCA null edge (Appendix B) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology ENNReal

/-- The two centering conventions, both with covariance divisor n. -/
noncomputable def ccaAnalysisRows {ι Ω : Type*} {n : ℕ}
    (R : Fin n → Ω → EuclideanSpace ℝ ι) (m : EuclideanSpace ℝ ι) (center : Bool) (ω : Ω) :
    Matrix (Fin n) ι ℝ :=
  if center then sampleCenter n * rowData R ω else rowData (fun i η ↦ R i η - m) ω

section Data
variable {p q n : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "Pair" => Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin (q+1)) ℝ

/-- The largest ordinary root of a pair of data matrices. -/
noncomputable def ordinaryLeadingRootOfPair (V : Pair) : ℝ :=
  selectedRidgeRoot 0 0 ⟨0, by simp⟩ (empiricalGram (fromCols V.1 V.2))

theorem measurable_ordinaryLeadingRootOfPair :
    Measurable (ordinaryLeadingRootOfPair (p := p) (q := q) (n := n)) := by
  apply (measurable_selectedRidgeRoot 0 0 _).comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases i <;> cases j <;> simp [empiricalGram, Matrix.mul_apply] <;> fun_prop

/-- Change coordinates in X, discard its first column and retain all of Y. -/
abbrev reducedCCAViews (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (D : Matrix (Fin n) I ℝ) :
    Pair := ((D.toCols₁ * A).submatrix id Fin.succ, D.toCols₂)

/-- Null exceedance probability for independent draws from the two reduced marginal
data laws. The statistic uses zero penalties and has no search over tuning parameters. -/
noncomputable def ordinaryNullEdgeTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → Matrix (Fin n) I ℝ) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (t : ℝ) : ℝ≥0∞ :=
  ((P.map (fun ω ↦ (reducedCCAViews A (D ω)).1)).prod
    (P.map (fun ω ↦ (reducedCCAViews A (D ω)).2))) {v | t < ordinaryLeadingRootOfPair v}

theorem nullTail_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : Ω → Matrix (Fin n) I ℝ) (hD : AEMeasurable D P)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    (hi : IndepFun (fun ω ↦ (reducedCCAViews A (D ω)).1) (fun ω ↦ (reducedCCAViews A (D ω)).2) P)
    (t : ℝ) :
    ordinaryNullEdgeTail P D A t = P {ω | t < ordinaryLeadingRootOfPair (reducedCCAViews A (D ω))} := by
  have hm : Measurable (reducedCCAViews (n := n) (q := q) A) := by
    apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
      apply Measurable.of_eval <;> intro j <;> simp [submatrix, Matrix.mul_apply] <;> fun_prop
  have hv : AEMeasurable (fun ω ↦ reducedCCAViews A (D ω)) P := hm.comp_aemeasurable hD
  unfold ordinaryNullEdgeTail
  rw [← hi.map_prod_eq_prod_map_map hv.fst hv.snd]
  exact Measure.map_apply_of_aemeasurable hv
    (measurableSet_lt measurable_const measurable_ordinaryLeadingRootOfPair)

private theorem second_le_reduced (D : Matrix (Fin n) I ℝ)
    (hX : (empiricalGram D).toBlocks₁₁.PosDef) (hY : (empiricalGram D).toBlocks₂₂.PosDef)
    (hd : 2 ≤ max (p+1) (q+1)) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (hA : IsUnit A)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    selectedRidgeRoot x y ⟨1, by simp; omega⟩ (empiricalGram D) ≤
      ordinaryLeadingRootOfPair (reducedCCAViews A D) := by
  have h := secondRidgeRoot_le_ordinary_delete_first_transformed D.toCols₁ D.toCols₂
    hX hY hd A hA x y hx hy
  rw [fromCols_toCols] at h
  exact h

end Data

/-- The two infimum conditions in the manuscript's uniform separation assumption. -/
noncomputable def uniformRidgeSeparation {p q n : ℕ}
    (D : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q))
    (K : Set (ℝ × ℝ)) (g : ℝ) : Prop :=
  (0 < ⨅ k : K, selectedRidgeRoot k.val.1 k.val.2 ((0 : Fin 2).castLE dim) (empiricalGram D)) ∧
    g ≤ ⨅ k : K, leadingRidgeGap dim k.val.1 k.val.2 (empiricalGram D)

private theorem separation_of_bounds {p q n : ℕ} (D : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (K : Set (ℝ × ℝ)) (hK : K.Nonempty)
    (hp : ∀ k ∈ K, 0 < k.1 ∧ 0 < k.2) {l h g : ℝ} (hl : 0 < l) (hg : g ≤ l - h)
    (h₁ : l ≤ ⨅ k : K, selectedRidgeRoot k.val.1 k.val.2 ((0 : Fin 2).castLE dim) (empiricalGram D))
    (h₂ : ∀ k : K, selectedRidgeRoot k.val.1 k.val.2 ((1 : Fin 2).castLE dim) (empiricalGram D) ≤ h) :
    uniformRidgeSeparation D dim K g := by
  let _ : Nonempty K := hK.to_subtype
  let r := fun k : K ↦ selectedRidgeRoot k.val.1 k.val.2 ((0 : Fin 2).castLE dim) (empiricalGram D)
  have hb : BddBelow (range r) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨k,rfl⟩
    obtain ⟨hx,hy⟩ := hp _ k.property
    obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef D) hx hy
    exact (ridgeRoot_mem_Icc _ (empiricalGram_posSemidef D) hx hy
      ((isRidgeRoot_iff_exists_ordered_root _ F).2 ⟨_, hr ((0 : Fin 2).castLE dim)⟩)).1
  refine ⟨hl.trans_le h₁, le_ciInf fun k ↦ ?_⟩
  exact hg.trans (sub_le_sub (h₁.trans (ciInf_le hb k)) (h₂ k))

variable {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]

private theorem prob_one_of_bounds (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (good low high : ∀ n, Set (W n))
    (hl : Tendsto (fun n ↦ P n (low n)) atTop (𝓝 0))
    (hh : Tendsto (fun n ↦ P n (high n)) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, ω ∉ low n → ω ∉ high n → ω ∈ good n) :
    Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) := by
  have hbad : Tendsto (fun n ↦ P n (good n)ᶜ) atTop (𝓝 0) := by
    have hs := hl.add hh
    rw [zero_add] at hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ ↦ zero_le)
    filter_upwards [he] with n hn
    refine (measure_mono_ae ?_).trans (measure_union_le (low n) (high n))
    filter_upwards [hn] with ω hω
    exact fun h ↦ or_iff_not_imp_left.mpr fun hL ↦ not_not.mp (fun hH ↦ h (hω hL hH))
  have hb : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mpr hbad
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  rw [sub_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have h := measureReal_union_le (μ := P n) (good n) (good n)ᶜ
  rw [union_compl_self, probReal_univ] at h
  change 1 - _ ≤ _
  linarith

theorem eventual_sample_dimensions {p q : ℕ → ℕ} {γx γy : ℝ}
    (hx : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 γx))
    (hy : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 γy))
    (hx₀ : 0 < γx) (hy₀ : 0 < γy) (hs : γx + γy < 1) :
    ∀ᶠ n in atTop, 2 ≤ max (p n) (q n) ∧ max (p n) (q n) ≤ n - 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), hx.eventually_lt_const (show γx < 1 by linarith),
    hy.eventually_lt_const (show γy < 1 by linarith),
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const (half_pos hx₀),
    hx.eventually (lt_mem_nhds (show γx / 2 < γx by linarith))] with n hn hpx hpy h1 h2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpx' : p n < n := by exact_mod_cast (div_lt_one hn').mp hpx
  have hpy' : q n < n := by exact_mod_cast (div_lt_one hn').mp hpy
  have hfrac : (1 : ℝ)/n < (p n : ℝ)/n := h1.trans h2
  have hbig : 1 < p n := by exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp hfrac
  omega

variable {p q : ℕ → ℕ}
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)
local notation "D" n => Matrix (Fin n) (I n) ℝ

/-- Appendix B's strong-signal sufficient condition. The only null-edge input is a
one-sided tail estimate for the largest *ordinary* CCA root under the product of the
reduced marginal data laws. The two infimum conditions hold on the same event for known
means and for sample centering. The dimensions of the original views are p(n)+1 and q(n)+1. -/
theorem gaussian_uniform_separation_of_null_edge
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (I n))
    (m : ∀ n, EuclideanSpace ℝ (I n)) (S : ∀ n, Matrix (I n) (I n) ℝ)
    (hS : ∀ n, (S n).PosSemidef) (hX : ∀ n, (S n).toBlocks₁₁.PosDef)
    (hY : ∀ n, (S n).toBlocks₂₂.PosDef) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (S n)) (P n))
    (u a : ∀ n, Fin (p n + 1) → ℝ) (v b : ∀ n, Fin (q n + 1) → ℝ)
    (hxy : ∀ n, (S n).toBlocks₁₂ = vecMulVec (u n) (v n))
    (A : ∀ n, Matrix (Fin (p n + 1)) (Fin (p n + 1)) ℝ)
    (hA : ∀ n, IsUnit (A n)) (hAu : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1)
    {ρ hx hy cx cy γx γy : ℝ} (hρ : 0 < ρ)
    (hxx : ∀ n, a n ⬝ᵥ ((S n).toBlocks₁₁ *ᵥ a n) = 1)
    (hyy : ∀ n, b n ⬝ᵥ ((S n).toBlocks₂₂ *ᵥ b n) = 1)
    (hab : ∀ n, a n ⬝ᵥ ((S n).toBlocks₁₂ *ᵥ b n) = ρ)
    (ha : Tendsto (fun n ↦ ‖toLp 2 (a n)‖^2) atTop (𝓝 hx))
    (hb : Tendsto (fun n ↦ ‖toLp 2 (b n)‖^2) atTop (𝓝 hy))
    (hpx : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γx))
    (hpy : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γy))
    (hγx : 0 < γx) (hγy : 0 < γy) (hsum : γx + γy < 1)
    (K : Set (ℝ × ℝ)) (hK : K.Nonempty)
    (hc : ∀ k ∈ K, 0 < k.1 ∧ 0 < k.2 ∧ k.1 ≤ cx ∧ k.2 ≤ cy) :
    let b₀ := ρ / Real.sqrt ((1 + cx*hx)*(1 + cy*hy))
    let e₀ := Real.sqrt (γx*(1-γy)) + Real.sqrt (γy*(1-γx))
    (∀ c : Bool, ∀ t : ℝ, e₀ < t → Tendsto (fun n ↦
      ordinaryNullEdgeTail (P n) (ccaAnalysisRows (R n) (m n) c) (A n) t) atTop (𝓝 0)) →
    ∀ g : ℝ, 0 < g → g < b₀ - e₀ → Tendsto (fun n ↦ (P n).real {ω |
      ∀ c : Bool, uniformRidgeSeparation (ccaAnalysisRows (R n) (m n) c ω) (by simp; omega) K g})
      atTop (𝓝 1) := by
  classical
  intro b₀ e₀ hed g hg hmargin
  have dim (n : ℕ) : 2 ≤ Fintype.card (I n) := by simp; omega
  let δ := (b₀ - e₀ - g)/3
  let l := b₀ - δ
  let h := e₀ + δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlower : l < b₀ := by dsimp [l]; linarith
  have hupper : e₀ < h := by dsimp [h]; linarith
  have hdiff : g ≤ l-h := by dsimp [l,h,δ]; linarith
  have he₀ : 0 ≤ e₀ := by dsimp [e₀]; positivity
  have hlpos : 0 < l := by linarith
  let Z (c : Bool) n := ccaAnalysisRows (R n) (m n) c
  let rootInf n (V : D n) := ⨅ k : K,
    selectedRidgeRoot k.val.1 k.val.2 ((0 : Fin 2).castLE (dim n)) (empiricalGram V)
  let low n := {ω | rootInf n (Z false n ω) < l ∨ rootInf n (Z true n ω) < l}
  let rr := fun n i (ω : W n) ↦ R n i ω - m n
  have hi₀ n : iIndepFun (rr n) (P n) :=
    (hi n).comp (fun _ x ↦ x - m n) (fun _ ↦ by fun_prop)
  have hl₀ n i : HasLaw (rr n i) (multivariateGaussian 0 (S n)) (P n) :=
    (gaussian_shift_to_zero (m n) (S n)).fun_comp_hasLaw (hl n i)
  have hlow : Tendsto (fun n ↦ P n (low n)) atTop (𝓝 0) := by
    have hh := gaussian_uniform_leadingRidgeRoot_lower_bound P rr m S hS hi₀ hl₀
      (fun n ↦ dim n) a b hρ.le hxx hyy hab ha hb K hK hc hlower
    simpa only [low, rootInf, Z, ccaAnalysisRows, rr, Bool.false_eq_true, ite_false, ite_true,
      sub_add_cancel] using hh
  let edge (c : Bool) n (ω : W n) := ordinaryLeadingRootOfPair (reducedCCAViews (A n) (Z c n ω))
  have tail (c : Bool) : Tendsto (fun n ↦ P n {ω | h < edge c n ω}) atTop (𝓝 0) := by
    apply (hed c h hupper).congr
    intro n
    have hr : AEMeasurable (fun ω i ↦ R n i ω) (P n) :=
      AEMeasurable.of_eval fun i ↦ (hl n i).aemeasurable
    have hm : Measurable (fun r : Fin n → EuclideanSpace ℝ (I n) ↦
        ccaAnalysisRows (fun i (s : Fin n → EuclideanSpace ℝ (I n)) ↦ s i) (m n) c r) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      cases c <;> simp [ccaAnalysisRows, rowData, Matrix.mul_apply] <;> fun_prop
    apply nullTail_eq _ (hm.comp_aemeasurable hr)
    obtain ⟨_, hmean, hcenter⟩ := gaussian_transformed_delete_first_indepFun_both_centerings
      (R n) (hS n) (hi n) (hl n) (u n) (v n) (hxy n) (A n) (hAu n)
    cases c
    · exact hmean
    · exact hcenter
  let high n := {ω | h < edge false n ω} ∪ {ω | h < edge true n ω}
  have hhigh : Tendsto (fun n ↦ P n (high n)) atTop (𝓝 0) := by
    have hh := (tail false).add (tail true)
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ zero_le)
      (fun _ ↦ measure_union_le _ _)
  apply prob_one_of_bounds P _ low high hlow hhigh
  filter_upwards [eventual_sample_dimensions hpx hpy hγx hγy hsum] with n hn
  have hmean := gaussian_knownMean_marginalGrams_posDef_ae (R n) (m n) (S n) (hS n) (hX n)
    (hY n) (hi n) (hl n) (hn.2.trans (Nat.sub_le _ _))
  have hcenter := gaussian_sampleCentered_marginalGrams_posDef_ae (R n) (m n) (S n) (hS n)
    (hX n) (hY n) (hi n) (hl n) hn.2
  filter_upwards [hmean, hcenter] with ω hm hs
  intro hL hH c
  have h₁ : ∀ j : Bool, l ≤ rootInf n (Z j n ω) := by
    simpa only [low, Set.mem_ofPred_eq, not_or, not_lt, Bool.forall_bool] using hL
  have h₂ : ∀ j : Bool, edge j n ω ≤ h := by
    simpa only [high, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, Bool.forall_bool] using hH
  have hpd : (empiricalGram (Z c n ω)).toBlocks₁₁.PosDef ∧
      (empiricalGram (Z c n ω)).toBlocks₂₂.PosDef := by cases c <;> assumption
  apply separation_of_bounds (Z c n ω) (dim n) K hK (fun k hk ↦ ⟨(hc k hk).1,(hc k hk).2.1⟩)
    hlpos hdiff (h₁ c)
  intro k
  exact (second_le_reduced _ hpd.1 hpd.2 hn.1 (A n) (hA n)
    (hc _ k.property).1.le (hc _ k.property).2.1.le).trans (h₂ c)

end Papers.arxiv_2612_50207
