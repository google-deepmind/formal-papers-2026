/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StandardGaussianNullEdge
import Mathlib.Tactic

/-! # Ordering the view dimensions in the ordinary Gaussian CCA null law -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology ENNReal

variable {n p q : ℕ}

private theorem ordinaryRoot_swap_le
    (X : Matrix (Fin n) (Fin (p+1)) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef) :
    ordinaryLeadingRootOfPair (X,Y) ≤ ordinaryLeadingRootOfPair (Y,X) := by
  let S := empiricalGram (fromCols X Y)
  let T := empiricalGram (fromCols Y X)
  let e := Equiv.sumComm (Fin (q+1)) (Fin (p+1))
  have hT : T = S.submatrix e e := by ext (i|i) (j|j) <;> rfl
  have hC : ridgeCrossMatrix T = (ridgeCrossMatrix S).submatrix e e := by
    rw [hT]
    ext (i|i) (j|j) <;> rfl
  have hB : ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ 0 0 =
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ 0 0).submatrix e e := by
    rw [hT]
    simp only [ridgeMatrix, zero_smul, add_zero]
    ext (i|i) (j|j) <;> rfl
  obtain ⟨F,hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S
    (empiricalGram_posSemidef _) hX hY (le_refl 0) (le_refl 0)
  obtain ⟨G,hG⟩ := exists_orderedRidgeBasis_of_definite_marginals T
    (empiricalGram_posSemidef _) hY hX (le_refl 0) (le_refl 0)
  let k : Fin (Fintype.card (Fin (p+1) ⊕ Fin (q+1))) := ⟨0, by simp⟩
  let j : Fin (Fintype.card (Fin (q+1) ⊕ Fin (p+1))) := ⟨0, by simp⟩
  have hr : IsRidgeRoot T 0 0 (F.root k) := by
    let v := F.basis k
    refine ⟨v ∘ e, ?_, ?_⟩
    · intro hz
      apply F.basis.ne_zero k
      funext i
      simpa [Function.comp_def, v] using congrFun hz (e.symm i)
    · rw [hC, hB, submatrix_mulVec_equiv, submatrix_mulVec_equiv]
      have hv : (v ∘ e) ∘ e.symm = v := by funext i; simp
      rw [hv, F.eigen]
      rfl
  obtain ⟨i,hi⟩ := (isRidgeRoot_iff_exists_ordered_root T G).mp hr
  calc
    _ = F.root k := (hF k).symm
    _ = G.root i := hi.symm
    _ ≤ G.root j := G.decreasing (show j ≤ i from Nat.zero_le _)
    _ = _ := hG j

/-- Exchanging the two views preserves the leading ordinary canonical correlation. -/
theorem ordinaryLeadingRootOfPair_swap
    (X : Matrix (Fin n) (Fin (p+1)) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef) :
    ordinaryLeadingRootOfPair (X,Y) = ordinaryLeadingRootOfPair (Y,X) :=
  le_antisymm (ordinaryRoot_swap_le X Y hX hY) (ordinaryRoot_swap_le Y X hY hX)

/-- Append a column to the right of the first view. -/
def appendCCAColumn (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin (p+1)) ℝ := fun i ↦ Fin.snoc (X i) (a i)

/-- Pathwise monotonicity holds for every appended column with a full rank augmented view. -/
theorem ordinaryLeadingRootOfPair_le_append
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ) (a : Fin n → ℝ)
    (hX : (empiricalGram (appendCCAColumn X a)).PosDef) (hY : (empiricalGram Y).PosDef) :
    ordinaryLeadingRootOfPair (X,Y) ≤ ordinaryLeadingRootOfPair (appendCCAColumn X a,Y) := by
  let Z := fromCols (appendCCAColumn X a) Y
  let e := keepAfterDeletingXColumn (q := q+1) (Fin.last p)
  have he : Z.submatrix id e = fromCols X Y := by
    ext i (j|j)
    · change Fin.snoc (α := fun _ ↦ ℝ) (X i) (a i) ((Fin.last p).succAbove j) = X i j
      simp
    · rfl
  let k : Fin (Fintype.card (Fin p ⊕ Fin (q+1))) := ⟨0, by simp⟩
  have hi := (ordinaryCCARoots_interlace_deleteXColumn (empiricalGram Z)
    (empiricalGram_posSemidef Z) hX hY (Fin.last p) k).2
  change selectedRidgeRoot 0 0 k (empiricalGram (Z.submatrix id e)) ≤
    ordinaryLeadingRootOfPair (appendCCAColumn X a,Y) at hi
  rwa [he] at hi

private abbrev rowMatrix {ι : Type*} (z : Fin n → EuclideanSpace ℝ ι) :=
  Matrix.of fun i j ↦ z i j

/-- The standard Gaussian row model has full rank in each view almost surely. -/
theorem standardGaussian_marginalGrams_posDef_ae (n p q : ℕ) (hd : max p q ≤ n) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin q))),
      let Z := Matrix.of fun i j ↦ z i j
      (empiricalGram Z.toCols₁).PosDef ∧ (empiricalGram Z.toCols₂).PosDef := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin q))
  let π := Measure.pi fun _ : Fin n ↦ ν
  let R := fun (i : Fin n) (z : Fin n → EuclideanSpace ℝ (Fin p ⊕ Fin q)) ↦ z i
  have hr (i : Fin n) : HasLaw (R i) (multivariateGaussian 0 1) π := by
    rw [multivariateGaussian_zero_one]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have hi : iIndepFun R π := (iIndepFun_iff_hasLaw_pi_pi hr).mpr (by
    simp only [multivariateGaussian_zero_one]
    exact (MeasurePreserving.id π).hasLaw)
  have hh := gaussian_knownMean_marginalGrams_posDef_ae R 0 1 PosSemidef.one
    ((PosDef.one : (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ).PosDef).submatrix
      Sum.inl_injective)
    ((PosDef.one : (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ).PosDef).submatrix
      Sum.inr_injective) hi hr hd
  filter_upwards [hh] with z hz
  simp only [sub_zero] at hz
  exact hz

private theorem standard_select {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : κ ↪ ι) :
    MeasurePreserving (selectCoords e) (stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  simpa only [multivariateGaussian_zero_one, map_zero, submatrix_one_embedding] using
    gaussian_coordinate_law e 0 1 PosSemidef.one

private theorem measurable_root_tail (n p q : ℕ) (t : ℝ) :
    MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)) |
      t < ordinaryCCARootOfRows z} := by
  apply measurableSet_lt measurable_const
  apply measurable_ordinaryLeadingRootOfPair.comp
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
    apply Measurable.of_eval <;> intro j <;>
    change Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)) ↦ z i _) <;> fun_prop

/-- Exchanging positive view dimensions gives exactly the same standard Gaussian tail. -/
theorem standardGaussianCCATail_swap (n p q : ℕ) (hd : max (p+1) (q+1) ≤ n) (t : ℝ) :
    standardGaussianCCATail n (p+1) q t = standardGaussianCCATail n (q+1) p t := by
  let e := (Equiv.sumComm (Fin (q+1)) (Fin (p+1))).toEmbedding
  have h := (measurePreserving_pi _ _ fun _ : Fin n ↦ standard_select e).hasLaw
  unfold standardGaussianCCATail
  rw [← h.measure_eq (measurable_root_tail n (q+1) p t)]
  apply measure_congr
  filter_upwards [standardGaussian_marginalGrams_posDef_ae n (p+1) (q+1) hd] with z hz
  apply Iff.of_eq
  exact congrArg (t < ·) (ordinaryLeadingRootOfPair_swap _ _ hz.1 hz.2)

private theorem standard_select_and_coordinate {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ↪ ι) (k : ι) (hk : k ∉ Set.range e) :
    MeasurePreserving (fun z : EuclideanSpace ℝ ι ↦ (selectCoords e z, z k))
      (stdGaussian (EuclideanSpace ℝ ι)) ((stdGaussian (EuclideanSpace ℝ κ)).prod
        (gaussianReal 0 1)) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let g := gaussianReal 0 1
  have hcoord : MeasurePreserving (ofLp : EuclideanSpace ℝ ι → ι → ℝ) ν
      (Measure.pi fun _ : ι ↦ g) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show ν = _ from (map_pi_eq_stdGaussian (ι := ι)).symm,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  let f := fun (j : ι) (z : EuclideanSpace ℝ ι) ↦ z j
  have hf (j : ι) : HasLaw (f j) g ν :=
    ((measurePreserving_eval (fun _ : ι ↦ g) j).comp hcoord).hasLaw
  have hi := (iIndepFun_iff_hasLaw_pi_pi hf).mpr hcoord.hasLaw
  have hsets := hi.indepFun_set (Set.range e) {k} (Set.disjoint_singleton_right.mpr hk)
    (fun j ↦ (show Measurable (f j) by dsimp [f]; fun_prop))
  let keep := fun (x : Set.range e → ℝ) ↦ toLp 2 (fun j : κ ↦ x ⟨e j, j, rfl⟩)
  have hkeep : Measurable keep := by
    apply (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable.comp
    exact Measurable.of_eval fun j ↦ measurable_pi_apply (⟨e j, j, rfl⟩ : Set.range e)
  have hind : IndepFun (selectCoords e) (f k) ν :=
    hsets.comp hkeep (measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set ι)))
  exact (hind.hasLaw_prod (standard_select e).hasLaw (hf k)).measurePreserving
    ((selectCoords e).continuous.measurable.prodMk (by fun_prop))

/-- Under the enlarged standard Gaussian law, dropping the last X column recovers the
original joint row array. The dropped column has n independent standard normal entries
and is independent of that entire array, as expressed by the product on the right. -/
theorem standardGaussianCCA_append_column_law (n p q : ℕ) :
    let e := keepAfterDeletingXColumn (q := q+1) (Fin.last p)
    let k : Fin (p+1) ⊕ Fin (q+1) := Sum.inl (Fin.last p)
    MeasurePreserving (fun z : Fin n → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)) ↦
      (fun i ↦ selectCoords e (z i), fun i ↦ z i k))
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))))
      ((Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)))).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
  intro e k
  have hk : k ∉ Set.range e := by
    rintro ⟨i|j,he⟩
    · exact (Fin.last p).succAbove_ne i (Sum.inl.inj he)
    · change (Sum.inr j : Fin (p+1) ⊕ Fin (q+1)) = Sum.inl (Fin.last p) at he
      cases he
  let E := EuclideanSpace ℝ (Fin p ⊕ Fin (q+1))
  let _ : ∀ _ : Fin n, SigmaFinite (stdGaussian E) := fun _ ↦ inferInstance
  let _ : ∀ _ : Fin n, SigmaFinite (gaussianReal 0 1) := fun _ ↦ inferInstance
  exact (measurePreserving_arrowProdEquivProdArrow E ℝ (Fin n)
    (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)))) (fun _ ↦ gaussianReal 0 1)).comp
    (measurePreserving_pi _ _ fun _ : Fin n ↦ standard_select_and_coordinate e k hk)

/-- Append the supplied column to X, leaving all entries of Y unchanged. -/
def appendCCAColumnToRows
    (w : (Fin n → EuclideanSpace ℝ (Fin p ⊕ Fin (q+1))) × (Fin n → ℝ))
    (i : Fin n) : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)) :=
  toLp 2 (Sum.elim (Fin.snoc (fun j ↦ w.1 i (.inl j)) (w.2 i)) (fun j ↦ w.1 i (.inr j)))

/-- Drawing the original arrays and the new column independently and adjoining the
column produces exactly the standard Gaussian law in the augmented dimensions. -/
theorem standardGaussianCCA_append_measurePreserving (n p q : ℕ) :
    MeasurePreserving (appendCCAColumnToRows (n := n) (p := p) (q := q))
      ((Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)))).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))) := by
  let e := keepAfterDeletingXColumn (q := q+1) (Fin.last p)
  let k : Fin (p+1) ⊕ Fin (q+1) := .inl (Fin.last p)
  let split := fun (z : Fin n → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) ↦
    (fun i ↦ selectCoords e (z i), fun i ↦ z i k)
  have h := standardGaussianCCA_append_column_law n p q
  have hm : Measurable (appendCCAColumnToRows (n := n) (p := p) (q := q)) := by
    apply Measurable.of_eval
    intro i
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro j
    cases j with
    | inl a =>
      cases a using Fin.lastCases with
      | last => simp only [Sum.elim_inl, Fin.snoc_last]; fun_prop
      | cast a => simp only [Sum.elim_inl, Fin.snoc_castSucc]; fun_prop
    | inr b => simp only [Sum.elim_inr]; fun_prop
  have hinv : appendCCAColumnToRows ∘ split = id := by
    funext z i
    ext j
    cases j with
    | inl a =>
      cases a using Fin.lastCases with
      | last => simp [appendCCAColumnToRows, split, k]
      | cast a =>
        simp [appendCCAColumnToRows, split]
        change z i (.inl ((Fin.last p).succAbove a)) = _
        rw [Fin.succAbove_last]
    | inr b => rfl
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  change Measure.map (appendCCAColumnToRows ∘ split) _ = _
  rw [hinv, Measure.map_id]

/-- On the product probability space of the original standard Gaussian rows and an
independent standard normal column, the leading root increases weakly almost surely. -/
theorem standardGaussianCCA_append_ae (n p q : ℕ) (hd : max (p+1) (q+1) ≤ n) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)))).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1),
      ordinaryCCARootOfRows w.1 ≤ ordinaryCCARootOfRows (appendCCAColumnToRows w) := by
  have h := (standardGaussianCCA_append_measurePreserving n p q).quasiMeasurePreserving.tendsto_ae
    (standardGaussian_marginalGrams_posDef_ae n (p+1) (q+1) hd)
  filter_upwards [h] with w hw
  exact ordinaryLeadingRootOfPair_le_append (rowMatrix w.1).toCols₁ (rowMatrix w.1).toCols₂
    w.2 hw.1 hw.2

/-- Appending one independent standard Gaussian column gives an upper bound for every
exceedance probability of the leading ordinary root, including when the dimensions tie. -/
theorem standardGaussianCCATail_le_append (n p q : ℕ) (hd : max (p+1) (q+1) ≤ n) (t : ℝ) :
    standardGaussianCCATail n p q t ≤ standardGaussianCCATail n (p+1) q t := by
  let ν := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin (q+1)))
  let g := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hfirst : MeasurePreserving Prod.fst (ν.prod g) ν := measurePreserving_fst
  have h := standardGaussianCCA_append_measurePreserving n p q
  unfold standardGaussianCCATail
  rw [← hfirst.hasLaw.measure_eq (measurable_root_tail n p q t),
    ← h.hasLaw.measure_eq (measurable_root_tail n (p+1) q t)]
  apply measure_mono_ae
  filter_upwards [standardGaussianCCA_append_ae n p q hd] with w hw
  exact fun ht ↦ lt_of_lt_of_le ht hw

/-- Put the larger view first and add a column only in a tie. The dimensions on the
right are strictly ordered, and the inequality holds at every threshold. -/
theorem standardGaussianCCATail_le_strictOrder (n p q : ℕ) (t : ℝ)
    (hd : max (max p q + 1) (min p q + 2) ≤ n) :
    standardGaussianCCATail n (p+1) q t ≤
      standardGaussianCCATail n (max (max p q + 1) (min p q + 2)) (min p q) t := by
  rcases lt_trichotomy p q with hp | rfl | hq
  · have he : max (max p q + 1) (min p q + 2) = q+1 := by omega
    rw [he, min_eq_left hp.le]
    exact (standardGaussianCCATail_swap n p q (by omega) t).le
  · simpa using (standardGaussianCCATail_le_append n (p+1) p (by omega) t)
  · have he : max (max p q + 1) (min p q + 2) = p+1 := by omega
    rw [he, min_eq_right hq.le]

/-- For equal positive view dimensions d(n)+1, padding gives dimensions d(n)+2 and
d(n)+1 with the same limiting aspect ratio. A vanishing upper tail for the padded
pair therefore gives a vanishing upper tail for the original pair. -/
theorem standardGaussianCCATail_equalDims_of_append (d : ℕ → ℕ) {γ : ℝ}
    (hd : Tendsto (fun n ↦ ((d n+1 : ℕ) : ℝ)/n) atTop (𝓝 γ)) (hγ : γ < 1) :
    Tendsto (fun n ↦ ((d n+2 : ℕ) : ℝ)/n) atTop (𝓝 γ) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ standardGaussianCCATail n (d n+2) (d n) t) atTop (𝓝 0) →
        Tendsto (fun n ↦ standardGaussianCCATail n (d n+1) (d n) t) atTop (𝓝 0) := by
  have hpad : Tendsto (fun n ↦ ((d n+2 : ℕ) : ℝ)/n) atTop (𝓝 γ) := by
    have h := hd.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at h
    apply h.congr
    intro n
    change ((d n+1 : ℕ) : ℝ)/n + 1/n = _
    rw [← add_div]
    push_cast
    ring
  refine ⟨hpad, fun t ht ↦ ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [hpad.eventually_lt_const hγ, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdim : d n+2 < n := by exact_mod_cast (div_lt_one hn').mp h
  exact standardGaussianCCATail_le_append n (d n+1) (d n) (by omega) t

end Papers.arxiv_2612_50207
