/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSubunitTraceLimits
public import Papers.arxiv_2612_50207.NoiseEdgeSpectralCertificate
import Mathlib.Tactic

/-! # Transferring an upper bound on standard Gaussian noise roots to the two fits -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped Topology MatrixOrder ENNReal

/-- Using a larger Gram divisor forms a convex combination of the original shifted
pencil and the shifted penalty. The feature matrix and the penalties stay fixed. -/
theorem bulkShiftedPencil_change_divisor {p q r m n : ℕ} (W : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ)
    (hm : 0 < m) (x y t : ℝ) :
    bulkShiftedPencil n W x y t = ((m : ℝ)/n) • bulkShiftedPencil m W x y t +
      ((1-(m : ℝ)/n)*t) • penalty p q x y := by
  have hscale : bulkGram n W = ((m : ℝ)/n) • bulkGram m W := by
    simp only [bulkGram, smul_smul]
    congr 1
    field_simp
  unfold bulkShiftedPencil
  rw [hscale]
  ext (i|i) (j|j) <;>
    simp [ridgeMatrix, ridgeCrossMatrix, penalty, frame, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁,
      toBlocks₂₂, smul_eq_mul] <;> ring

/-- For a nonnegative threshold, increasing the Gram divisor preserves any upper
bound on all ordered roots. This applies to the n−1 Gaussian contrasts with divisor n. -/
theorem bulk_roots_upper_of_divisor_le {p q r m n : ℕ} (W : Matrix (Fin r) (Fin p ⊕ Fin q) ℝ)
    (hm : 0 < m) (hmn : m ≤ n) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t)
    (h : ∀ j, selectedRidgeRoot x y j (bulkGram m W) ≤ t) :
    ∀ j, selectedRidgeRoot x y j (bulkGram n W) ≤ t := by
  apply (bulkShiftedPencil_posSemidef_iff n W hx hy t).mp
  have H := (bulkShiftedPencil_posSemidef_iff m W hx hy t).mpr h
  have hp : 0 ≤ penalty p q x y := by
    simpa [ridgeMatrix, penalty, frame] using
      (ridgeMatrix_lower_bound (0 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin q) (Fin q) ℝ)
        PosSemidef.zero PosSemidef.zero hx.le hy.le)
  have hc : (m : ℝ)/n ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr (hm.trans_le hmn) : 0 < (n:ℝ))).mpr
    (by simpa using (Nat.cast_le.mpr hmn : (m:ℝ) ≤ n))
  rw [bulkShiftedPencil_change_divisor W hm x y t]
  have hpen : (penalty p q x y).PosSemidef := by simpa only [sub_zero] using Matrix.le_iff.mp hp
  exact (H.smul (by positivity : 0 ≤ (m:ℝ)/n)).add (hpen.smul (mul_nonneg (sub_nonneg.mpr hc) ht))

/-- Tail probability for the largest root of one standard Gaussian matrix with
independent entries, using its number of rows as the Gram divisor. -/
noncomputable def standardGaussianRidgeNoiseTail (m p q : ℕ) (x y t : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin m × (Fin p ⊕ Fin q) ↦ gaussianReal 0 1)
    {z | ∃ j, t < selectedRidgeRoot x y j (bulkGram m (fun i l ↦ z (i,l)))}

/-- The sharp upper-edge estimate for one standard Gaussian noise model. Only
raw independent rows with their natural divisor occur in this hypothesis. -/
def StandardGaussianRidgeNoiseUpperEdge (g k x y : ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
    Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) → ∀ η > 0,
      Tendsto (fun n ↦ standardGaussianRidgeNoiseTail n (p n) (q n) x y
        ((candidateEdgeValues g k (x,y)).1+η)) atTop (𝓝 0)

theorem noise_tail_of_law {p q m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → Matrix (Fin m) (Fin p ⊕ Fin q) ℝ}
    (hl : HasLaw (fun ω (l : Fin m × (Fin p ⊕ Fin q)) ↦ W ω l.1 l.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (hm : 0 < m) (hmn : m ≤ n)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    P {ω | ¬ BulkExterior n x y t 0 (W ω)} ≤ standardGaussianRidgeNoiseTail m p q x y t := by
  let bad := {z : Fin m × (Fin p ⊕ Fin q) → ℝ |
    ∃ j, t < selectedRidgeRoot x y j (bulkGram m (fun i l ↦ z (i,l)))}
  have hG : Measurable (fun z : Fin m × (Fin p ⊕ Fin q) → ℝ ↦ bulkGram m (fun i l ↦ z (i,l))) := by
    apply Measurable.of_eval; intro a
    apply Measurable.of_eval; intro b
    change Measurable (fun z : Fin m × (Fin p ⊕ Fin q) → ℝ ↦ (m : ℝ)⁻¹ * ∑ i, z (i,a) * z (i,b))
    fun_prop
  have hb : MeasurableSet bad := by
    simp only [bad, ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const
      ((measurable_selectedRidgeRoot x y j).comp hG)
  change _ ≤ (Measure.pi fun _ ↦ gaussianReal 0 1) bad
  rw [← hl.measure_eq hb]
  apply measure_mono
  intro ω hω
  change ∃ j, t < selectedRidgeRoot x y j (bulkGram m (W ω))
  by_contra! h
  apply hω
  intro j
  simpa only [add_zero] using bulk_roots_upper_of_divisor_le (W ω) hm hmn hx hy ht h j

theorem shifted_ratio {d : ℕ → ℕ} {γ : ℝ}
    (h : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ)) :
    Tendsto (fun m ↦ (d (m+1) : ℝ)/m) atTop (𝓝 γ) := by
  have h' := (tendsto_add_atTop_iff_nat 1).2 h
  have hr := (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ one_ne_zero
  rw [inv_one] at hr
  have hh := h'.mul hr
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change (d (m+1) : ℝ)/(m+1 : ℕ) * ((m:ℝ)/(m+1))⁻¹ = _
  push_cast
  field_simp

/-- The standard Gaussian estimate with its row-count divisor suffices for both
original noise fits. Sample centering gives n−1 rows and retains the divisor n. -/
theorem PairedBulkRestoration.noise_edge_of_standard {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hstandard : StandardGaussianRidgeNoiseUpperEdge g k x y) (c : Bool) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y ((candidateEdgeValues g k (x,y)).1+η)
      0 (B.noise c n ω)}) atTop (𝓝 0) := by
  let t := (candidateEdgeValues g k (x,y)).1+η
  have ht : 0 < t := add_pos (candidateEdgeValues_spec (p := (x,y)) hg hk hx hy).1.1 hη
  have hu : Tendsto (fun n ↦ standardGaussianRidgeNoiseTail (bulkRowCount c n) (p n) (q n) x y t)
      atTop (𝓝 0) := by
    cases c with
    | false => exact hstandard p q hp hq η hη
    | true =>
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [bulkRowCount, ite_true, Bool.true_eq, Nat.add_one_sub_one] using
        hstandard (fun m ↦ p (m+1)) (fun m ↦ q (m+1)) (shifted_ratio hp) (shifted_ratio hq) η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  obtain ⟨H,hH⟩ := B.restore c n (by omega)
  have hl := H.noise_law
  rw [hH] at hl
  apply noise_tail_of_law hl _ _ hx hy ht.le
  · cases c <;> simp [bulkRowCount] <;> omega
  · cases c <;> simp [bulkRowCount]

open scoped Matrix.Norms.L2Operator
variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Any fixed D above the sum of the limiting aspect ratios suffices in the
Gaussian design bound. The dimension comparison uses the independent row count,
and the noise Gram matrix retains divisor n under both centering conventions. -/
theorem PairedBulkRestoration.noise_margin_at_one_of_aspect_bound
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y D : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hD : g+k < D) :
    let M := gaussianDesignBound D 1
    let δ := min x y / (max x y + M^2)
    0 < δ ∧ ∀ c, Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)})
      atTop (𝓝 0) := by
  intro M δ
  refine ⟨div_pos (lt_min hx hy) (add_pos_of_pos_of_nonneg
    (hx.trans_le (le_max_left _ _)) (sq_nonneg M)), ?_⟩
  intro c
  have hrgrow : Tendsto (bulkRowCount c) atTop atTop := by
    cases c
    · exact tendsto_id
    · exact tendsto_sub_atTop_nat 1
  have hrate := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hrgrow)
  have hrows := (bulkRowCount_div_tendsto_one c).const_mul D
  have hdims := (hp.add hq).eventually_lt hrows (by simpa only [mul_one] using hD)
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hdims, eventually_gt_atTop (0 : ℕ)] with n hdim hn
  have hr : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
  have hd : (Fintype.card (K n) : ℝ) ≤ D * bulkRowCount c n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    apply (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mp
    simpa only [add_div, mul_div_assoc] using hdim.le
  obtain ⟨H,hH⟩ := B.restore c n hn
  have htail := H.noise_design_tail hn hr ((add_pos hg hk).trans hD).le hd
  rw [hH, measureReal_def] at htail
  apply le_trans _ htail
  apply ENNReal.toReal_mono (measure_ne_top (P n) _)
  apply measure_mono
  intro ω hbad
  exact lt_of_not_ge (fun hw ↦ hbad (bulkExterior_one_of_design_bound n (B.noise c n ω) hx hy hw))

/-- Taking D=g+k+1 gives an explicit noise-root margin common to both fits. -/
theorem PairedBulkRestoration.noise_margin_at_one_sharper
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    let M := gaussianDesignBound (g+k+1) 1
    let δ := min x y / (max x y + M^2)
    0 < δ ∧ ∀ c, Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)})
      atTop (𝓝 0) :=
  B.noise_margin_at_one_of_aspect_bound hg hk hx hy hp hq (lt_add_one _)

end Papers.arxiv_2612_50207.SphericalDesign
