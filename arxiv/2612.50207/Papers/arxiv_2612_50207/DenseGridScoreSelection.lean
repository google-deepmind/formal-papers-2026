/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.Data.List.MinMax
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tuning over increasingly dense penalty grids -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- On a nonempty ordered grid, choose the first point attaining the largest score. -/
noncomputable def firstGridMaximizer {Z : Type*} [Inhabited Z] (L : List Z)
    (f : Z → ℝ) : Z := (L.argmax f).getD default

/-- The selected point maximizes the criterion and precedes every other tied maximizer. -/
theorem firstGridMaximizer_spec {Z : Type*} [Inhabited Z] [DecidableEq Z]
    (L : List Z) (f : Z → ℝ) (hne : L ≠ []) :
    let z := firstGridMaximizer L f
    z ∈ L ∧ (∀ y ∈ L, f y ≤ f z) ∧ ∀ y ∈ L, f z ≤ f y → L.idxOf z ≤ L.idxOf y := by
  change firstGridMaximizer L f ∈ L ∧ _
  cases h : L.argmax f with
  | none => exact (hne (List.argmax_eq_none.mp h)).elim
  | some z =>
    have heq : firstGridMaximizer L f = z := by simp [firstGridMaximizer,h]
    rw [heq]
    exact List.argmax_eq_some_iff.mp h

/-- The covering radius in Corollary 7.2 gives an eventual approximation to every
point in the compact set, uniformly in that point. -/
theorem denseGrid_of_coverRadius_tendsto {Z : Type*} [PseudoMetricSpace Z]
    (K : Set Z) (hK : IsCompact K) (G : ℕ → Finset Z) (hne : ∀ n, (G n).Nonempty)
    (hmesh : Tendsto (fun n ↦ ⨆ z : K, Metric.infDist z.val (↑(G n) : Set Z)) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ∃ y ∈ G n, dist y z < δ := by
  intro δ hδ
  filter_upwards [hmesh.eventually_lt_const hδ] with n hn
  let f := fun z : Z ↦ Metric.infDist z (↑(G n) : Set Z)
  obtain ⟨B,hB⟩ := hK.bddAbove_image (Metric.continuous_infDist_pt (↑(G n) : Set Z)).continuousOn
  have hbound : BddAbove (Set.range fun z : K ↦ f z.val) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,rfl⟩
    exact hB ⟨z.val,z.property,rfl⟩
  intro z hz
  have hnear := (le_ciSup (f := fun x : K ↦ f x.val) hbound ⟨z,hz⟩).trans_lt hn
  obtain ⟨y,hyg,hy⟩ := (Metric.infDist_lt_iff (Finset.coe_nonempty.mpr (hne n))).mp hnear
  exact ⟨y,hyg,(dist_comm z y) ▸ hy⟩

/-- If the grid approaches every point of the search set, an approximate maximizer of the
reported criterion attains the oracle value. Both the reported score and every admissible
fresh score at the chosen point are covered by a single tail event. -/
theorem denseGrid_score_selection {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Z : Type*} [PseudoMetricSpace Z] (P : ∀ n, Measure (Ω n))
    (K : Set Z) (G : ℕ → Finset Z) (hGK : ∀ n z, z ∈ G n → z ∈ K)
    (hdense : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ∃ y ∈ G n, dist y z < δ)
    (q : Z → ℝ) (zStar : Z) (hzStar : zStar ∈ K) (hcont : ContinuousAt q zStar)
    (hupper : ∀ z ∈ K, q z ≤ q zStar)
    (reported : ∀ n, Bool → Ω n → Z → ℝ) (fresh : ∀ n, Bool → Ω n → Z → W n → ℝ)
    (fit : ∀ n, Bool → Ω n → Z → W n → Prop) (chosen : ∀ n, Bool → Ω n → Z)
    (hmem : ∀ n c ω, chosen n c ω ∈ G n)
    (slack : ∀ n, Ω n → ℝ) (hslack : TendsToZeroInProbability P slack)
    (hmax : ∀ n, ∀ᵐ ω ∂P n, ∀ c z, z ∈ G n →
      reported n c ω z ≤ reported n c ω (chosen n c ω) + slack n ω)
    (hreport : ∀ t > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      t ≤ |reported n c ω z - q z|}) atTop (𝓝 0))
    (hfresh : ∀ t > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ t ≤ |fresh n c ω z w - q z|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c,
      ε ≤ |reported n c ω (chosen n c ω) - q zStar| ∨ ∃ w, fit n c ω (chosen n c ω) w ∧
        ε ≤ |fresh n c ω (chosen n c ω) w - q zStar|}) atTop (𝓝 0) := by
  intro ε hε
  let t := ε/6
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨δ,hδ,hq⟩ := Metric.continuousAt_iff.mp hcont t ht
  have total := (hreport t ht).add ((hfresh t ht).add (hslack t ht))
  simp only [add_zero] at total
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hdense δ hδ] with n hn
  obtain ⟨y,hy,hyδ⟩ := hn zStar hzStar
  have hyq : |q y - q zStar| < t := by simpa only [Real.dist_eq] using hq hyδ
  apply (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add (le_refl _) (measure_union_le _ _)))
  filter_upwards [hmax n] with ω hmaxω
  rintro ⟨c,hbad⟩
  by_contra h
  have hreported (z : Z) (hz : z ∈ K) : |reported n c ω z - q z| < t :=
    lt_of_not_ge (fun he ↦ h (Or.inl ⟨c,z,hz,he⟩))
  have htarget (z : Z) (hz : z ∈ K) (w : W n) (hw : fit n c ω z w) :
      |fresh n c ω z w - q z| < t :=
    lt_of_not_ge (fun he ↦ h (Or.inr (Or.inl ⟨c,z,hz,w,hw,he⟩)))
  have hoptimization : slack n ω < t :=
    (le_abs_self _).trans_lt (lt_of_not_ge (fun he ↦ h (Or.inr (Or.inr he))))
  have hz := hGK n (chosen n c ω) (hmem n c ω)
  obtain ⟨hylo,_⟩ := abs_lt.mp hyq
  obtain ⟨hry,_⟩ := abs_lt.mp (hreported y (hGK n y hy))
  have hselected := (abs_lt.mp (hreported _ hz)).2
  have hbest := hmaxω c y hy
  have hqmax := hupper _ hz
  rcases hbad with hr | ⟨w,hw,hf⟩
  · apply hr.not_gt
    rw [abs_lt]
    dsimp only [t] at hylo hry hoptimization hselected
    constructor <;> linarith
  · apply hf.not_gt
    obtain ⟨hlo,hhi⟩ := abs_lt.mp (htarget _ hz w hw)
    rw [abs_lt]
    dsimp only [t] at hylo hry hoptimization hselected hlo hhi
    constructor <;> linarith

/-- The joint tail implies convergence in probability of each reported score and of the
fresh score for any almost surely admissible choice of fitted direction. -/
theorem selected_scores_tendsto_of_joint_tail {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (reported : ∀ n, Bool → Ω n → ℝ)
    (fresh : ∀ n, Bool → Ω n → W n → ℝ) (fit : ∀ n, Bool → Ω n → W n → Prop)
    (value : ℝ)
    (htail : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |reported n c ω - value| ∨
      ∃ w, fit n c ω w ∧ ε ≤ |fresh n c ω w - value|}) atTop (𝓝 0))
    (c : Bool) (w : ∀ n, Ω n → W n) (hw : ∀ n, ∀ᵐ ω ∂P n, fit n c ω (w n ω)) :
    TendsToZeroInProbability P (fun n ω ↦ reported n c ω - value) ∧
      TendsToZeroInProbability P (fun n ω ↦ fresh n c ω (w n ω) - value) := by
  constructor <;> intro ε hε <;>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail ε hε)
      (fun _ ↦ zero_le) <;> intro n
  · exact measure_mono (fun ω hω ↦ ⟨c, Or.inl hω⟩)
  · apply measure_mono_ae
    filter_upwards [hw n] with ω hfit
    exact fun hω ↦ ⟨c, Or.inr ⟨w n ω,hfit,hω⟩⟩

end Papers.arxiv_2612_50207
