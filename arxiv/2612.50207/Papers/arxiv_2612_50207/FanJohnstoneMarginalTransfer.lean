/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeConfinementRate
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # From conditional marginal tails to the two fixed-offset edge estimates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory
open scoped Topology ENNReal

/-- A uniform bound on the first-view tail for good values of the second view
costs at most the probability of a bad second view under the product law. -/
theorem prod_tail_le_of_good_fiber {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (PY : Measure Y) (PX : Measure X) [IsProbabilityMeasure PY] [IsProbabilityMeasure PX]
    {G : Set Y} (hG : MeasurableSet G) {S : Set (Y × X)} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 ≤ ε) (hfiber : ∀ y ∈ G, PX.real (Prod.mk y ⁻¹' S) ≤ ε) :
    (PY.prod PX).real S ≤ ε + PY.real Gᶜ := by
  let A := S ∩ (G ×ˢ (univ : Set X))
  have hA : MeasurableSet A := hS.inter (hG.prod MeasurableSet.univ)
  have hgood : (PY.prod PX) A ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply hA]
    calc
      _ ≤ ∫⁻ (_ : Y), ENNReal.ofReal ε ∂PY := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ G
        · have h := ENNReal.ofReal_le_ofReal (hfiber y hy)
          rw [ofReal_measureReal] at h
          exact (measure_mono (show Prod.mk y ⁻¹' A ⊆ Prod.mk y ⁻¹' S from
            fun x hx ↦ hx.1)).trans h
        · have hempty : Prod.mk y ⁻¹' A = ∅ := by
            ext x
            simp [A,hy]
          simp [hempty]
      _ = _ := by simp
  have hgBound : (PY.prod PX).real A ≤ ε := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hε] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hgood
  have hcover : S ⊆ A ∪ (Gᶜ ×ˢ (univ : Set X)) := by
    intro a ha
    by_cases h : a.1 ∈ G
    · exact Or.inl ⟨ha,h,mem_univ _⟩
    · exact Or.inr ⟨h,mem_univ _⟩
  calc
    _ ≤ (PY.prod PX).real A + (PY.prod PX).real (Gᶜ ×ˢ (univ : Set X)) :=
      (measureReal_mono hcover).trans (measureReal_union_le _ _)
    _ ≤ _ := by simpa only [measureReal_prod_prod,probReal_univ,mul_one] using
      add_le_add_left hgBound (PY.real Gᶜ)

/-- Conditional tightness at a common rate on good fibers implies unconditional
tightness at that rate. The multiplier is chosen independently of the good fiber. -/
theorem prod_isBoundedInProbabilityAtRate_of_uniform_fiber
    {Y X : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] [∀ n, MeasurableSpace (X n)]
    (PY : ∀ n, Measure (Y n)) (PX : ∀ n, Measure (X n))
    [∀ n, IsProbabilityMeasure (PY n)] [∀ n, IsProbabilityMeasure (PX n)]
    (G : ∀ n, Set (Y n)) (Z : ∀ n, Y n × X n → ℝ) (d : ℕ → ℝ)
    (hgood : Tendsto (fun n ↦ (PY n).real (G n)ᶜ) atTop (𝓝 0))
    (hZ : ∀ n, Measurable (Z n))
    (hfiber : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ y ∈ G n,
      (PX n).real {x | M*d n < |Z n (y,x)|} ≤ ε) :
    IsBoundedInProbabilityAtRate (fun n ↦ (PY n).prod (PX n)) Z d := by
  intro ε hε
  obtain ⟨M,hM,hm⟩ := hfiber (ε/2) (half_pos hε)
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,hgood.eventually_lt_const (half_pos hε)] with n hmn hn
  let C := toMeasurable (PY n) (G n)ᶜ
  have hC : MeasurableSet C := measurableSet_toMeasurable ..
  have hsub : Cᶜ ⊆ G n := fun y hy ↦ by
    by_contra h
    exact hy (subset_toMeasurable (PY n) (G n)ᶜ h)
  have hb := prod_tail_le_of_good_fiber (PY n) (PX n) hC.compl
    (S := {a | M*d n < |Z n a|})
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hZ n)))
    (half_pos hε).le (fun y hy ↦ hmn y (hsub hy))
  exact hb.trans ((add_le_add_right (show (PY n).real Cᶜᶜ ≤ ε/2 by
      simpa only [compl_compl,C,measureReal_def,measure_toMeasurable] using hn.le)
      (ε/2)).trans_eq (add_halves ε))

/-- At the two fixed offsets a discrepancy of order `1/N` between the centers
preserves the unconditional `N^(−2/3)` marginal rate. -/
theorem prod_fixedOffsets_edgeRate_of_uniform_fiber
    {Y X : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] [∀ n, MeasurableSpace (X n)]
    (PY : ∀ n, Measure (Y n)) (PX : ∀ n, Measure (X n))
    [∀ n, IsProbabilityMeasure (PY n)] [∀ n, IsProbabilityMeasure (PX n)]
    (G : ∀ n, Set (Y n)) (N : ℕ → ℕ) (A Z : Bool → ∀ n, Y n × X n → ℝ)
    (hgood : Tendsto (fun n ↦ (PY n).real (G n)ᶜ) atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, 0 < N n) (hZ : ∀ b n, Measurable (Z b n))
    {K : ℝ} (hK : 0 ≤ K)
    (hshift : ∀ᶠ n in atTop, ∀ b y, y ∈ G n → ∀ x,
      |Z b n (y,x)-A b n (y,x)| ≤ K/(N n : ℝ)) :
    let d := fun n ↦ (N n : ℝ)^(-(2/3 : ℝ))
    (∀ b (ε : ℝ), 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ y ∈ G n,
      (PX n).real {x | M*d n < |A b n (y,x)|} ≤ ε) →
    ∀ b, IsBoundedInProbabilityAtRate (fun n ↦ (PY n).prod (PX n)) (Z b) d := by
  intro d hfiber b
  apply prod_isBoundedInProbabilityAtRate_of_uniform_fiber PY PX G (Z b) d hgood (hZ b)
  intro ε hε
  obtain ⟨M,hM,hf⟩ := hfiber b ε hε
  refine ⟨M+K, add_pos_of_pos_of_nonneg hM hK, ?_⟩
  filter_upwards [hn,hshift,hf] with n hn hs hm y hy
  apply (measureReal_mono ?_).trans (hm y hy)
  intro x hx
  have h1 : 1 ≤ (N n : ℝ) := by exact_mod_cast hn
  have hN : (N n : ℝ)⁻¹ ≤ d n := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hdy : K/(N n : ℝ) ≤ K*d n := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hN hK
  have habs : |Z b n (y,x)| ≤ |Z b n (y,x)-A b n (y,x)| + |A b n (y,x)| := by
    simpa only [sub_zero] using abs_sub_le (Z b n (y,x)) (A b n (y,x)) 0
  change (M+K)*d n < |Z b n (y,x)| at hx
  change M*d n < |A b n (y,x)|
  linarith only [hs b y hy x,hdy,habs,hx]

end Papers.arxiv_2612_50207
