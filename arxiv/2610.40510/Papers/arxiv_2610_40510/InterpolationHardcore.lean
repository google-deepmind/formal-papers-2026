module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.InterpolationMeasures
public import Papers.arxiv_2610_40510.ConditionedFreeEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation for hard-core

Soften the forbidden edge to weight `1 - r`. This increases every graph partition
function. Only the two field integrals need to be taken to the hard limit.
-/

public section
namespace Papers.arxiv_2610_40510.Interpolation
open MeasureTheory Filter Topology Set
open scoped Papers.arxiv_2610_40510

private noncomputable def signal : Bool ⊕ ℝ → ℝ
  | .inl s => if s then 1 else 0
  | .inr x => max 0 (min x 1)

private lemma signal_bounds (x : Bool ⊕ ℝ) : 0 ≤ signal x ∧ signal x ≤ 1 := by
  cases x with
  | inl s => cases s <;> simp [signal]
  | inr x => exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

variable {lam m r : ℝ} {d : ℕ}

private noncomputable def soft (hl : 0 < lam) (hr : 0 ≤ r) (hr1 : r < 1) :
    Model Bool ℝ where
  a s := if s then lam else 1
  active s := by cases s <;> simp [hl]
  r := r
  r0 := hr
  r1 := hr1
  v x i := if i then signal x else 0
  unit x y := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
    exact ⟨mul_nonneg (signal_bounds x).1 (signal_bounds y).1,
      (mul_le_of_le_one_right (signal_bounds x).1 (signal_bounds y).2).trans (signal_bounds x).2⟩

private lemma soft_bond (hl : 0 < lam) (hr : 0 ≤ r) (hr1 : r < 1) (x y : Bool ⊕ ℝ) :
    (soft hl hr hr1).bond x y = 1 - r * (signal x * signal y) := by
  simp [Model.bond, Model.loss, soft]

private lemma soft_bound (hl : 0 < lam) (hr : 0 ≤ r) (hr1 : r < 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x < 1)
    (d : ℕ) (hm : 0 < m) (hm1 : m < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      1 / (n : ℝ) * (∫ g, Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re ∂cmMeasure d n) ≤
        1 / m * Real.log (∫ x : Fin d → ℝ, (1 + lam * ∏ i, (1 - r * x i)) ^ m
          ∂Measure.pi fun _ => μ) - (d : ℝ) / (2 * m) * Real.log
          (∫ x : ℝ × ℝ, (1 - r * (x.1 * x.2)) ^ m ∂μ.prod μ) + ε := by
  let A := soft hl hr hr1
  have hv (s) : Continuous fun x => A.bond (.inl s) (.inr x) := by
    simp only [A, soft_bond, signal]
    fun_prop
  have he : Continuous fun x : ℝ × ℝ => A.bond (.inr x.1) (.inr x.2) := by
    simp only [A, soft_bond, signal]
    fun_prop
  have hs : ∀ᵐ x ∂μ, signal (.inr x) = x :=
    hμ.mono fun x hx => by simp [signal, min_eq_left hx.2.le, max_eq_right hx.1]
  have hs' : ∀ᵐ x ∂Measure.pi (fun _ : Fin d => μ), ∀ i, signal (.inr (x i)) = x i :=
    eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => μ)
      (i := i)).eventually hs
  have hV : ∀ᵐ x ∂Measure.pi (fun _ : Fin d => μ),
      A.vertex d x ^ m = (1 + lam * ∏ i, (1 - r * x i)) ^ m := by
    filter_upwards [hs'] with x hx
    simp only [Model.vertex, Fintype.sum_bool, A, soft_bond, hx]
    simp [soft, signal, add_comm]
  have hE : ∀ᵐ x ∂μ.prod μ,
      A.bond (.inr x.1) (.inr x.2) ^ m = (1 - r * (x.1 * x.2)) ^ m := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hs] with x hx hy
    rw [soft_bond, hx, hy]
  filter_upwards [A.upper hv he μ d hm hm1 hε,
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hn ha
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure ha
  rw [integral_congr_ae hV, integral_congr_ae hE] at hn
  refine le_trans (mul_le_mul_of_nonneg_left
    (integral_mono Integrable.of_finite Integrable.of_finite ?_) (by positivity)) hn
  intro g
  have h := hardcorePairing_le_soft g hl (A.factor d) A.factor_pos (by
    intro σ x y hxy
    change A.bond (.inl (σ x.1)) (.inl (σ y.1)) = 1
    rw [soft_bond]
    cases hx : σ x.1 <;> cases hy : σ y.1 <;> simp [hx, hy, signal] at hxy ⊢)
  exact Real.log_le_log h.1 h.2

private lemma log_moment_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (F : ℝ → X → ℝ)
    (hm : 0 < m) (hF : ∀ r, Continuous (F r)) (hc : ∀ x, Continuous fun r => F r x)
    {B : ℝ} (hb : ∀ᵐ x ∂μ, ∀ r ∈ Icc (0 : ℝ) 1, 0 < F r x ∧ F r x ≤ B) :
    Tendsto (fun r => Real.log (∫ x, (F r x) ^ m ∂μ)) (𝓝[<] (1 : ℝ))
      (𝓝 (Real.log (∫ x, (F 1 x) ^ m ∂μ))) := by
  have hbound (r) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂μ, ‖(F r x) ^ m‖ ≤ B ^ m := by
    filter_upwards [hb] with x hx
    obtain ⟨hp, hu⟩ := hx r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_rpow hp.le hu hm.le
  have hmeas r := ((hF r).rpow_const (p := m) (fun _ => Or.inr hm.le)).measurable
  have hi : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine tendsto_log_integral (F := fun r x => F r x ^ m)
    (Eventually.of_forall hmeas) ?_ (hmeas 1) (hbound 1 hi)
    (hb.mono fun x hx => Real.rpow_pos_of_pos (hx _ hi).1 _)
    (ae_of_all _ fun x => ((hc x).rpow_const (fun _ => Or.inr hm.le)).continuousWithinAt)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact hbound _ ⟨hr.1.le, hr.2.le⟩

private lemma soft_limit (hl : 0 < lam) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x < 1) (d : ℕ) (hm : 0 < m) :
    Tendsto (fun r : ℝ =>
      1 / m * Real.log (∫ x : Fin d → ℝ, (1 + lam * ∏ i, (1 - r * x i)) ^ m
        ∂Measure.pi fun _ => μ) - (d : ℝ) / (2 * m) * Real.log
        (∫ x : ℝ × ℝ, (1 - r * (x.1 * x.2)) ^ m ∂μ.prod μ)) (𝓝[<] (1 : ℝ))
      (𝓝 (1 / m * Real.log (∫ x : Fin d → ℝ, (1 + lam * ∏ i, (1 - x i)) ^ m
        ∂Measure.pi fun _ => μ) - (d : ℝ) / (2 * m) * Real.log
        (∫ x : ℝ × ℝ, (1 - x.1 * x.2) ^ m ∂μ.prod μ))) := by
  have hV := log_moment_limit (Measure.pi fun _ : Fin d => μ)
    (fun r x => 1 + lam * ∏ i, (1 - r * x i)) hm (by intro; fun_prop)
    (by intro; fun_prop) (B := 1 + lam) (by
      have hi : ∀ᵐ x ∂Measure.pi (fun _ : Fin d => μ), ∀ i, 0 ≤ x i ∧ x i < 1 :=
        eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => μ)
          (i := i)).eventually hμ
      filter_upwards [hi] with x hx r hr
      have hp (i) : 0 ≤ 1 - r * x i := sub_nonneg.mpr
        ((mul_le_of_le_one_left (hx i).1 hr.2).trans (hx i).2.le)
      have hp' : 0 ≤ ∏ i, (1 - r * x i) := Finset.prod_nonneg fun i _ => hp i
      exact ⟨by positivity, add_le_add_right (mul_le_of_le_one_right hl.le
        (Finset.prod_le_one₀ (fun i _ => hp i)
          (fun i _ => sub_le_self _ (mul_nonneg hr.1 (hx i).1)))) _⟩)
  have hE := log_moment_limit (μ.prod μ) (fun r x => 1 - r * (x.1 * x.2)) hm
    (by intro; fun_prop) (by intro; fun_prop) (B := 1) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
        Measure.quasiMeasurePreserving_snd.ae hμ] with x hx hy r hr
      have hp := mul_nonneg hx.1 hy.1
      exact ⟨sub_pos.mpr ((mul_le_of_le_one_left hp hr.2).trans_lt
        ((mul_le_of_le_one_right hx.1 hy.2.le).trans_lt hx.2)),
        sub_le_self _ (mul_nonneg hr.1 hp)⟩)
  simpa only [one_mul] using (hV.const_mul (1 / m)).sub (hE.const_mul (d / (2 * m)))

/-- Hard-core fractional-moment bound at arbitrary positive activity. Almost-sure support
in the half-open interval suffices since the edge moment at the limit is strictly positive. -/
theorem hardcore_fractional_upper (hd : 3 ≤ d) (hl : 0 < lam)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x ∧ x < 1)
    (hm : 0 < m) (hm1 : m < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      1 / (n : ℝ) * (∫ G, Real.log (hardcorePartitionFn G (lam : ℂ)).re ∂rrgMeasure d n) ≤
        1 / m * Real.log (∫ x : Fin d → ℝ, (1 + lam * ∏ i, (1 - x i)) ^ m
          ∂Measure.pi fun _ => μ) - (d : ℝ) / (2 * m) * Real.log
          (∫ x : ℝ × ℝ, (1 - x.1 * x.2) ^ m ∂μ.prod μ) + ε := by
  obtain ⟨c, hc, htail⟩ := (regular_logz_concentration (d := d) (by omega)
    (q := 2) (by omega) hl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1)).1
  refine rrg_free_energy_upper hd
    (X := fun _ g => Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re)
    (fun n g hg => by rw [hardcorePartitionFnPairing_eq_of_isSimplePairing hg]) hc htail ?_ ε hε
  intro δ hδ
  obtain ⟨r, hr, hu⟩ := ((show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsLT zero_lt_one).and ((soft_limit hl μ hμ d hm).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ))))).exists
  filter_upwards [soft_bound hl hr.1.le hr.2 μ hμ d hm hm1 (half_pos hδ)] with n hn
  linarith

end Papers.arxiv_2610_40510.Interpolation
