module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.InterpolationPairings
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation with arbitrary field laws

The finite comparison is uniform over the law and the size of its support. Approximate
a message by a simple function of that message. The vertex and edge integrals converge
by bounded convergence, with no approximation of the graph side.
-/

public section
namespace Papers.arxiv_2610_40510.Interpolation

open MeasureTheory Filter Topology
open scoped ENNReal

section Fibres
variable {X Y : Type*} [MeasurableSpace X] [Fintype Y]

private lemma integral_fibres (μ : Measure X) [IsFiniteMeasure μ] (h : X → Y)
    (hm : ∀ y, MeasurableSet {x | h x = y}) (f : Y → ℝ) :
    (∫ x, f (h x) ∂μ) = ∑ y, μ.real {x | h x = y} * f y := by
  classical
  have he (x) : f (h x) = ∑ y, Set.indicator {z | h z = y} (fun _ => f y) x := by
    simp [Set.indicator]
  conv_lhs => simp only [he]
  rw [integral_finsetSum _ fun y _ => (integrable_const _).indicator (hm y)]
  exact Finset.sum_congr rfl fun y _ => by rw [integral_indicator_const _ (hm y), smul_eq_mul]

/-- The law on the finite range of an observable. -/
noncomputable def lawOf (μ : Measure X) [IsProbabilityMeasure μ] (h : X → Y)
    (hm : ∀ y, MeasurableSet {x | h x = y}) : Law Y where
  p y := μ.real {x | h x = y}
  nonneg _ := measureReal_nonneg
  total := by
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using
      (integral_fibres μ h hm (fun _ => 1)).symm

private lemma integral_fibres_pi (μ : Measure X) [IsProbabilityMeasure μ] (h : X → Y)
    (hm : ∀ y, MeasurableSet {x | h x = y}) {d : ℕ} (f : (Fin d → Y) → ℝ) :
    (∫ x, f (fun i => h (x i)) ∂Measure.pi fun _ : Fin d => μ) =
      ∑ y, ((lawOf μ h hm).iid (Fin d)).p y * f y := by
  have he (y : Fin d → Y) : {x : Fin d → X | (fun i => h (x i)) = y} =
      Set.univ.pi (fun i => {a | h a = y i}) := by
    ext x
    simp [funext_iff]
  rw [integral_fibres (Measure.pi fun _ : Fin d => μ) (fun x i => h (x i)) (fun y => by
    rw [he]; exact MeasurableSet.univ_pi (fun i => hm (y i))) f]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [he, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma integral_fibres_prod (μ : Measure X) [IsProbabilityMeasure μ] (h : X → Y)
    (hm : ∀ y, MeasurableSet {x | h x = y}) (f : Y × Y → ℝ) :
    (∫ x : X × X, f (h x.1, h x.2) ∂μ.prod μ) =
      ∑ a, ∑ b, (lawOf μ h hm).p a * (lawOf μ h hm).p b * f (a, b) := by
  have he (y : Y × Y) : {x : X × X | (h x.1, h x.2) = y} =
      {a | h a = y.1} ×ˢ {b | h b = y.2} := by
    ext x
    simp [Prod.ext_iff]
  rw [integral_fibres (μ.prod μ) (fun x => (h x.1, h x.2)) (fun y => by
    rw [he]; exact (hm _).prod (hm _)) f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [he, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

end Fibres

namespace Model

variable {S X Y : Type*} [Fintype S] (A : Model S X)

/-- Change the field alphabet while retaining the activity and spin interaction. -/
@[expose] noncomputable def pull (f : Y → X) : Model S Y where
  a := A.a
  active := A.active
  r := A.r
  r0 := A.r0
  r1 := A.r1
  v := fun x => A.v (Sum.map id f x)
  unit _ _ := A.unit _ _

lemma pull_partition (f : Y → X) {d n : ℕ} (g : RegPairing d n) :
    (A.pull f).partition g = A.partition g := by
  unfold partition
  refine Finset.sum_congr rfl fun u _ => congrArg ((∏ v, A.a (u v)) * ·) ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y => rfl

variable [Nonempty S] [MeasurableSpace X]

private lemma simple_bound (μ : Measure X) [IsProbabilityMeasure μ] {d n M H : ℕ}
    (ha : AdmissibleN d n) (hM : d * n = 2 * M) (hH : 0 < H) (hHM : H ≤ M)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (f : SimpleFunc X X) :
    m * (∫ g, Real.log (A.partition g) ∂cmMeasure d n) +
      M * Real.log (∫ x : X × X, A.bond (.inr (f x.1)) (.inr (f x.2)) ^ m ∂μ.prod μ) ≤
      n * Real.log (∫ x, A.vertex d (fun i => f (x i)) ^ m ∂Measure.pi fun _ => μ) +
      3 * H * A.cost m + 2 * M * A.cost m / H := by
  let h : X → ↥f.range := fun x => ⟨f x, f.mem_range_self x⟩
  have hh (y) : MeasurableSet {x | h x = y} := by
    have he : {x | h x = y} = f ⁻¹' {y.val} := by ext x; simp [h, Subtype.ext_iff]
    rw [he]
    exact f.measurableSet_fiber y.val
  have he := (A.pull (Subtype.val : ↥f.range → X)).finite_bound (lawOf μ h hh) ha hM hH hHM hm hm1
  simp only [pull_partition] at he
  have hv := integral_fibres_pi μ h hh (d := d)
    (fun t => A.vertex d (fun i => (t i).val) ^ m)
  have hb := integral_fibres_prod μ h hh (fun p => A.bond (.inr p.1.val) (.inr p.2.val) ^ m)
  change (∫ x, A.vertex d (fun i => f (x i)) ^ m ∂Measure.pi fun _ => μ) = _ at hv
  change (∫ x : X × X, A.bond (.inr (f x.1)) (.inr (f x.2)) ^ m ∂μ.prod μ) = _ at hb
  rw [hv, hb]
  exact he

end Model

/-- Bounded convergence for the log of a positive moment. -/
lemma tendsto_log_integral {Y ι : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Y → ℝ} {f : Y → ℝ} {b : ℝ}
    (hFm : ∀ᶠ i in l, Measurable (F i)) (hFb : ∀ᶠ i in l, ∀ᵐ y ∂μ, ‖F i y‖ ≤ b)
    (hf : Measurable f) (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ b) (hp : ∀ᵐ y ∂μ, 0 < f y)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun i => F i y) l (𝓝 (f y))) :
    Tendsto (fun i => Real.log (∫ y, F i y ∂μ)) l (𝓝 (Real.log (∫ y, f y ∂μ))) := by
  have hi := Integrable.of_bound hf.aestronglyMeasurable b hb
  have hpos : 0 < ∫ y, f y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi]
    have he : Function.support f =ᵐ[μ] Set.univ :=
      hp.mono fun y hy => by simp [hy.ne']
    rw [measure_congr he, measure_univ]
    norm_num
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ => b)
    (hFm.mono fun _ h => h.aestronglyMeasurable) hFb (integrable_const b) ht).log hpos.ne'

private lemma log_comp {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (G : ℕ → Y → Y) (hm : ∀ i, Measurable (G i))
    (ht : ∀ y, Tendsto (fun i => G i y) atTop (𝓝 y)) (f : Y → ℝ)
    (hf : Continuous f) (hp : ∀ y, 0 < f y) {b : ℝ} (hb : ∀ y, ‖f y‖ ≤ b) :
    Tendsto (fun i => Real.log (∫ y, f (G i y) ∂μ)) atTop
      (𝓝 (Real.log (∫ y, f y ∂μ))) := by
  refine tendsto_log_integral (b := b)
    (.of_forall fun i => hf.measurable.comp (hm i))
    (.of_forall fun _ => ae_of_all _ fun _ => hb _)
    hf.measurable (ae_of_all _ hb) (ae_of_all _ hp) ?_
  exact ae_of_all _ fun y => (hf.tendsto y).comp (ht y)

namespace Model

variable {S X : Type*} [Fintype S] [Nonempty S] (A : Model S X)

lemma vertex_bound {d : ℕ} (t : Fin d → X) {m : ℝ} (hm : 0 < m) :
    ‖A.vertex d t ^ m‖ ≤ (∑ s, A.a s) ^ m := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (A.vertex_pos d t).le m)]
  refine Real.rpow_le_rpow (A.vertex_pos d t).le
    (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (A.active s).le ?_) hm.le
  exact Finset.prod_le_one₀ (fun _ _ => (A.bond_pos _ _).le)
    (fun _ _ => sub_le_self _ (A.loss_bounds _ _).1)

omit [Nonempty S] in
lemma bond_bound (x y : X) {m : ℝ} (hm : 0 < m) : ‖A.bond (.inr x) (.inr y) ^ m‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (A.bond_pos _ _).le m)]
  exact Real.rpow_le_one (A.bond_pos _ _).le (sub_le_self _ (A.loss_bounds _ _).1) hm.le

variable [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [Nonempty S] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma vertex_cts (h : ∀ s, Continuous (fun x => A.bond (.inl s) (.inr x))) (d : ℕ) :
    Continuous (A.vertex d) :=
  continuous_finsetSum _ fun s _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (h s).comp (continuous_apply i))

/-- Finite comparison for any Borel field distribution. -/
theorem measure_bound (hV : ∀ s, Continuous (fun x => A.bond (.inl s) (.inr x)))
    (hE : Continuous (fun x : X × X => A.bond (.inr x.1) (.inr x.2)))
    (μ : Measure X) [IsProbabilityMeasure μ] {d n M H : ℕ}
    (ha : AdmissibleN d n) (hM : d * n = 2 * M) (hH : 0 < H) (hHM : H ≤ M)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    m * (∫ g, Real.log (A.partition g) ∂cmMeasure d n) +
      M * Real.log (∫ x : X × X, A.bond (.inr x.1) (.inr x.2) ^ m ∂μ.prod μ) ≤
      n * Real.log (∫ x, A.vertex d x ^ m ∂Measure.pi fun _ => μ) +
      3 * H * A.cost m + 2 * M * A.cost m / H := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp)
  let F := SimpleFunc.approxOn id measurable_id Set.univ x₀ (Set.mem_univ _)
  have hF (x : X) : Tendsto (fun j => F j x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ x₀)
      (subset_closure (Set.mem_univ _))
  have hFm (j : ℕ) : Measurable (F j) := (F j).measurable
  have hv := ((A.vertex_cts hV d).rpow_const (p := m) fun _ => Or.inr hm.le)
  have he := hE.rpow_const (p := m) fun _ => Or.inr hm.le
  have htV := log_comp (Measure.pi fun _ : Fin d => μ)
    (fun j x i => F j (x i))
    (fun j => Measurable.of_eval fun i => (hFm j).comp (measurable_pi_apply i))
    (fun x => tendsto_pi_nhds.mpr fun i => hF (x i)) (fun x => A.vertex d x ^ m)
    hv (fun x => Real.rpow_pos_of_pos (A.vertex_pos d x) m)
    (fun x => A.vertex_bound x hm)
  have htE := log_comp (μ.prod μ)
    (fun j => Prod.map (F j) (F j)) (fun j => (hFm j).prodMap (hFm j))
    (fun x => (hF x.1).prodMk_nhds (hF x.2))
    (fun x => A.bond (.inr x.1) (.inr x.2) ^ m) he
    (fun x => Real.rpow_pos_of_pos (A.bond_pos _ _) m) (fun x => A.bond_bound _ _ hm)
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (htE.const_mul (M : ℝ)))
    (((htV.const_mul (n : ℝ)).add_const _).add_const _)
    (.of_forall fun j => A.simple_bound μ ha hM hH hHM hm hm1 (F j))

private lemma normalize_estimate {B L V E ε m : ℝ} {d n M H : ℕ}
    (h : m * L + M * E ≤ n * V + 3 * H * B + 2 * M * B / H)
    (hm : 0 < m) (hn : 0 < (n : ℝ)) (hH : 0 < (H : ℝ))
    (he : (d : ℝ) * n = 2 * M) (h1 : 2 * d * B ≤ H * (ε * m))
    (h2 : 6 * H * B ≤ n * (ε * m)) :
    1 / n * L ≤ 1 / m * V - (d : ℝ) / (2 * m) * E + ε := by
  have hd : 2 * M * B / (H : ℝ) ≤ n * (ε * m) / 2 := by
    rw [div_le_iff₀ hH, ← he]
    linarith only [mul_le_mul_of_nonneg_left h1 hn.le]
  apply le_of_mul_le_mul_left _ (mul_pos hn hm)
  rw [show (n : ℝ) * m * (1 / n * L) = m * L by field_simp,
    show (n : ℝ) * m * (1 / m * V - (d : ℝ) / (2 * m) * E + ε) =
      n * V - d * n * E / 2 + n * (ε * m) by field_simp, he]
  linarith

/-- The per-vertex bound follows by first choosing the reserve and then taking large orders. -/
theorem upper (hV : ∀ s, Continuous (fun x => A.bond (.inl s) (.inr x)))
    (hE : Continuous (fun x : X × X => A.bond (.inr x.1) (.inr x.2)))
    (μ : Measure X) [IsProbabilityMeasure μ] (d : ℕ) {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * (∫ g, Real.log (A.partition g) ∂cmMeasure d n) ≤
        1 / m * Real.log (∫ x, A.vertex d x ^ m ∂Measure.pi fun _ => μ) -
        (d : ℝ) / (2 * m) * Real.log
          (∫ x : X × X, A.bond (.inr x.1) (.inr x.2) ^ m ∂μ.prod μ) + ε := by
  have hb := A.cost_nonneg hm
  obtain ⟨H, hH⟩ := exists_nat_gt (2 * d * A.cost m / (ε * m))
  have hHp : (0 : ℝ) < H := lt_of_le_of_lt (by positivity) hH
  have hH' := (div_lt_iff₀ (mul_pos hε hm)).mp hH
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (6 * H * A.cost m / (ε * m)))
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left ht, Filter.mem_inf_of_left (eventually_ge_atTop H)] with n ha hn hnH
  change AdmissibleN d n at ha
  obtain ⟨M, he⟩ := ha.2.2
  rw [← two_mul] at he
  have hHM : H ≤ M := by
    have h := Nat.mul_le_mul_right n (show 2 ≤ d from le_trans (by decide) ha.1)
    omega
  have hnp : 0 < (n : ℝ) := hHp.trans_le (Nat.cast_le.mpr hnH)
  refine normalize_estimate
    (A.measure_bound hV hE μ ha he (Nat.cast_pos.mp hHp) hHM hm hm1)
    hm hnp hHp ?_ hH'.le ((div_le_iff₀ (mul_pos hε hm)).mp hn)
  exact_mod_cast he

end Model
end Papers.arxiv_2610_40510.Interpolation
