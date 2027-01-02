/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

/-! # From a determining family to a common weak limit -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Events whose complementary probabilities vanish, on the disjoint union of sample spaces. -/
def asymptoticEventFilter (P : ∀ n, Measure (Ω n)) : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n ↦ P n {ω | (⟨n,ω⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset {s t} hs hst :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
      (fun n ↦ measure_mono (fun _ hx h ↦ hx (hst h)))
  inter_sets {s t} hs ht := by
    have hadd := hs.add ht
    rw [add_zero] at hadd
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd (fun _ ↦ zero_le)
    intro n
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω h
    exact not_and_or.mp h

theorem asymptoticEventFilter_neBot (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] : (asymptoticEventFilter P).NeBot := by
  rw [neBot_iff]
  intro hbot
  have he : ∅ ∈ asymptoticEventFilter P := empty_mem_iff_bot.mpr hbot
  change Tendsto (fun n ↦ P n {ω | (⟨n,ω⟩ : Σ n, Ω n) ∉ (∅ : Set (Σ n, Ω n))}) atTop (𝓝 0) at he
  simp at he

theorem tendsto_asymptoticEventFilter (P : ∀ n, Measure (Ω n))
    (f : ∀ n, Ω n → ℝ) (a : ℝ) :
    Tendsto (fun d : Σ n, Ω n ↦ f d.1 d.2) (asymptoticEventFilter P) (𝓝 a) ↔
      TendsToZeroInProbability P (fun n ω ↦ f n ω - a) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  constructor <;> intro h ε hε
  · have h' := h ε hε
    change Tendsto (fun n ↦ P n {ω | ¬ |f n ω - a| < ε}) atTop (𝓝 0) at h'
    simpa only [not_lt] using h'
  · change Tendsto (fun n ↦ P n {ω | ¬ |f n ω - a| < ε}) atTop (𝓝 0)
    simpa only [not_lt] using h ε hε

/-- Deterministic limits of continuous coordinates on a compact space specify a nonempty
fiber. A continuous observable that is constant on that fiber has the same probability
limit for both experiments. The coordinates need not distinguish all points. -/
theorem common_limit_of_compact_test_fiber {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (m : Bool → ∀ n, Ω n → X) (g : ι → C(X, ℝ)) (L : ι → ℝ)
    (hc : ∀ c i, TendsToZeroInProbability P (fun n ω ↦ g i (m c n ω) - L i)) :
    ∃ x : X, (∀ i, g i x = L i) ∧ ∀ c (f : C(X, ℝ)),
      (∀ y : X, (∀ i, g i y = L i) → f y = f x) →
      TendsToZeroInProbability P (fun n ω ↦ f (m c n ω) - f x) := by
  let G := fun x i ↦ g i x
  have hG : Continuous G := continuous_pi fun i ↦ (g i).continuous
  let F := asymptoticEventFilter P
  let _ : F.NeBot := asymptoticEventFilter_neBot P
  let d := fun c (w : Σ n, Ω n) ↦ m c w.1 w.2
  have hlim (c : Bool) : Tendsto (G ∘ d c) F (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_asymptoticEventFilter P (fun n ω ↦ g i (m c n ω)) (L i)).mpr (hc c i)
  have hclosed : IsClosed (range G) := (isCompact_range hG).isClosed
  obtain ⟨x,hx⟩ := hclosed.mem_of_tendsto (hlim false)
    (.of_forall fun w ↦ mem_range_self (d false w))
  refine ⟨x,congrFun hx,?_⟩
  intro c f hf
  apply (tendsto_asymptoticEventFilter P _ _).mp
  rw [Metric.tendsto_nhds]
  intro ε hε
  let bad := {y : X | ε ≤ dist (f y) (f x)}
  have hb : IsClosed bad := isClosed_le continuous_const (f.continuous.dist continuous_const)
  have hi : IsClosed (G '' bad) := (hb.isCompact.image hG).isClosed
  have he : L ∉ G '' bad := by
    rintro ⟨y,hy,hyL⟩
    have heq := hf y (congrFun hyL)
    change ε ≤ dist (f y) (f x) at hy
    rw [heq,dist_self] at hy
    exact hε.not_ge hy
  filter_upwards [(hlim c) (hi.isOpen_compl.mem_nhds he)] with w hw
  apply lt_of_not_ge
  exact fun hh ↦ hw ⟨d c w,hh,rfl⟩

/-- If continuous coordinates separate the points of a compact space and converge in
probability to the same constants in both experiments, then the constants determine a
single point. Every continuous scalar observable converges in probability to its value. -/
theorem common_limit_of_compact_separating_tests {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (m : Bool → ∀ n, Ω n → X) (g : ι → C(X, ℝ))
    (hsep : ∀ x y : X, (∀ i, g i x = g i y) → x = y) (L : ι → ℝ)
    (hc : ∀ c i, TendsToZeroInProbability P (fun n ω ↦ g i (m c n ω) - L i)) :
    ∃ x : X, (∀ i, g i x = L i) ∧ ∀ c (f : C(X, ℝ)),
      TendsToZeroInProbability P (fun n ω ↦ f (m c n ω) - f x) := by
  obtain ⟨x,hx,h⟩ := common_limit_of_compact_test_fiber P m g L hc
  refine ⟨x,hx,fun c f ↦ h c f ?_⟩
  intro y hy
  rw [hsep y x (fun i ↦ (hy i).trans (hx i).symm)]

/-- Bounded finite positive measures on a compact space acquire a common deterministic
weak limit once their integrals against a measure-determining family converge in probability.
The measures may have zero mass. -/
theorem finiteMeasure_limit_of_determining_tests {E ι : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [T2Space E] [BorelSpace E] [CompactSpace E]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (M : ℝ≥0) (m : Bool → ∀ n, Ω n → FiniteMeasure E) (hm : ∀ c n ω, (m c n ω).mass ≤ M)
    (g : ι → C(E, ℝ)) (hsep : ∀ μ ν : FiniteMeasure E,
      (∀ i, (∫ x, g i x ∂(μ : Measure E)) = ∫ x, g i x ∂(ν : Measure E)) → μ = ν)
    (L : ι → ℝ) (hc : ∀ c i, TendsToZeroInProbability P
      (fun n ω ↦ (∫ x, g i x ∂(m c n ω : Measure E)) - L i)) :
    ∃ μ : FiniteMeasure E, μ.mass ≤ M ∧
      (∀ i, (∫ x, g i x ∂(μ : Measure E)) = L i) ∧ ∀ c (f : C(E, ℝ)),
        TendsToZeroInProbability P
          (fun n ω ↦ (∫ x, f x ∂(m c n ω : Measure E)) - ∫ x, f x ∂(μ : Measure E)) := by
  let K := {μ : FiniteMeasure E | μ.mass ≤ M}
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace E M)
  let eval (f : C(E, ℝ)) : C(K, ℝ) :=
    ⟨fun μ ↦ ∫ x, f x ∂(μ.val : Measure E),
      (FiniteMeasure.continuous_integral_of_compactSpace f).comp continuous_subtypeVal⟩
  let m' (c : Bool) (n : ℕ) (ω : Ω n) : K := ⟨m c n ω, hm c n ω⟩
  obtain ⟨x,hx,hf⟩ := common_limit_of_compact_separating_tests P m' (fun i ↦ eval (g i))
    (fun x y h ↦ Subtype.ext (hsep x.val y.val h)) L hc
  exact ⟨x.val,x.property,hx,fun c f ↦ hf c (eval f)⟩

end Papers.arxiv_2612_50207
