module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyCore

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Revealed Entropy Variational Topology, Profile Moments, and KL Lower Bound

Variational compactness/continuity, pinning entropy bounds, and foundational Step 4 estimates for
**Lemma 4.20** (`lem:revealed-entropy-bound`, Appendix E.3) and **Lemma 5.6**
(`lem:exponential-overlap`, Section 5.2) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. **Variational compactness, continuity, and pinning bounds**: compactness of `Simplex Ω`,
   `ProbabilityMeasure (Simplex Ω)`, and `CavityMessageDist π`; weak-convergence continuity of
   product integrals via Stone–Weierstrass; continuity and maximizer attainment of
   `revealedBetheFunctional`; the vertex pinning entropy bound; the barycenter approximation
   upper bound; and `maxRevealedBethe bk d t s = o(s)` as `s ↓ 0` under
   `UniqueVariationalMaximizer`.
2. **Profile moments and KL lower bound**: deterministic profile bound, uniform profile moments
   `𝔼_{ℚ_{n,j}}[D^m] = O((log(n+1)/n)^{m/2})`, and the KL lower bound
   `log a_{n,j} ≤ 𝔼_{ℚ_{n,j}}[log 𝒵_G]`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Variational Compactness, Continuity, and Pinning Bounds -/

section VariationalCompactness

/-- The probability simplex `Simplex Ω` is compact (scoped to this paper's namespace). -/
scoped instance instCompactSpaceSimplex {Ω : Type*} [Fintype Ω] : CompactSpace (Simplex Ω) := by
  have hsub : {μ : Ω → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1} ⊆
      Set.univ.pi fun _ : Ω => Set.Icc (0 : ℝ) 1 := fun μ ⟨hnn, hsum⟩ a _ =>
    ⟨hnn a, (Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)).trans_eq hsum⟩
  have hclosed : IsClosed {μ : Ω → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1} := by
    have h1 : IsClosed {μ : Ω → ℝ | ∀ a, 0 ≤ μ a} := by
      rw [show {μ : Ω → ℝ | ∀ a, 0 ≤ μ a} = ⋂ a : Ω, {μ : Ω → ℝ | 0 ≤ μ a} by ext; simp]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {μ : Ω → ℝ | ∑ a, μ a = 1} :=
      isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
    exact h1.inter h2
  have hcpt : IsCompact {μ : Ω → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1} :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcpt

/-- The space of probability measures on `Simplex Ω` is compact in the weak topology (scoped to
this paper's namespace). -/
scoped instance instCompactSpaceProbabilityMeasureSimplex {Ω : Type*} [Fintype Ω] :
    CompactSpace (ProbabilityMeasure (Simplex Ω)) := by
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (Simplex Ω)) : Measure (Simplex Ω)) | ν ∈ (Set.univ : Set _)} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    exact ⟨Set.univ, isCompact_univ, fun μ _ => by simp⟩
  have hcpt : IsCompact (closure (Set.univ : Set (ProbabilityMeasure (Simplex Ω)))) :=
    prop_prokhorov_compact htight
  rw [closure_univ] at hcpt
  exact ⟨hcpt⟩

/-- Every continuous function on `Simplex Ω` integrates continuously against
`ProbabilityMeasure`. -/
theorem continuous_integral_simplex_of_continuous {Ω : Type*} [Fintype Ω]
    {f : Simplex Ω → ℝ} (hf : Continuous f) :
    Continuous (fun ν : ProbabilityMeasure (Simplex Ω) =>
      ∫ μ : Simplex Ω, f μ ∂(ν : Measure (Simplex Ω))) := by
  let g : BoundedContinuousFunction (Simplex Ω) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  simpa [g] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

/-- `CavityMessageDist π` is closed in `ProbabilityMeasure (Simplex Ω)`. -/
theorem isClosed_cavityMessageDist {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) :
    IsClosed (CavityMessageDist π) := by
  have heq : CavityMessageDist π =
      ⋂ a : Ω, {ν : ProbabilityMeasure (Simplex Ω) |
        ∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω)) = π a} := by
    ext ν; simp [CavityMessageDist]
  rw [heq]
  exact isClosed_iInter fun a =>
    isClosed_eq (continuous_integral_simplex_of_continuous (continuous_simplex_coord a))
      continuous_const

/-- `CavityMessageDist π` is compact in `ProbabilityMeasure (Simplex Ω)`. -/
theorem isCompact_cavityMessageDist {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) :
    IsCompact (CavityMessageDist π) :=
  (isClosed_cavityMessageDist π).isCompact

private lemma integrable_continuous_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  let g : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  exact Integrable.of_bound hf.aestronglyMeasurable ‖g‖
    (ae_of_all _ fun x => BoundedContinuousFunction.norm_coe_le_norm g x)

/-- Weak-convergence continuity of `ν ↦ ∫ F d(ν^⊗ι)` for any continuous `F : (ι → Simplex Ω) → ℝ`
and finite index type `ι`. -/
theorem continuous_integral_pi_of_continuous {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {F : (ι → Simplex Ω) → ℝ} (hF : Continuous F) :
    Continuous (fun ν : ProbabilityMeasure (Simplex Ω) =>
      ∫ μ : ι → Simplex Ω, F μ ∂Measure.pi (fun _ : ι => (ν : Measure (Simplex Ω)))) := by
  classical
  let X := Simplex Ω
  let S : Set C(ι → X, ℝ) :=
    {f | ∃ h : ι → C(X, ℝ), ∀ x : ι → X, f x = ∏ i : ι, h i (x i)}
  have h1S : (1 : C(ι → X, ℝ)) ∈ S := ⟨fun _ => 1, fun _ => by simp⟩
  have hmulS : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S := by
    rintro f ⟨hf, hfeq⟩ g ⟨hg, hgeq⟩
    refine ⟨fun i => hf i * hg i, fun x => ?_⟩
    change f x * g x = ∏ i, (hf i (x i) * hg i (x i))
    rw [hfeq x, hgeq x, Finset.prod_mul_distrib]
  have hmul_span : ∀ f ∈ Submodule.span ℝ S, ∀ g ∈ Submodule.span ℝ S,
      f * g ∈ Submodule.span ℝ S := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => ∀ g ∈ Submodule.span ℝ S,
      f * g ∈ Submodule.span ℝ S) ?_ ?_ ?_ ?_ hf
    · intro f hfS g hg
      refine Submodule.span_induction (p := fun g _ => f * g ∈ Submodule.span ℝ S)
        ?_ ?_ ?_ ?_ hg
      · intro g hgS; exact Submodule.subset_span (hmulS f hfS g hgS)
      · simp
      · intro g₁ g₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
      · intro r g _ hg'; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hg'
    · intro _ _; simp
    · intro f₁ f₂ _ _ h1 h2 g hg; rw [add_mul]; exact Submodule.add_mem _ (h1 g hg) (h2 g hg)
    · intro r f _ hf' g hg; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (hf' g hg)
  let A : Subalgebra ℝ C(ι → X, ℝ) :=
    { carrier := (Submodule.span ℝ S : Set C(ι → X, ℝ))
      mul_mem' := fun hf hg => hmul_span _ hf _ hg
      one_mem' := Submodule.subset_span h1S
      add_mem' := fun hf hg => Submodule.add_mem _ hf hg
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span h1S) }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    have hex_a : ∃ a : Ω, (x i).1 a ≠ (y i).1 a := by
      by_contra h; push Not at h; exact hi (Subtype.ext (funext h))
    obtain ⟨a, ha⟩ := hex_a
    let h : ι → C(X, ℝ) := fun j =>
      if j = i then ⟨fun μ => μ.1 a, continuous_simplex_coord a⟩ else 1
    let f : C(ι → X, ℝ) := ⟨fun z => ∏ j : ι, h j (z j),
      continuous_finsetProd _ fun j _ => (h j).continuous.comp (continuous_apply j)⟩
    have hfA : f ∈ A := Submodule.subset_span ⟨h, fun _ => rfl⟩
    refine ⟨f, ⟨f, hfA, rfl⟩, ?_⟩
    have hval : ∀ z : ι → X, f z = (z i).1 a := fun z => by
      change ∏ j : ι, h j (z j) = (z i).1 a
      rw [Finset.prod_eq_single i]
      · simp [h]
      · intro j _ hji; simp [h, hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hval x, hval y]; exact ha
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hcont_A : ∀ G : C(ι → X, ℝ), G ∈ A →
      Continuous (fun ν : ProbabilityMeasure X =>
        ∫ μ : ι → X, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) := fun G hG => by
    refine Submodule.span_induction
      (p := fun G _ => Continuous (fun ν : ProbabilityMeasure X =>
        ∫ μ : ι → X, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X))))
      ?_ ?_ ?_ ?_ hG
    · rintro f ⟨h, hfeq⟩
      have heq : (fun ν : ProbabilityMeasure X =>
            ∫ μ : ι → X, f μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) =
          fun ν : ProbabilityMeasure X =>
            ∏ i : ι, ∫ μ : X, h i μ ∂(ν : Measure X) := funext fun ν => by
        simp_rw [hfeq]
        exact MeasureTheory.integral_fintype_prod_eq_prod (fun i μ => h i μ)
      rw [heq]
      exact continuous_finsetProd _ fun i _ =>
        continuous_integral_simplex_of_continuous (h i).continuous
    · simpa using (continuous_const : Continuous fun _ : ProbabilityMeasure X => (0 : ℝ))
    · intro g₁ g₂ _ _ h1 h2
      have heq : (fun ν : ProbabilityMeasure X =>
            ∫ μ : ι → X, (g₁ + g₂) μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) =
          fun ν : ProbabilityMeasure X =>
            (∫ μ : ι → X, g₁ μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) +
            (∫ μ : ι → X, g₂ μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) := funext fun ν =>
        integral_add (integrable_continuous_of_compact _ g₁.continuous)
          (integrable_continuous_of_compact _ g₂.continuous)
      rw [heq]; exact h1.add h2
    · intro r g _ hg
      have heq : (fun ν : ProbabilityMeasure X =>
            ∫ μ : ι → X, (r • g) μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) =
          fun ν : ProbabilityMeasure X =>
            r * ∫ μ : ι → X, g μ ∂Measure.pi (fun _ : ι => (ν : Measure X)) := funext fun ν => by
        simpa [Pi.smul_apply, smul_eq_mul] using
          integral_const_mul r (fun μ : ι → X => g μ)
            (μ := Measure.pi (fun _ : ι => (ν : Measure X)))
      rw [heq]; exact continuous_const.mul hg
  rw [continuous_iff_continuousAt]
  intro ν₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Fc : C(ι → X, ℝ) := ⟨F, hF⟩
  have hmem : Fc ∈ closure (A : Set C(ι → X, ℝ)) := by
    have : Fc ∈ A.topologicalClosure := by rw [hdense]; trivial
    exact this
  obtain ⟨G, hGA, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  have happrox : ∀ ν : ProbabilityMeasure X,
      |∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν : Measure X)) -
        ∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X))| < ε / 3 := fun ν => by
    let P := Measure.pi (fun _ : ι => (ν : Measure X))
    have hsub : ∫ μ, F μ ∂P - ∫ μ, G μ ∂P = ∫ μ, (Fc - G) μ ∂P :=
      (integral_sub (integrable_continuous_of_compact P hF)
        (integrable_continuous_of_compact P G.continuous)).symm
    rw [hsub]
    have hbd : ∀ μ : ι → X, ‖(Fc - G) μ‖ ≤ dist Fc G := fun μ => by
      rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (Fc - G) μ
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := P)
      (f := fun μ => (Fc - G) μ) (C := dist Fc G) (ae_of_all _ hbd)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at hnorm
    exact lt_of_le_of_lt hnorm hdist
  have hG_ev : ∀ᶠ ν : ProbabilityMeasure X in 𝓝 ν₀,
      dist (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X)))
        (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hcont_A G hGA).continuousAt) (ε / 3) (by positivity)
  filter_upwards [hG_ev] with ν hGν
  change dist (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X)))
    (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))) < ε / 3 at hGν
  rw [Real.dist_eq] at hGν ⊢
  have h1 := happrox ν; have h2 := happrox ν₀
  have htri : |∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν : Measure X)) -
      ∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))| ≤
      |∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν : Measure X)) -
        ∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X))| +
      |∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X)) -
        ∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))| +
      |∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X)) -
        ∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))| := by
    have hsplit : (∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) -
        (∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))) =
        ((∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) -
          (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X)))) +
        ((∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν : Measure X))) -
          (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X)))) -
        ((∫ μ, F μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X))) -
          (∫ μ, G μ ∂Measure.pi (fun _ : ι => (ν₀ : Measure X)))) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Weak-convergence continuity of `ν ↦ ∫ F d(ν ⊗ ν)` for continuous
`F : Simplex Ω × Simplex Ω → ℝ`. -/
theorem continuous_integral_prod_of_continuous {Ω : Type*} [Fintype Ω]
    {F : Simplex Ω × Simplex Ω → ℝ} (hF : Continuous F) :
    Continuous (fun ν : ProbabilityMeasure (Simplex Ω) =>
      ∫ p : Simplex Ω × Simplex Ω, F p
        ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω)))) := by
  let X := Simplex Ω
  let e : (Fin 2 → X) ≃ₜ X × X :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => Fin.cons p.1 (Fin.cons p.2 finZeroElim)
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd }
  have hmp : ∀ ν : ProbabilityMeasure X,
      Measure.map e (Measure.pi (fun _ : Fin 2 => (ν : Measure X))) =
        (ν : Measure X).prod (ν : Measure X) := fun ν => by
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply e.continuous.measurable (hs.prod ht)]
    have hpre : e ⁻¹' (s ×ˢ t) = Set.univ.pi (Fin.cons s (Fin.cons t finZeroElim)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · exact h0
        · exact h1
      · intro h; exact ⟨h 0, h 1⟩
    rw [hpre, Measure.pi_pi]
    simp [Fin.prod_univ_two]
  have heq : (fun ν : ProbabilityMeasure X =>
        ∫ p : X × X, F p ∂((ν : Measure X).prod (ν : Measure X))) =
      fun ν : ProbabilityMeasure X =>
        ∫ μ : Fin 2 → X, F (e μ) ∂Measure.pi (fun _ : Fin 2 => (ν : Measure X)) :=
    funext fun ν => by
      rw [← hmp ν, integral_map e.continuous.measurable.aemeasurable hF.aestronglyMeasurable]
  rw [heq]
  exact continuous_integral_pi_of_continuous (hF.comp e.continuous)

private lemma continuous_cavityVertexFactor {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (k : ℕ) (t : ℝ) : Continuous (cavityVertexFactor bk k t) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i)))

private lemma continuous_cavityEdgeFactor {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (t : ℝ) :
    Continuous (fun p : Simplex Ω × Simplex Ω => cavityEdgeFactor bk t p.1 p.2) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((continuous_simplex_coord a).comp continuous_fst).mul continuous_const).mul
      ((continuous_simplex_coord b).comp continuous_snd)

/-- The integer-degree Bethe functional `ℬ_{k,t}` is continuous on
`ProbabilityMeasure (Simplex Ω)`. -/
theorem continuous_betheFunctionalInt {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (k : ℕ)
    (t : ℝ) : Continuous (betheFunctionalInt bk k t) := by
  unfold betheFunctionalInt
  exact (continuous_integral_pi_of_continuous
      (Real.continuous_mul_log.comp (continuous_cavityVertexFactor bk k t))).sub
    (continuous_const.mul (continuous_integral_prod_of_continuous
      (Real.continuous_mul_log.comp (continuous_cavityEdgeFactor bk t))))

/-- The pinning penalty `bethePinningTerm` is continuous on `ProbabilityMeasure (Simplex Ω)`. -/
theorem continuous_bethePinningTerm {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (t : ℝ) :
    Continuous (bethePinningTerm bk t) := by
  unfold bethePinningTerm
  refine continuous_integral_simplex_of_continuous
    (continuous_finsetSum _ fun a _ => continuous_const.mul ?_)
  exact ((continuous_finsetSum _ fun b _ =>
    continuous_const.mul (continuous_simplex_coord b)).sub continuous_const).pow 2

/-- The revealed Bethe functional is continuous on `ProbabilityMeasure (Simplex Ω)`. -/
theorem continuous_revealedBetheFunctional {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (k : ℕ) (t s : ℝ) : Continuous (revealedBetheFunctional bk k t s) :=
  (continuous_betheFunctionalInt bk k t).add
    (continuous_const.mul (continuous_bethePinningTerm bk t))

/-- Under `SafeBetheKernel`, the revealed Bethe functional attains its maximum `maxRevealedBethe`
on `CavityMessageDist π(t)`. -/
theorem exists_maximizer_revealedBetheFunctional {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (d : ℕ) (s : ℝ) :
    ∃ ν₀ ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re),
      (∀ ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re),
        revealedBetheFunctional bk d t s ν ≤ revealedBetheFunctional bk d t s ν₀) ∧
      maxRevealedBethe bk d t s = revealedBetheFunctional bk d t s ν₀ := by
  let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
  have hne : (CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)).Nonempty :=
    ⟨diracMessageDist π₀, diracMessageDist_mem π₀⟩
  obtain ⟨ν₀, hν₀_mem, hν₀_max⟩ := (isCompact_cavityMessageDist _).exists_isMaxOn hne
    (continuous_revealedBetheFunctional bk d t s).continuousOn
  refine ⟨ν₀, hν₀_mem, fun ν hν => hν₀_max hν, ?_⟩
  unfold maxRevealedBethe
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact hν₀_max hν
  · refine le_csSup ?_ ⟨ν₀, hν₀_mem, rfl⟩
    exact ⟨revealedBetheFunctional bk d t s ν₀, by rintro _ ⟨ν, hν, rfl⟩; exact hν₀_max hν⟩

/-- At `δ_{π(t)}`, `bethePinningTerm` vanishes. -/
theorem bethePinningTerm_dirac {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) :
    let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
    bethePinningTerm bk t (diracMessageDist π₀) = 0 := by
  intro π₀
  simp only [bethePinningTerm, diracMessageDist, ProbabilityMeasure.coe_mk, integral_dirac]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hrow : ∑ b : Ω, (bk.M (t : ℂ) a b).re * π₀.1 b = 1 := hk.M_row_sum a
  simp [hrow]

/-- `maxRevealedBethe bk d t s ≥ 0` for every `s : ℝ` under `SafeBetheKernel`. -/
theorem maxRevealedBethe_nonneg {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (d : ℕ) (s : ℝ) : 0 ≤ maxRevealedBethe bk d t s := by
  let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
  obtain ⟨ν₀, _, hmax, heq⟩ := exists_maximizer_revealedBetheFunctional hk d s
  rw [heq]
  have hB : betheFunctionalInt bk d t (diracMessageDist π₀) = 0 := by
    simpa using betheFunctional_dirac bk hk.P_real hk.π_pos hk.π_sum (d : ℝ)
  have hP0 : bethePinningTerm bk t (diracMessageDist π₀) = 0 := bethePinningTerm_dirac hk
  have h0 : revealedBetheFunctional bk d t s (diracMessageDist π₀) = 0 := by
    simp [revealedBetheFunctional, hB, hP0]
  exact h0 ▸ hmax _ (diracMessageDist_mem π₀)

/-- Algebraic product rule for `(∏ x_i) log (∏ x_i)` on nonnegative reals. -/
private lemma prod_mul_log_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    (∏ i : ι, x i) * Real.log (∏ i : ι, x i) =
      ∑ i : ι, (x i * Real.log (x i)) * ∏ j ∈ Finset.univ.erase i, x j := by
  by_cases hall : ∀ i : ι, 0 < x i
  · rw [Real.log_prod fun i _ => (hall i).ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∏ j : ι, x j = x i * ∏ j ∈ Finset.univ.erase i, x j :=
      (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)).symm
    rw [hsplit]; ring
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hx0 : x i₀ = 0 := le_antisymm hi₀ (hx i₀)
    have hprod0 : ∏ i : ι, x i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hx0
    rw [hprod0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi; simp [hx0]
    · have hmem : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero hmem hx0, mul_zero]

/-- Elementary lower bound `v log v ≥ v - 1` for all `v ≥ 0`. -/
private lemma sub_one_le_mul_log {v : ℝ} (hv : 0 ≤ v) : v - 1 ≤ v * Real.log v := by
  rcases hv.eq_or_lt with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hm
    linarith

/-- **Vertex pinning entropy bound (Appendix E.3, Step 3)**: for any `ν ∈ 𝒫_{π(t)}` and `s ≥ 0`,
`(1 - s) 𝔼[V_l log V_l] + s ∑_a π_a 𝔼[T_a log T_a] ≤ 𝔼[V_l log V_l] + l s bethePinningTerm`. -/
theorem vertex_pinning_entropy_bound {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t s : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (l : ℕ)
    {ν : ProbabilityMeasure (Simplex Ω)}
    (hν : ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) :
    let P := Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))
    let T (a : Ω) (μ : Fin l → Simplex Ω) : ℝ :=
      ∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b
    (1 - s) * (∫ μ, cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ) ∂P) +
        s * ∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ, T a μ * Real.log (T a μ) ∂P ≤
      (∫ μ, cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ) ∂P) +
        (l : ℝ) * s * bethePinningTerm bk t ν := by
  classical
  intro P T
  have hV_nn : ∀ μ : Fin l → Simplex Ω, 0 ≤ cavityVertexFactor bk l t μ := fun μ =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hk.π_nonneg a)
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hk.M_nonneg a b) ((μ i).2.1 b))
  have hV_int_eq : ∫ μ, cavityVertexFactor bk l t μ ∂P = 1 :=
    integral_cavityVertexFactor_eq_one bk l hk.P_real hk.π_pos hk.π_sum hν
  have hVlogV_nn : 0 ≤ ∫ μ, cavityVertexFactor bk l t μ *
      Real.log (cavityVertexFactor bk l t μ) ∂P := by
    have h1 : ∫ μ, (cavityVertexFactor bk l t μ - 1) ∂P ≤
        ∫ μ, cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ) ∂P :=
      integral_mono
        ((integrable_continuous_of_compact P (continuous_cavityVertexFactor bk l t)).sub
          (integrable_const 1))
        (integrable_continuous_of_compact P
          (Real.continuous_mul_log.comp (continuous_cavityVertexFactor bk l t)))
        fun μ => sub_one_le_mul_log (hV_nn μ)
    rw [integral_sub (integrable_continuous_of_compact P (continuous_cavityVertexFactor bk l t))
      (integrable_const 1), hV_int_eq, integral_const, probReal_univ, smul_eq_mul,
      mul_one, sub_self] at h1
    exact h1
  have hf_cont : ∀ a : Ω, Continuous (fun μ : Simplex Ω =>
      ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) := fun a =>
    continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_simplex_coord b)
  have hf_nn : ∀ a : Ω, ∀ μ : Simplex Ω, 0 ≤ ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b :=
    fun a μ => Finset.sum_nonneg fun b _ => mul_nonneg (hk.M_nonneg a b) (μ.2.1 b)
  have hf_mean : ∀ a : Ω,
      ∫ μ : Simplex Ω, (∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) ∂(ν : Measure (Simplex Ω)) = 1 :=
    fun a => by
      rw [integral_finsetSum _ fun b _ =>
        (integrable_continuous_of_compact _ (continuous_simplex_coord b)).const_mul _]
      simp_rw [integral_const_mul, show ∀ b, ∫ μ, μ.1 b ∂(ν : Measure (Simplex Ω)) = _ from hν]
      exact hk.M_row_sum a
  have hT_eq : ∀ a : Ω, ∫ μ, T a μ * Real.log (T a μ) ∂P =
      (l : ℝ) * ∫ μ : Simplex Ω, (∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) *
        Real.log (∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) ∂(ν : Measure (Simplex Ω)) := fun a => by
    let fa : Simplex Ω → ℝ := fun μ => ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b
    have hpt : ∀ μ : Fin l → Simplex Ω, T a μ * Real.log (T a μ) =
        ∑ i : Fin l, ∏ j : Fin l, if j = i then fa (μ j) * Real.log (fa (μ j)) else fa (μ j) := by
      intro μ
      rw [show T a μ = ∏ i : Fin l, fa (μ i) by rfl, prod_mul_log_prod (fun i => hf_nn a (μ i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1, fa]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ => integrable_continuous_of_compact P
      (continuous_finsetProd _ fun j _ => by
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          exact (Real.continuous_mul_log.comp (hf_cont a)).comp (continuous_apply j)
        · simp only [hji, ↓reduceIte]; exact (hf_cont a).comp (continuous_apply j))]
    have hterm : ∀ i : Fin l,
        (∫ μ : Fin l → Simplex Ω,
          ∏ j : Fin l, (if j = i then fa (μ j) * Real.log (fa (μ j)) else fa (μ j)) ∂P) =
        ∫ μ : Simplex Ω, fa μ * Real.log (fa μ) ∂(ν : Measure (Simplex Ω)) := fun i => by
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin l => (ν : Measure (Simplex Ω)))
        (fun j μ => if j = i then fa μ * Real.log (fa μ) else fa μ), Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji, fa, hf_mean a]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hterm, fa]
  have hT_le : ∀ a : Ω, ∫ μ, T a μ * Real.log (T a μ) ∂P ≤
      (l : ℝ) * ∫ μ : Simplex Ω,
        ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2 ∂(ν : Measure (Simplex Ω)) := fun a => by
    rw [hT_eq a]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg l)
    let fa : Simplex Ω → ℝ := fun μ => ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b
    have hint_log : Integrable (fun μ : Simplex Ω => fa μ * Real.log (fa μ))
        (ν : Measure (Simplex Ω)) :=
      integrable_continuous_of_compact _ (Real.continuous_mul_log.comp (hf_cont a))
    have hint1 : Integrable (fun μ : Simplex Ω => fa μ - 1) (ν : Measure (Simplex Ω)) :=
      integrable_continuous_of_compact _ ((hf_cont a).sub continuous_const)
    have hint2 : Integrable (fun μ : Simplex Ω => (fa μ - 1) ^ 2) (ν : Measure (Simplex Ω)) :=
      integrable_continuous_of_compact _ (((hf_cont a).sub continuous_const).pow 2)
    have hmono : ∫ μ : Simplex Ω, fa μ * Real.log (fa μ) ∂(ν : Measure (Simplex Ω)) ≤
        ∫ μ : Simplex Ω, ((fa μ - 1) + (fa μ - 1) ^ 2) ∂(ν : Measure (Simplex Ω)) :=
      integral_mono hint_log (hint1.add hint2) fun μ => by linarith [xlogx_sub_le_sq (hf_nn a μ)]
    rw [integral_add hint1 hint2,
      integral_sub (integrable_continuous_of_compact _ (hf_cont a)) (integrable_const 1),
      hf_mean a, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self,
      zero_add] at hmono
    exact hmono
  have hpin_eq : bethePinningTerm bk t ν =
      ∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ : Simplex Ω,
        ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2 ∂(ν : Measure (Simplex Ω)) := by
    unfold bethePinningTerm
    have hint_p : ∀ a : Ω, Integrable (fun μ : Simplex Ω =>
        (bk.π (t : ℂ) a).re * ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2)
        (ν : Measure (Simplex Ω)) := fun a =>
      integrable_continuous_of_compact _
        (continuous_const.mul (((hf_cont a).sub continuous_const).pow 2))
    rw [integral_finsetSum _ fun a _ => hint_p a]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  have hsum_le : ∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ, T a μ * Real.log (T a μ) ∂P ≤
      (l : ℝ) * bethePinningTerm bk t ν := by
    rw [hpin_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    calc (bk.π (t : ℂ) a).re * ∫ μ, T a μ * Real.log (T a μ) ∂P
        ≤ (bk.π (t : ℂ) a).re * ((l : ℝ) * ∫ μ : Simplex Ω,
            ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2 ∂(ν : Measure (Simplex Ω))) :=
          mul_le_mul_of_nonneg_left (hT_le a) (hk.π_nonneg a)
      _ = (l : ℝ) * ((bk.π (t : ℂ) a).re * ∫ μ : Simplex Ω,
            ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2 ∂(ν : Measure (Simplex Ω))) := by
          ring
  have hs_le : s * ∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ, T a μ * Real.log (T a μ) ∂P ≤
      (l : ℝ) * s * bethePinningTerm bk t ν := by
    have := mul_le_mul_of_nonneg_left hsum_le hs0
    linarith
  nlinarith

/-- **Barycenter approximation upper bound (Appendix E.3, Step 3)**: for any continuous functional
`H` on `ProbabilityMeasure (Simplex Ω)` and `ε > 0`, there exists `δ > 0` such that any `ν` whose
barycenter is within `δ` in `ℓ₁` of `π` satisfies `H ν ≤ max_{𝒫_π} H + ε`. -/
theorem barycenter_approx_upper_bound {Ω : Type*} [Fintype Ω]
    {H : ProbabilityMeasure (Simplex Ω) → ℝ} (hH : Continuous H)
    {π : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : ProbabilityMeasure (Simplex Ω),
      (∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω))) - π a|) < δ →
      H ν ≤ sSup (H '' CavityMessageDist π) + ε := by
  let M : ℝ := sSup (H '' CavityMessageDist π)
  have hbdd : BddAbove (H '' CavityMessageDist π) :=
    ((isCompact_cavityMessageDist π).image hH).bddAbove
  let K : Set (ProbabilityMeasure (Simplex Ω)) := {ν | M + ε ≤ H ν}
  have hK_cpt : IsCompact K := (isClosed_le continuous_const hH).isCompact
  let d_bary : ProbabilityMeasure (Simplex Ω) → ℝ := fun ν =>
    ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω))) - π a|
  have hd_cont : Continuous d_bary :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_integral_simplex_of_continuous (continuous_simplex_coord a)).sub
        continuous_const).abs
  by_cases hKe : K.Nonempty
  · obtain ⟨ν₀, hν₀K, hν₀_min⟩ := hK_cpt.exists_isMinOn hKe hd_cont.continuousOn
    have hd_pos : 0 < d_bary ν₀ := by
      have hnn : 0 ≤ d_bary ν₀ := Finset.sum_nonneg fun a _ => abs_nonneg _
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hmem : ν₀ ∈ CavityMessageDist π := fun a => by
        have hterm0 : |(∫ μ : Simplex Ω, μ.1 a ∂(ν₀ : Measure (Simplex Ω))) - π a| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ => abs_nonneg _).mp h0.symm a
            (Finset.mem_univ a)
        exact sub_eq_zero.mp (abs_eq_zero.mp hterm0)
      have hle : H ν₀ ≤ M := le_csSup hbdd ⟨ν₀, hmem, rfl⟩
      have hge : M + ε ≤ H ν₀ := hν₀K
      linarith
    refine ⟨d_bary ν₀, hd_pos, fun ν hν => ?_⟩
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (hν₀_min hgt.le) hν
  · rw [Set.not_nonempty_iff_eq_empty] at hKe
    refine ⟨1, zero_lt_one, fun ν _ => ?_⟩
    by_contra hgt
    push Not at hgt
    have : ν ∈ K := hgt.le
    rw [hKe] at this
    exact this

/-- **Little-`o(s)` variational maximum under Condition 1 (Section 5.2, Lemma 5.6)**:
under `UniqueVariationalMaximizer bk d t`, `maxRevealedBethe bk d t s / s → 0` as `s ↓ 0`. -/
theorem maxRevealedBethe_little_o_s {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {d : ℕ} {t : ℝ}
    (hk : SafeBetheKernel bk t) (huniq : UniqueVariationalMaximizer bk d t) :
    Tendsto (fun s : ℝ => maxRevealedBethe bk d t s / s) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
  let Pπ := CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)
  have hB_le0 : ∀ ν ∈ Pπ, betheFunctionalInt bk d t ν ≤ 0 := fun ν hν => by
    by_cases hdir : ν = diracMessageDist π₀
    · rw [hdir]
      simpa using (betheFunctional_dirac bk hk.P_real hk.π_pos hk.π_sum (d : ℝ)).le
    · refine (huniq ν hν fun π' hπ' hEq => hdir ?_).le
      have hπeq : π' = π₀ := Subtype.ext hπ'
      exact hπeq ▸ hEq
  let K : Set (ProbabilityMeasure (Simplex Ω)) :=
    Pπ ∩ {ν | ε / 2 ≤ (d : ℝ) * bethePinningTerm bk t ν}
  have hK_cpt : IsCompact K :=
    ((isClosed_cavityMessageDist _).inter
      (isClosed_le continuous_const
        (continuous_const.mul (continuous_bethePinningTerm bk t)))).isCompact
  have hpin_bdd : ∃ B : ℝ, 0 < B ∧ ∀ ν : ProbabilityMeasure (Simplex Ω),
      (d : ℝ) * bethePinningTerm bk t ν ≤ B := by
    let Mmax : ℝ := ∑ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re
    have hMmax_nn : 0 ≤ Mmax :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hk.M_nonneg a b
    let B₀ : ℝ := (Mmax + 1) ^ 2
    refine ⟨(d : ℝ) * B₀ + 1, by positivity, fun ν => ?_⟩
    have hpt : ∀ μ : Simplex Ω,
        ∑ a : Ω, (bk.π (t : ℂ) a).re * ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2 ≤
          B₀ := fun μ => by
      calc ∑ a : Ω, (bk.π (t : ℂ) a).re * ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2
          ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * B₀ := Finset.sum_le_sum fun a _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hk.π_nonneg a)
            have hrow_nn : 0 ≤ ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b :=
              Finset.sum_nonneg fun b _ => mul_nonneg (hk.M_nonneg a b) (μ.2.1 b)
            have hrow_le : ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b ≤ Mmax :=
              (Finset.sum_le_sum fun b _ =>
                mul_le_of_le_one_right (hk.M_nonneg a b) (simplex_coord_le_one μ b)).trans
                (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b _ => hk.M_nonneg a' b)
                  (Finset.mem_univ a))
            have habs : |(∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1| ≤ Mmax + 1 :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [sq_abs ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1),
              abs_nonneg ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1)]
        _ = B₀ := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
    have hint : bethePinningTerm bk t ν ≤ B₀ := by
      have hint_f : Integrable (fun μ : Simplex Ω =>
          ∑ a : Ω, (bk.π (t : ℂ) a).re * ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2)
          (ν : Measure (Simplex Ω)) :=
        integrable_continuous_of_compact (ν : Measure (Simplex Ω))
          (continuous_finsetSum _ fun a _ =>
            continuous_const.mul (((continuous_finsetSum _ fun b _ =>
              continuous_const.mul (continuous_simplex_coord b)).sub continuous_const).pow 2))
      have hmono := integral_mono hint_f (integrable_const B₀) hpt
      simpa [bethePinningTerm] using hmono
    have : (d : ℝ) * bethePinningTerm bk t ν ≤ (d : ℝ) * B₀ :=
      mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg d)
    linarith
  obtain ⟨B, hB_pos, hB_le⟩ := hpin_bdd
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      maxRevealedBethe bk d t s ≤ (ε / 2) * s := by
    by_cases hKe : K.Nonempty
    · obtain ⟨νK, hνKK, hνK_max⟩ := hK_cpt.exists_isMaxOn hKe
        (continuous_betheFunctionalInt bk d t).continuousOn
      have hνK_ne : νK ≠ diracMessageDist π₀ := by
        intro hEq
        have hge : ε / 2 ≤ (d : ℝ) * bethePinningTerm bk t νK := hνKK.2
        have hP0 : bethePinningTerm bk t (diracMessageDist π₀) = 0 := bethePinningTerm_dirac hk
        rw [hEq, hP0, mul_zero] at hge
        linarith
      have hmK_neg : betheFunctionalInt bk d t νK < 0 :=
        huniq νK hνKK.1 fun π' hπ' hEq =>
          hνK_ne (by rw [show π' = π₀ from Subtype.ext hπ'] at hEq; exact hEq)
      let δ : ℝ := (-betheFunctionalInt bk d t νK) / B
      refine ⟨δ, div_pos (neg_pos.mpr hmK_neg) hB_pos, fun s hs0 hsδ => ?_⟩
      obtain ⟨νs, hνs_mem, _, hmax_eq⟩ := exists_maximizer_revealedBetheFunctional hk d s
      rw [hmax_eq]
      by_cases hνsK : νs ∈ K
      · have hB1 : betheFunctionalInt bk d t νs ≤ betheFunctionalInt bk d t νK := hνK_max hνsK
        have hP1 : (d : ℝ) * s * bethePinningTerm bk t νs ≤ s * B := by
          have := mul_le_mul_of_nonneg_left (hB_le νs) hs0.le
          linarith
        have hsB : s * B < -betheFunctionalInt bk d t νK := by
          have := (lt_div_iff₀ hB_pos).mp hsδ; linarith
        have hval : revealedBetheFunctional bk d t s νs < 0 := by
          unfold revealedBetheFunctional; linarith
        linarith [mul_pos (half_pos hε) hs0]
      · have hnot : (d : ℝ) * bethePinningTerm bk t νs < ε / 2 := by
          by_contra hge; push Not at hge; exact hνsK ⟨hνs_mem, hge⟩
        have hB1 : betheFunctionalInt bk d t νs ≤ 0 := hB_le0 νs hνs_mem
        unfold revealedBetheFunctional
        have hmul : (d : ℝ) * s * bethePinningTerm bk t νs ≤ (ε / 2) * s := by
          have := mul_le_mul_of_nonneg_right hnot.le hs0.le
          linarith
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      refine ⟨1, zero_lt_one, fun s hs0 _ => ?_⟩
      obtain ⟨νs, hνs_mem, _, hmax_eq⟩ := exists_maximizer_revealedBetheFunctional hk d s
      rw [hmax_eq]
      have hnot : (d : ℝ) * bethePinningTerm bk t νs < ε / 2 := by
        by_contra hge; push Not at hge
        have : νs ∈ K := ⟨hνs_mem, hge⟩
        rw [hKe] at this; exact this
      have hB1 : betheFunctionalInt bk d t νs ≤ 0 := hB_le0 νs hνs_mem
      unfold revealedBetheFunctional
      have hmul : (d : ℝ) * s * bethePinningTerm bk t νs ≤ (ε / 2) * s := by
        have := mul_le_mul_of_nonneg_right hnot.le hs0.le; linarith
      linarith
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (maxRevealedBethe_nonneg hk d s) hs.1.le)]
  have hle : maxRevealedBethe bk d t s / s ≤ ε / 2 :=
    (div_le_iff₀ hs.1).mpr (hδ_le s hs.1 hs.2)
  linarith

end VariationalCompactness

/-! ### 2. Profile Moments and KL Lower Bound -/

section ProfileMomentsAndKL

/-- Deterministic `ℓ₁` upper bound `‖profileOf g σ - profileCenter d n j bk t‖₁ ≤ 2 + 4 d`. -/
theorem profileL1Dist_profileCenter_le {d n j : ℕ} (hn : 1 ≤ n) (hj2 : 2 * j ≤ d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (g : RegPairing d n) (σ : Fin n → Ω) :
    profileL1Dist (profileOf g σ) (profileCenter d n j bk t) ≤ 2 + 4 * (d : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2j_le : 2 * (j : ℝ) / (n : ℝ) ≤ (d : ℝ) := by rw [div_le_iff₀ hnR]; exact_mod_cast hj2
  have hP_nn : ∀ a b, 0 ≤ (bk.P (t : ℂ) a b).re := fun a b => by
    rw [hk.P_eq a b]
    exact mul_nonneg (mul_nonneg (hk.π_nonneg a) (hk.π_nonneg b)) (hk.M_nonneg a b)
  have hP_sum : ∑ a : Ω, ∑ b : Ω, (bk.P (t : ℂ) a b).re = 1 := by
    calc ∑ a : Ω, ∑ b : Ω, (bk.P (t : ℂ) a b).re
        = ∑ a : Ω, (bk.π (t : ℂ) a).re * ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by rw [hk.P_eq a b]; ring
      _ = ∑ a : Ω, (bk.π (t : ℂ) a).re := Finset.sum_congr rfl fun a _ => by
            rw [hk.M_row_sum a, mul_one]
      _ = 1 := hk.π_sum
  have hsum_ρ : ∑ a : Ω, (profileOf g σ).ρ a = 1 := by
    simp only [profileOf, profileOfInt, intProfileOf, ← Finset.sum_div, ← Nat.cast_sum]
    have h1 : ∑ a : Ω, #(Finset.univ.filter fun v : Fin n => σ v = a) = n := by
      simpa [typeCount] using sum_typeCount σ
    rw [h1, div_self hnR.ne']
  have hsum_Wu : (∑ a : Ω, ∑ b : Ω, (profileOf g σ).W a b) + ∑ a : Ω, (profileOf g σ).u a =
      (d : ℝ) := by
    have htot := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset Ω))
      fun a _ => intProfileOf_sum_eCount_add_uCount g σ a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ a : Ω, (intProfileOf g σ).vCount a = n by
        simpa [intProfileOf, typeCount] using sum_typeCount σ] at htot
    have htotR : (∑ a : Ω, ∑ b : Ω, ((intProfileOf g σ).eCount a b : ℝ)) +
        ∑ a : Ω, ((intProfileOf g σ).uCount a : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast htot
    simp only [profileOf, profileOfInt, ← Finset.sum_div, ← add_div, htotR]
    exact mul_div_cancel_right₀ (d : ℝ) hnR.ne'
  have hρ_le : ∑ a : Ω, |(profileOf g σ).ρ a - (profileCenter d n j bk t).ρ a| ≤ 2 :=
    (Finset.sum_le_sum fun a _ => by
      have h1 : 0 ≤ (profileOf g σ).ρ a := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h2 : 0 ≤ (profileCenter d n j bk t).ρ a := hk.π_nonneg a
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])).trans_eq (by
      rw [Finset.sum_add_distrib, hsum_ρ, show ∑ a : Ω, (profileCenter d n j bk t).ρ a = 1 from
        hk.π_sum]; norm_num)
  have hW_le : ∑ a : Ω, ∑ b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| ≤
      (∑ a : Ω, ∑ b : Ω, (profileOf g σ).W a b) + 2 * (j : ℝ) / (n : ℝ) :=
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      have h1 : 0 ≤ (profileOf g σ).W a b := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h2 : 0 ≤ (profileCenter d n j bk t).W a b := mul_nonneg (by positivity) (hP_nn a b)
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])).trans_eq (by
      simp_rw [Finset.sum_add_distrib, profileCenter, ← Finset.mul_sum, hP_sum, mul_one])
  have hu_le : ∑ a : Ω, |(profileOf g σ).u a - (profileCenter d n j bk t).u a| ≤
      (∑ a : Ω, (profileOf g σ).u a) + ((d : ℝ) - 2 * (j : ℝ) / (n : ℝ)) :=
    (Finset.sum_le_sum fun a _ => by
      have h1 : 0 ≤ (profileOf g σ).u a := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h2 : 0 ≤ (profileCenter d n j bk t).u a :=
        mul_nonneg (sub_nonneg.mpr h2j_le) (hk.π_nonneg a)
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])).trans_eq (by
      rw [Finset.sum_add_distrib]; simp only [profileCenter, ← Finset.mul_sum, hk.π_sum, mul_one])
  unfold profileL1Dist; linarith

/-- **Uniform profile-deviation moments (Appendix E.3, Step 2)**: for any `m ≥ 1` and `θ₀ > 0`,
`𝔼_{ℚ_{n,j}}[D^m] ≤ C_m (√(log(n + 1) / n))^m` uniformly over `θ₀ ≤ 2 j / (d n)`. -/
theorem plantedPartial_profile_moment_le {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t θ₀ : ℝ} (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ n j : ℕ, n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        ∫ y, (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)) ^ m
          ∂plantedPartialMeasure d n j bk t ≤
          C_m * (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ m := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨C, c, K, hC, hc, hK, n₁, hn₁, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t hθ₀
    hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum hk.quad_le_one hk.exists_switch
  let B : ℝ := 2 + 4 * (d : ℝ)
  have hB_pos : 0 < B := by positivity
  let A : ℝ := (K + (m : ℝ)) / c
  have hA_pos : 0 < A := by positivity
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hhalf_pos : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
      rw [← Real.exp_neg, neg_div, neg_neg] at hinv
      norm_num at hinv; exact hinv
    have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  refine ⟨(Real.sqrt A) ^ m + B ^ m * C, by positivity, max n₁ 3, le_max_right _ _,
    fun n j hn hj2 hθj => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    have h4 : Real.exp 1 ≤ (n : ℝ) + 1 := by
      have h4n : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
      exact hexp1_le4.trans h4n
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hlog_ge1
  obtain ⟨ha_pos, _, htail⟩ := hE3 n j hn_n1 hj2 hθj
  have hprob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  let μ := plantedPartialMeasure d n j bk t
  let D : RegPairing d n × (Fin n → Ω) → ℝ :=
    fun y => profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)
  have hD_nn : ∀ y, 0 ≤ D y := fun y => by
    unfold D profileL1Dist
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD_le : ∀ y, D y ≤ B := fun y => profileL1Dist_profileCenter_le hn1 hj2 hk y.1 y.2
  let r : ℝ := Real.sqrt (A * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ y, (D y) ^ m ≤ r ^ m + ({z | r < D z}.indicator (fun _ => B ^ m) y) := fun y => by
    by_cases h : r < D y
    · rw [Set.indicator_of_mem (show y ∈ {z | r < D z} from h)]
      exact le_add_of_nonneg_of_le (pow_nonneg hr_pos.le m) (pow_le_pow_left₀ (hD_nn y) (hD_le y) m)
    · rw [Set.indicator_of_notMem (show y ∉ {z | r < D z} from h), add_zero]
      exact pow_le_pow_left₀ (hD_nn y) (not_lt.mp h) m
  have hint_le : ∫ y, (D y) ^ m ∂μ ≤ r ^ m + B ^ m * μ.real {y | r < D y} := by
    have hmono := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)) hpt
    rw [integral_add (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hr_eq : r ^ m = (Real.sqrt A) ^ m * (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ m := by
    rw [← mul_pow, ← Real.sqrt_mul hA_pos.le]
  have hr_sq : r ^ 2 = A * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := Real.sq_sqrt (by positivity)
  have hexp_eq : ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * r ^ 2) =
      (((n : ℝ) + 1)⁻¹) ^ m := by
    have harg : -c * (n : ℝ) * r ^ 2 = -(K + (m : ℝ)) * Real.log ((n : ℝ) + 1) := by
      rw [hr_sq]; dsimp only [A]; field_simp [hc.ne', hn_pos.ne']
    rw [harg, mul_comm (-(K + (m : ℝ))), ← Real.rpow_def_of_pos hn1_pos,
      ← Real.rpow_add hn1_pos, show K + -(K + (m : ℝ)) = -((m : ℕ) : ℝ) by ring,
      Real.rpow_neg hn1_pos.le, Real.rpow_natCast, inv_pow]
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    have hsq : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) := by
      rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hn1_pos) hn_pos]
      have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (by positivity)]) (Real.sqrt_nonneg _)
  have htail_le : μ.real {y | r < D y} ≤
      C * (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ m := by
    have h1 := htail r hr_pos
    rw [mul_assoc, hexp_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinv_le m) hC.le)
  calc ∫ y, (D y) ^ m ∂μ
      ≤ r ^ m + B ^ m * μ.real {y | r < D y} := hint_le
    _ ≤ (Real.sqrt A) ^ m * (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ m +
          B ^ m * (C * (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ m) := by
        rw [hr_eq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_le (by positivity))
    _ = ((Real.sqrt A) ^ m + B ^ m * C) *
          (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) ^ m := by ring

/-- **KL lower bound for planted free energy (Appendix E.3, Step 4)**:
`log a_{n,j} ≤ 𝔼_{ℚ_{n,j}}[log 𝒵_G]`. -/
theorem kl_planted_log_partialPartitionFn_ge {d n j : ℕ} (hj : 2 * j ≤ d * n)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (ha : 0 < partialFirstMoment d n j bk t) :
    Real.log (partialFirstMoment d n j bk t) ≤
      ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedPartialMeasure d n j bk t := by
  have hcm_prob : IsProbabilityMeasure (cmPartialMeasure d n j) :=
    isProbabilityMeasure_cmPartialMeasure hj
  have hq_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  let a := partialFirstMoment d n j bk t
  let w (g : RegPairing d n) : ℝ := (cmPartialMeasure d n j).real {g}
  let Z (g : RegPairing d n) : ℝ := partialPartitionFn bk g t
  have hZ_pos : ∀ g, 0 < Z g := fun g => hk.partialPartitionFn_pos g
  have hw_nn : ∀ g, 0 ≤ w g := fun _ => measureReal_nonneg
  have hw_sum : ∑ g : RegPairing d n, w g = 1 := by simp [w]
  have ha_eq : ∑ g : RegPairing d n, w g * Z g = a := by
    dsimp only [a, partialFirstMoment]
    rw [integral_fintype Integrable.of_finite]; rfl
  have hint_eq : ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedPartialMeasure d n j bk t =
      ∑ g : RegPairing d n, (w g * Z g / a) * Real.log (Z g) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [smul_eq_mul, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha,
      ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    rfl
  rw [hint_eq]
  have hsum_q : ∑ g : RegPairing d n, w g * Z g / a = 1 := by
    rw [← Finset.sum_div, ha_eq, div_self ha.ne']
  have hpt : ∀ g : RegPairing d n, w g * Z g / a - w g ≤
      (w g * Z g / a) * Real.log (Z g) - (w g * Z g / a) * Real.log a := fun g => by
    by_cases hwg : w g = 0
    · simp [hwg]
    · have hwg_pos : 0 < w g := lt_of_le_of_ne (hw_nn g) (Ne.symm hwg)
      have hgibbs := gibbs_ineq_pointwise (z := w g * Z g / a) (w := w g)
        (div_nonneg (mul_nonneg (hw_nn g) (hZ_pos g).le) ha.le) (hw_nn g) (fun h => by simp [h])
      have hlog : Real.log (w g * Z g / a) - Real.log (w g) = Real.log (Z g) - Real.log a := by
        rw [Real.log_div (mul_ne_zero hwg_pos.ne' (hZ_pos g).ne') ha.ne',
          Real.log_mul hwg_pos.ne' (hZ_pos g).ne']
        ring
      linarith [show (w g * Z g / a) * Real.log (w g * Z g / a) -
          (w g * Z g / a) * Real.log (w g) =
          (w g * Z g / a) * Real.log (Z g) - (w g * Z g / a) * Real.log a by
        rw [← mul_sub, hlog, mul_sub]]
  have htot := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hpt g
  rw [Finset.sum_sub_distrib, hsum_q, hw_sum, sub_self, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum_q, one_mul] at htot
  linarith

end ProfileMomentsAndKL

end Papers.arxiv_2610_40510
