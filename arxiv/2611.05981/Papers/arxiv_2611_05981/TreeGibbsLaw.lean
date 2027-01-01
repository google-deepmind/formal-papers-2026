module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/


public import Papers.arxiv_2611_05981.TreeGibbsStep
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The random pair of Definition 6.1

The tree is the ordinary Poisson tree of Definition 2.3, the boundary weights are independent
with law `P`, and the boundary values are drawn from the resulting Gibbs measure. We prove that
the law of the pair for fixed tree and weights is measurable in the tree and the weights.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak MeasureTheory Measure ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ} {ω : Marked d} {p : Node d → BitProb} {r : ℕ}

theorem given_sum (h : partition ω p r ≠ 0) :
    (pairGiven ω p r : Measure Observation) = ∑ T ∈ whole ω r,
      ENNReal.ofReal (dens ω p r T / total ω p r (whole ω r)) • dirac (look ω p r T) := by
  change ∑ σ, ENNReal.ofReal ((gibbs ω p r).wt σ) • dirac (observe ω p r σ) = _
  rw [sum_spins]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [gibbs_wt h, gibbsWeight_spins, partition_total, observe_look h]

theorem pr_null {A : Type} [Fintype A] (μ : CoreLaw.Dist A) {Q : A → Prop}
    (h : ∀ a, Q a → μ.wt a = 0) : μ.pr Q = 0 := by
  classical
  exact sum_eq_zero fun a ha ↦ h a (mem_filter.mp ha).2

/-- The pair of zeros. -/
@[expose] def zeroPair : Observation := (⟨0, by simp⟩, ⟨0, by simp⟩)

theorem gibbs_zero (h : partition ω p r = 0) (Q : Spins ω r → Prop) :
    (gibbs ω p r).pr (fun σ ↦ σ (root ω r) = true ∧ Q σ) = 0 := by
  classical
  refine pr_null _ fun σ hσ ↦ ?_
  rw [gibbs, dite_eq_left h]
  refine ite_eq_right ?_
  rintro rfl
  exact Bool.false_ne_true hσ.1

theorem marginal_zero (h : partition ω p r = 0) : marginal ω p r = 0 := by
  have h1 := gibbs_zero h fun _ ↦ True
  simp only [and_true] at h1
  exact h1

theorem given_zero (h : partition ω p r = 0) :
    (pairGiven ω p r : Measure Observation) = dirac zeroPair := by
  classical
  have ho (σ : Spins ω r) : observe ω p r σ = zeroPair := by
    refine Prod.ext (Subtype.ext (marginal_zero h)) (Subtype.ext ?_)
    change conditional ω p r σ = 0
    rw [conditional, gibbs_zero h, zero_div]
  have hw (σ : Spins ω r) : (gibbs ω p r).wt σ = if σ = fun _ ↦ false then 1 else 0 := by
    rw [gibbs, dite_eq_left h]
  change ∑ σ, ENNReal.ofReal ((gibbs ω p r).wt σ) • dirac (observe ω p r σ) = _
  simp only [ho, hw]
  rw [sum_eq_single (fun _ ↦ false) (fun σ _ hσ ↦ by simp [hσ]) (by simp)]
  simp

section Measurable

theorem measurable_finset {Ω I A : Type} [MeasurableSpace Ω] [Countable I] [MeasurableSpace A]
    {g : Ω → Finset I} (hg : ∀ i, MeasurableSet {ω | i ∈ g ω}) {F : Finset I → Ω → A}
    (hF : ∀ B, Measurable (F B)) : Measurable fun ω ↦ F (g ω) ω := by
  let : MeasurableSpace (Finset I) := ⊤
  have hm : Measurable g := by
    refine measurable_to_countable' fun B ↦ ?_
    have he : g ⁻¹' {B} = ⋂ i, {ω | i ∈ g ω ↔ i ∈ B} := by
      ext ω
      simp [Finset.ext_iff]
    rw [he]
    refine MeasurableSet.iInter fun i ↦ ?_
    by_cases h : i ∈ B
    · simpa [h] using hg i
    · have hc : {ω | i ∈ g ω ↔ i ∈ B} = {ω | i ∈ g ω}ᶜ := by
        ext ω
        simp [h]
      exact hc ▸ (hg i).compl
  exact (measurable_from_prod_countable_right (f := fun x : Finset I × Ω ↦ F x.1 x.2) hF).comp
    (hm.prodMk measurable_id)

/-- A tree together with a weight at each potential address. -/
abbrev Weighted (d : ℕ) := Marked d × (Node d → BitProb)

theorem generation_measurable (r : ℕ) (v : Node d) :
    MeasurableSet {s : Weighted d | v ∈ generation s.1 r} := by
  induction r generalizing v with
  | zero => simp only [generation]; exact MeasurableSet.const _
  | succ r ih =>
    rcases v with _ | ⟨⟨j, i⟩, v⟩
    · simp only [generation_nil]
      exact MeasurableSet.const _
    · simp only [mem_generation]
      have hc : Measurable fun s : Weighted d ↦ (s.1 v).1 := by fun_prop
      exact (ih v).inter (measurableSet_lt measurable_const hc)

theorem ball_measurable (r : ℕ) (v : Node d) :
    MeasurableSet {s : Weighted d | v ∈ ball s.1 r} := by
  simp only [mem_ball]
  exact (generation_measurable _ v).inter (MeasurableSet.const _)

theorem clauses_measurable (r : ℕ) (c : Node d × ℕ) :
    MeasurableSet {s : Weighted d | c ∈ clauses s.1 r} := by
  obtain ⟨v, j⟩ := c
  simp only [mem_clauses]
  have hc : Measurable fun s : Weighted d ↦ (s.1 v).1 := by fun_prop
  exact (ball_measurable r v).inter
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const hc))

theorem good_measurable (r : ℕ) (T : Finset (Node d)) :
    MeasurableSet {s : Weighted d | Good s.1 r T} := by
  have he : {s : Weighted d | Good s.1 r T} = ⋂ v, ⋂ j, ({s | (v, j) ∈ clauses s.1 r}ᶜ ∪
      ⋃ i, {s | decide (scope v j i ∈ T) = (s.1 v).2 j i}) := by
    ext s
    simp only [Good, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iUnion, imp_iff_not_or]
  rw [he]
  refine .iInter fun v ↦ .iInter fun j ↦ (clauses_measurable r _).compl.union (.iUnion fun i ↦ ?_)
  have hc : Measurable fun s : Weighted d ↦ (s.1 v).2 j i := by fun_prop
  exact measurableSet_eq_fun measurable_const hc

theorem signed_measurable (b : Bool) : Measurable fun q : BitProb ↦ signed q b := by
  cases b
  · exact measurable_subtype_coe.const_sub 1
  · simpa [signed] using measurable_subtype_coe

theorem dens_measurable (r : ℕ) (T : Finset (Node d)) :
    Measurable fun s : Weighted d ↦ dens s.1 s.2 r T := by
  classical
  refine .mul (.ite (good_measurable r T) measurable_const measurable_const) ?_
  refine measurable_finset (g := fun s : Weighted d ↦ generation s.1 r)
    (F := fun B s ↦ ∏ u ∈ B, signed (s.2 u) (decide (u ∈ T))) (generation_measurable r)
    fun B ↦ Finset.measurable_prod _ fun u _ ↦ (signed_measurable _).comp (by fun_prop)

theorem sum_measurable (r : ℕ) {Q : Weighted d → Finset (Node d) → Prop}
    [∀ s, DecidablePred (Q s)] (hQ : ∀ T, MeasurableSet {s | Q s T}) :
    Measurable fun s : Weighted d ↦ ∑ T ∈ whole s.1 r with Q s T, dens s.1 s.2 r T := by
  simp only [sum_filter]
  exact measurable_finset (g := fun s : Weighted d ↦ ball s.1 r)
    (F := fun B s ↦ ∑ T ∈ B.powerset, if Q s T then dens s.1 s.2 r T else 0) (ball_measurable r)
    fun B ↦ Finset.measurable_sum _ fun T _ ↦ .ite (hQ T) (dens_measurable r T) measurable_const

theorem total_measurable (r : ℕ) :
    Measurable fun s : Weighted d ↦ total s.1 s.2 r (whole s.1 r) := by
  simpa [total] using sum_measurable (d := d) r (Q := fun _ _ ↦ True) fun _ ↦ .const _

theorem edge_measurable (r : ℕ) (T U : Finset (Node d)) :
    MeasurableSet {s : Weighted d | edge s.1 r U = edge s.1 r T} := by
  simp only [edge_eq]
  have he : {s : Weighted d | ∀ u ∈ generation s.1 r, u ∈ U ↔ u ∈ T} =
      ⋂ u, ({s | u ∈ generation s.1 r}ᶜ ∪ {_s | u ∈ U ↔ u ∈ T}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      imp_iff_not_or]
  rw [he]
  exact .iInter fun u ↦ (generation_measurable r u).compl.union (.const _)

theorem quot_measurable (r : ℕ) :
    Measurable fun s : Weighted d ↦ quot s.1 s.2 r (whole s.1 r) := by
  have h : Measurable fun s : Weighted d ↦ ∑ T ∈ whole s.1 r with [] ∈ T, dens s.1 s.2 r T :=
    sum_measurable r (Q := fun _ T ↦ [] ∈ T) fun _ ↦ .const _
  exact h.div (total_measurable r)

theorem look_measurable (r : ℕ) (T : Finset (Node d)) :
    Measurable fun s : Weighted d ↦ look s.1 s.2 r T := by
  refine .prodMk (.subtype_mk (quot_measurable r)) (.subtype_mk (.div ?_ ?_))
  · simp only [fiber, filter_filter]
    exact sum_measurable r fun U ↦ (edge_measurable r T U).inter (.const _)
  · exact sum_measurable r fun U ↦ edge_measurable r T U

theorem given_measurable (d r : ℕ) :
    Measurable fun s : Weighted d ↦ (pairGiven s.1 s.2 r : Measure Observation) := by
  classical
  have he : (fun s : Weighted d ↦ (pairGiven s.1 s.2 r : Measure Observation)) = fun s ↦
      if total s.1 s.2 r (whole s.1 r) = 0 then dirac zeroPair else ∑ T ∈ whole s.1 r,
        ENNReal.ofReal (dens s.1 s.2 r T / total s.1 s.2 r (whole s.1 r)) •
          dirac (look s.1 s.2 r T) := by
    funext s
    split
    · next h => exact given_zero ((partition_total _ _ _).trans h)
    · next h => exact given_sum fun h' ↦ h ((partition_total _ _ _).symm.trans h')
  rw [he]
  refine .ite (measurableSet_eq_fun (total_measurable r) measurable_const) measurable_const ?_
  refine measurable_finset (g := fun s : Weighted d ↦ ball s.1 r)
    (F := fun B s ↦ ∑ T ∈ B.powerset, ENNReal.ofReal
      (dens s.1 s.2 r T / total s.1 s.2 r (whole s.1 r)) • dirac (look s.1 s.2 r T))
    (ball_measurable r) fun B ↦ Finset.measurable_sum _ fun T _ ↦ ?_
  refine measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  exact (((dens_measurable r T).div (total_measurable r)).ennreal_ofReal).mul
    ((measurable_coe hA).comp (measurable_dirac.comp (look_measurable r T)))

end Measurable

/-- The ordinary Poisson tree with independent weights of law `P`. The Gibbs measure at depth
`r` only reads the weights at the vertices of depth `r`. -/
@[expose] def experiment (d : ℕ) (D : ℝ≥0) (P : ProbabilityMeasure BitProb) :
    Measure (Weighted d) :=
  (ordinary d D).prod (infinitePi fun _ : Node d ↦ (P : Measure BitProb))

instance (d : ℕ) (D : ℝ≥0) (P : ProbabilityMeasure BitProb) :
    IsProbabilityMeasure (experiment d D P) := by
  unfold experiment
  infer_instance

/-- The law of `(p_{r,P}, Q_{r,P})` in Definition 6.1. Sample the tree and the weights, draw an
assignment from the Gibbs measure, and record the root marginal together with the conditional
root probability given the boundary values. -/
@[expose] def gibbsPair (d : ℕ) (D : ℝ≥0) (P : ProbabilityMeasure BitProb) (r : ℕ) :
    ProbabilityMeasure Observation :=
  ⟨(experiment d D P).bind fun s ↦ (pairGiven s.1 s.2 r : Measure Observation),
    isProbabilityMeasure_bind (given_measurable d r).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)⟩

/-- The root marginal as a function of the tree and the weights. -/
@[expose] def rootMarginal {d : ℕ} (r : ℕ) (s : Weighted d) : BitProb :=
  ⟨marginal s.1 s.2 r, marginal_mem s.1 s.2 r⟩

theorem root_measurable (d r : ℕ) : Measurable (rootMarginal (d := d) r) := by
  classical
  refine .subtype_mk ?_
  have he : (fun s : Weighted d ↦ marginal s.1 s.2 r) = fun s ↦
      if total s.1 s.2 r (whole s.1 r) = 0 then 0 else quot s.1 s.2 r (whole s.1 r) := by
    funext s
    split
    · next h => exact marginal_zero ((partition_total _ _ _).trans h)
    · next h => exact marginal_quot fun h' ↦ h ((partition_total _ _ _).symm.trans h')
  rw [he]
  exact .ite (measurableSet_eq_fun (total_measurable r) measurable_const) measurable_const
    (quot_measurable r)

/-- The first coordinate of the pair is the root marginal of the random weighted tree. -/
theorem first_gibbs (d : ℕ) (D : ℝ≥0) (P : ProbabilityMeasure BitProb) (r : ℕ) :
    (firstLaw (gibbsPair d D P r) : Measure BitProb) =
      (experiment d D P).map (rootMarginal r) := by
  ext A hA
  change ((experiment d D P).bind fun s ↦ (pairGiven s.1 s.2 r : Measure Observation)).map
    Prod.fst A = _
  rw [map_apply measurable_fst hA, bind_apply (measurable_fst hA)
    (given_measurable d r).aemeasurable, map_apply (root_measurable d r) hA,
    ← lintegral_indicator_one (root_measurable d r hA)]
  refine lintegral_congr fun s ↦ ?_
  change (∑ σ, ENNReal.ofReal ((gibbs s.1 s.2 r).wt σ) • dirac (observe s.1 s.2 r σ))
    (Prod.fst ⁻¹' A) = _
  have hd (σ : Spins s.1 r) : (dirac (observe s.1 s.2 r σ) : Measure Observation)
      (Prod.fst ⁻¹' A) = (rootMarginal r ⁻¹' A).indicator 1 s := by
    rw [dirac_apply' _ (measurable_fst hA)]
    rfl
  simp only [sum_apply, smul_apply, hd, smul_eq_mul]
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ (gibbs s.1 s.2 r).pos σ,
    (gibbs s.1 s.2 r).total, ENNReal.ofReal_one, one_mul]

end

end

end Papers.arxiv_2611_05981.TreeGibbs
