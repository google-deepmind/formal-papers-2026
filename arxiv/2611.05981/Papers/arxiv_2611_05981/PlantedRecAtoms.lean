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

public import Papers.arxiv_2611_05981.PlantedRecBranch

/-!
# Point probabilities for finite-depth tree transcripts
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Ordinary TreeUpdate Comparison

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Mass of an individual transcript. -/
@[expose] def atom (μ : ProbabilityMeasure A) (a : A) := (μ : Measure A).real {a}

theorem atom_eq (μ : ProbabilityMeasure A) (a : A) :
    atom μ a = mean μ (({a} : Set A).indicator 1) :=
  (integral_indicator_one (measurableSet_singleton a)).symm

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem hit_bound (a b : A) : |(({a} : Set A).indicator (1 : A → ℝ)) b| ≤ 1 := by
  classical
  by_cases h : b = a <;> simp [Set.indicator, h]

theorem atom_pack [Fintype A] (p : CoreLaw.Dist A) (a : A) : atom (pack p id) a = p.wt a := by
  classical
  rw [atom_eq, mean_pack, E]
  simp [Set.indicator]

omit [MeasurableSingletonClass A] in
theorem atom_replicas (μ : ProbabilityMeasure A) {n : ℕ} (x : Fin n → A) :
    atom (replicas (Fin n) μ) x = ∏ i, atom μ (x i) := by
  change ((Measure.pi (fun _ : Fin n ↦ (μ : Measure A))) {x}).toReal = _
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

omit [MeasurableSingletonClass A] in
theorem atom_star (μ : ProbabilityMeasure A) {d N : ℕ} (z : Star A d N) :
    atom (starLaw μ d N) z =
      (∏ i, atom μ (z.1 i)) * (iid (literals d) N).wt z.2 := by
  let p := iid (literals d) N
  let σ := replicas (Fin (N * d)) μ
  let τ := pack p id
  change ((σ : Measure (Fin (N * d) → A)).prod (τ : Measure (Fin N → Signs d))).real {z} = _
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  exact congrArg₂ (· * ·) (atom_replicas μ z.1) (atom_pack p z.2)

namespace Pinned

variable (T : Pinned) (μ : ProbabilityMeasure T.Sample) {d N : ℕ} {L : ℝ}

/-- Record a star as an observation at the next depth. -/
@[expose] def grow (z : Star T.Sample d N) : (layer T d).Sample := ⟨N, z⟩

theorem atom_lift (hl : 0 ≤ L) (z : Star T.Sample d N) :
    atom (T.liftLaw μ d hl) (T.grow z) = pois (rate d L) N *
      (Weak.likelihood L (T.summarize z) * ((∏ i, atom μ (z.1 i)) *
        (iid (literals d) N).wt z.2)) := by
  classical
  let t : (layer T d).Sample := T.grow z
  refine (atom_eq (T.liftLaw μ d hl) t).trans ?_
  rw [liftLaw,
    WeightedSample.mean_mix _ _ _ (measurable_of_countable _) (hit_bound t), tsum_eq_single N]
  · have he (u : Star T.Sample d N) :
        Weak.likelihood L (T.summarize u) *
          ({t} : Set (layer T d).Sample).indicator (1 : (layer T d).Sample → ℝ) (T.grow u) =
        Weak.likelihood L (T.summarize z) * ({z} : Set (Star T.Sample d N)).indicator 1 u := by
      by_cases h : u = z
      · subst u
        simp [t]
      have hn : T.grow u ∉ ({t} : Set (layer T d).Sample) :=
        fun he ↦ h (eq_of_heq (Sigma.mk.inj he).2)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem (show u ∉ ({z} : Set _) from h),
        mul_zero, mul_zero]
    rw [← atom_star μ z, atom_eq, ← mean_scale _ (Weak.likelihood L (T.summarize z))]
    exact congrArg (pois (rate d L) N * ·) (congrArg (mean (starLaw μ d N)) (funext he))
  intro n hn
  have he (u : Star T.Sample d n) :
      Weak.likelihood L (T.summarize u) *
        ({t} : Set (layer T d).Sample).indicator (1 : (layer T d).Sample → ℝ) (T.grow u) = 0 := by
    have hx : T.grow u ∉ ({t} : Set (layer T d).Sample) :=
      fun h ↦ hn (Sigma.mk.inj h).1
    rw [Set.indicator_of_notMem hx, mul_zero]
  refine (congrArg (pois (rate d L) n * ·)
    (congrArg (mean (starLaw μ d n)) (funext he))).trans ?_
  rw [mean_const, mul_zero]

end Pinned

end

end

end Papers.arxiv_2611_05981.PlantedRec
