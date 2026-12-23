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

public import Papers.arxiv_2611_05981.BallDrawLabels
public import Papers.arxiv_2611_05981.BallDrawMany

/-!
# Averaging a test on a root and its subtrees

First fix the number of clauses incident to the root, so the vector of subtrees
has a fixed length. Average the test of this vector before averaging the root labels.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory TreeUpdate Pinning GraphLaw Ordinary Filter
open scoped NNReal

variable {M : Type} {d N : ℕ} {C : ℝ} [MeasurableSpace M] [MeasurableSingletonClass M]
  [Finite M] [Nonempty M] {P : Policy d} {f : M → Signs d}

/-- Independent fair spins and a marked Poisson tree. -/
@[expose] def drawLaw (d : ℕ) (M : Type) [MeasurableSpace M] (D : ℝ≥0) : Measure (Labelled d M) :=
  (infinitePi (fun _ : PoissonTree.Node d ↦ uniformOn (Set.univ : Set Bool))).prod
    (PoissonTree.law d M D)

instance prob_drawLaw (D : ℝ≥0) : IsProbabilityMeasure (drawLaw d M D) := by
  unfold drawLaw
  infer_instance

/-- A root label consists of a spin, a degree and a sequence of marks. -/
abbrev RootLabel (M : Type) := Bool × ℕ × (ℕ → M)

/-- The degree selects the length of the initial segment of the mark sequence. -/
@[expose] def rootLaw (M : Type) [MeasurableSpace M] (D : ℝ≥0) : Measure (RootLabel M) :=
  (uniformOn (Set.univ : Set Bool)).prod ((poissonMeasure D).prod
    (infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M)))

instance prob_rootLaw (D : ℝ≥0) : IsProbabilityMeasure (rootLaw M D) := by
  unfold rootLaw
  infer_instance

theorem root_integral (hf : Represents P f) (D : ℝ≥0) (K : Bool → (Fin N → Signs d) → ℝ)
    (hK : ∀ b, Bdd C (K b)) :
    ∫ z, ({N} : Set ℕ).indicator 1 z.2.1 * K z.1 (fun i ↦ f (z.2.2 i.val)) ∂rootLaw M D =
      pois D N * labels P N K := by
  let F (z : RootLabel M) :=
    ({N} : Set ℕ).indicator 1 z.2.1 * K z.1 (fun i ↦ f (z.2.2 i.val))
  have hm : Measurable F := by
    have hm : Measurable (fun z : RootLabel M ↦ (z.1, fun i : Fin N ↦ f (z.2.2 i.val))) := by
      have hf := measurable_of_finite f
      fun_prop
    exact ((measurable_one.indicator (measurableSet_singleton N)).comp
      (measurable_fst.comp measurable_snd)).mul
      ((measurable_of_finite (Function.uncurry K)).comp hm)
  have hi : Integrable F (rootLaw M D) := by
    refine integrable_bdd hm (C := C) fun z ↦ ?_
    have hk := hK z.1 (fun i ↦ f (z.2.2 i.val))
    simp only [F, Set.indicator_apply, Pi.one_apply]
    split
    · rwa [one_mul]
    rw [zero_mul, abs_zero]
    exact (abs_nonneg _).trans hk
  change ∫ z, F z ∂rootLaw M D = _
  rw [rootLaw] at hi ⊢
  rw [integral_prod F hi, labels, ← fair_integral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  exact (integral_prod_mul (μ := poissonMeasure D)
    (ν := infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M))
    (({N} : Set ℕ).indicator 1) (fun x ↦ K b (fun i ↦ f (x i.val)))).trans (by
      rw [marks_integral hf, integral_indicator_one (measurableSet_singleton _),
        poissonMeasure_real_singleton, pois])

/-- Split a sample into its root label and `N * d` child samples. -/
@[expose] def atStar (N : ℕ) (x : Labelled d M) :
    RootLabel M × (Fin (N * d) → Labelled d M) :=
  ((x.1 [], x.2 []), fun i ↦ (shift (child i) x.1, shift (child i) x.2))

omit [MeasurableSingletonClass M] in
theorem atStar_law (D : ℝ≥0) :
    MeasurePreserving (atStar (d := d) N) (drawLaw d M D)
      ((rootLaw M D).prod (Measure.pi fun _ ↦ drawLaw d M D)) :=
  split_both (uniformOn (Set.univ : Set Bool)) ((poissonMeasure D).prod
    (infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set M)))

theorem star_integral (hf : Represents P f) (D : ℝ≥0)
    (L : Bool → (Fin N → Signs d) → (Fin (N * d) → Labelled d M) → ℝ)
    (hm : ∀ b s, Measurable (L b s)) (hL : ∀ b s, Bdd C (L b s)) :
    ∫ x, ({N} : Set ℕ).indicator 1 (x.2 []).1 *
        L (x.1 []) (fun i ↦ f ((x.2 []).2 i.val)) (atStar N x).2 ∂drawLaw d M D =
      pois D N * labels P N fun b s ↦
        ∫ t, L b s t ∂(Measure.pi fun _ ↦ drawLaw d M D) := by
  let μ := Measure.pi fun _ : Fin (N * d) ↦ drawLaw d M D
  let F (z : RootLabel M × (Fin (N * d) → Labelled d M)) :=
    ({N} : Set ℕ).indicator 1 z.1.2.1 * L z.1.1 (fun i ↦ f (z.1.2.2 i.val)) z.2
  have hF : Measurable F := by
    have hj : Measurable (fun y : (Bool × (Fin N → Signs d)) × (Fin (N * d) → Labelled d M) ↦
        L y.1.1 y.1.2 y.2) := measurable_from_prod_countable_right fun y ↦ hm y.1 y.2
    have hk : Measurable (fun z : RootLabel M × (Fin (N * d) → Labelled d M) ↦
        ((z.1.1, fun i : Fin N ↦ f (z.1.2.2 i.val)), z.2)) := by
      have hf := measurable_of_finite f
      fun_prop
    exact ((measurable_one.indicator (measurableSet_singleton N)).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul (hj.comp hk)
  have hi : Integrable F ((rootLaw M D).prod μ) := by
    refine integrable_bdd hF (C := C) fun z ↦ ?_
    have hl := hL z.1.1 (fun i ↦ f (z.1.2.2 i.val)) z.2
    simp only [F, Set.indicator_apply, Pi.one_apply]
    split
    · rwa [one_mul]
    rw [zero_mul, abs_zero]
    exact (abs_nonneg _).trans hl
  have hs := atStar_law (d := d) (N := N) (M := M) D
  refine (integral_map hs.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans ?_
  rw [hs.map_eq, integral_prod F hi]
  have hb (b : Bool) (s : Fin N → Signs d) :
      |∫ t, L b s t ∂μ| ≤ C :=
    Weak.mean_abs ⟨μ, inferInstance⟩ (hL b s)
  rw [← root_integral hf D (fun b s ↦ ∫ t, L b s t ∂μ) hb]
  exact integral_congr_ae (Eventually.of_forall fun z ↦
    integral_const_mul (μ := μ) (({N} : Set ℕ).indicator 1 z.2.1)
      (L z.1 (fun i ↦ f (z.2.2 i.val))))

end

end

end Papers.arxiv_2611_05981.BallLimit
