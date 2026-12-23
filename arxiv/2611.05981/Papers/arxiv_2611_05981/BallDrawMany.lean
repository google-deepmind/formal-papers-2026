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

public import Papers.arxiv_2611_05981.BallDrawProduct

/-!
# Repeated draws as an integral over a finite product
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Filter

variable {X Y : Type} [MeasurableSpace X] {C : ℝ}

theorem integrable_bdd {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hm : Measurable g) (hg : Bdd C g) : Integrable g μ :=
  .of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun x ↦
    by simpa only [Real.norm_eq_abs] using hg x)

/-- A bounded test of a list of independent observations. -/
theorem many_integral (μ : Measure X) [IsProbabilityMeasure μ] {q : X → Y} (hq : Recorded q)
    {p : Draw Y} (hp : Contracts p)
    (he : ∀ f, Bdd C f → p f = ∫ x, f (q x) ∂μ)
    (n : ℕ) {g : List Y → ℝ} (hg : Bdd C g) :
    many p n g = ∫ x, g (List.ofFn fun i ↦ q (x i)) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  induction n generalizing g with
  | zero => simp [many]
  | succ n ih =>
    rw [many, he _ (fun _ ↦ many_contracts hp n fun _ ↦ hg _)]
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    rw [← h.integral_comp', integral_prod _]
    swap
    · exact integrable_bdd ((hq.list (n + 1) g).comp h.measurable) (fun _ ↦ hg _)
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      List.ofFn_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact ih (g := fun t ↦ g (q x :: t)) fun _ ↦ hg _

end

end

end Papers.arxiv_2611_05981.BallLimit
