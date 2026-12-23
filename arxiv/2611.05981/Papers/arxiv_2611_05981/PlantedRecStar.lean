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

public import Papers.arxiv_2611_05981.PlantedRecScore

/-!
# A product of independent signed rows as a clause operator power
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Ordinary TreeUpdate

variable {d N : ℕ} {f : Score} {C : ℝ}

/-- Root weights given child marginals already expressed as falsification probabilities. -/
@[expose] def star (b : Fin N → Bool) (x : Fin N → Fin d → BitProb) : ℝ × ℝ :=
  (∏ j, if b j then 1 else 1 - (product (x j) : ℝ),
   ∏ j, if b j then 1 - (product (x j) : ℝ) else 1)

theorem star_cons (b : Fin N → Bool) (x : Fin N → Fin d → BitProb) (c : Bool)
    (y : Fin d → BitProb) :
    star (Fin.cons c b) (Fin.cons y x) = drop c (star b x) (product y) := by
  cases c <;> simp [star, Fin.prod_univ_succ, drop]

theorem star_box (b : Fin N → Bool) (x : Fin N → Fin d → BitProb) : Box (star b x) := by
  induction N with
  | zero => simpa [star] using unit_box
  | succ N ih =>
    rw [← Fin.cons_self_tail b, ← Fin.cons_self_tail x, star_cons]
    exact (ih _ _).drop_mem _ _

theorem star_continuous (b : Fin N → Bool) : Continuous (star (d := d) b) := by
  have h (i : Fin N) :
      Continuous (fun x : Fin N → Fin d → BitProb ↦ 1 - (product (x i) : ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp
      ((product_continuous d).comp (continuous_apply i)))
  unfold star
  apply Continuous.prodMk <;> apply continuous_finsetProd <;> intro i _
  · cases he : b i
    · exact h i
    exact continuous_const
  cases he : b i
  · exact continuous_const
  exact h i

theorem mean_tail (μ : ProbabilityMeasure BitProb) (b : Fin N → Bool) (c : Bool)
    (hf : Good f C) :
    mean (replicas (Fin (N + 1)) (replicas (Fin d) (sym μ)))
      (fun x ↦ f (star (Fin.cons c b) x)) =
    mean (replicas (Fin N) (replicas (Fin d) (sym μ))) (fun x ↦
      mean (riskLaw μ d) (fun q ↦ f (drop c (star b x) q))) := by
  let ν := replicas (Fin d) (sym μ)
  have hm : Measurable (fun z : (Fin d → BitProb) × (Fin N → Fin d → BitProb) ↦
      f (drop c (star b z.2) (product z.1))) :=
    hf.meas.comp ((drop_continuous c).comp
      (((star_continuous b).comp continuous_snd).prodMk
        ((product_continuous d).comp continuous_fst))).measurable
  refine (mean_cons ν (hf.meas.comp (star_continuous (Fin.cons c b)).measurable)
    (fun x ↦ hf.bound _ (star_box _ x))).trans ?_
  simp only [Function.comp_apply, star_cons]
  refine (integral_integral_swap (f := fun y x ↦ f (drop c (star b x) (product y)))
    (int_of_bound _ hm fun _ ↦ hf.bound _ ((star_box _ _).drop_mem _ _))).trans ?_
  refine congrArg (mean _) (funext fun x ↦ ?_)
  exact (mean_risk μ d (g := fun q ↦ f (drop c (star b x) q)) (hf.meas.comp
    ((drop_continuous c).comp (continuous_const.prodMk continuous_id)).measurable)).symm

theorem mean_move (σ : ProbabilityMeasure BitProb) (hf : Good f C)
    {w : ℝ × ℝ} (hw : Box w) :
    (mean σ (fun q ↦ f (drop true w q)) + mean σ (fun q ↦ f (drop false w q))) / 2 =
    clause σ f w := by
  have hi (b : Bool) :
      Integrable (fun q ↦ f (drop b w q)) (σ : Measure BitProb) :=
    int_of_bound _ (hf.meas.comp
      ((drop_continuous b).comp (continuous_const.prodMk continuous_id)).measurable)
        fun q ↦ hf.bound _ (hw.drop_mem _ _)
  unfold clause mean move
  rw [add_comm, integral_div, ← integral_add (hi false) (hi true)]
  rfl

theorem mean_star (μ : ProbabilityMeasure BitProb) (d N : ℕ) (hf : Good f C) :
    E (iid fair N) (fun b ↦ mean (replicas (Fin N) (replicas (Fin d) (sym μ)))
      (fun x ↦ f (star b x))) = (clause (riskLaw μ d))^[N] f (1, 1) := by
  induction N generalizing f with
  | zero => simp [star, mean_const, E_const]
  | succ N ih =>
    rw [E_iid_cons, E_pair, E_comm, Function.iterate_succ_apply, ← ih (hf.clause_good _)]
    refine E_congr fun b _ ↦ ?_
    rw [E_fair, mean_tail μ b true hf, mean_tail μ b false hf]
    let ρ := replicas (Fin N) (replicas (Fin d) (sym μ))
    have hi (c : Bool) : Integrable (fun x ↦ mean (riskLaw μ d)
        (fun q ↦ f (drop c (star b x) q))) (ρ : Measure (Fin N → Fin d → BitProb)) := by
      refine int_of_bound _ ?_ (fun x ↦ mean_abs _ fun q ↦ hf.bound _ ((star_box _ x).drop_mem _ _))
      refine (StronglyMeasurable.integral_prod_right
        (f := fun x q ↦ f (drop c (star b x) q)) ?_).measurable
      exact (hf.meas.comp ((drop_continuous c).comp
        (((star_continuous b).comp continuous_fst).prodMk
          continuous_snd)).measurable).stronglyMeasurable
    unfold mean at hi ⊢
    rw [← integral_add (hi true) (hi false), ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mean_move _ hf (star_box _ x))

end

end

end Papers.arxiv_2611_05981.PlantedRec
