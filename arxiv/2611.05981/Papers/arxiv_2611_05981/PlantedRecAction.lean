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

public import Papers.arxiv_2611_05981.PlantedRecStar

/-!
# Poissonized action of the planted update
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open TreeUpdate Ordinary Comparison

variable {d N : ℕ} {ψ : BitProb → ℝ} {C : ℝ}

theorem star_weights (b : Fin N → Bool) (a : Fin (N * d) → Bool)
    (x : Fin (N * d) → BitProb) :
    let q := rows N d ℝ (Subtype.val ∘ x)
    let s := fun j ↦ (b j, rows N d Bool a j)
    star b (rows N d BitProb (fun i ↦ literal (a i) (x i))) =
      (weight false q s, weight true q s) := by
  intro q s
  unfold star weight
  apply Prod.ext <;> dsimp only
  · apply Finset.prod_congr rfl
    intro j _
    simp only [factor, s, q, product, rows_apply, literal, Function.comp_apply]
    rcases Bool.eq_false_or_eq_true (b j) with h|h <;> simp [h]
  apply Finset.prod_congr rfl
  intro j _
  simp only [factor, s, q, product, rows_apply, literal, Function.comp_apply]

theorem probe_eq (ψ : BitProb → ℝ) (L : ℝ) (q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) :
    exp L * probe ψ (weight false q s, weight true q s) =
      exp L / 2 * normalizer q s * ψ (clamp (posterior q s)) := by
  rw [probe]
  change exp L * (normalizer q s / 2 *
    ψ (clamp (weight true q s / normalizer q s))) = _
  by_cases hz : normalizer q s = 0
  · simp [hz]
  rw [posterior, ite_eq_right hz]
  ring

theorem direct_action (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ)
    (hm : Measurable ψ) (hb : ∀ q, |ψ q| ≤ C) (N : ℕ) :
    directAt μ d L ψ N = exp L * (clause (riskLaw μ d))^[N] (probe ψ) (1, 1) := by
  have hg := probe_good hm hb
  rw [directAt, literals, E_iid_pair, ← mean_star μ d N hg, ← E_mul]
  refine E_congr fun b _ ↦ ?_
  let f := fun x : Fin (N * d) → BitProb ↦ probe ψ (star b (rows N d BitProb x))
  have hf : Measurable f := hg.meas.comp ((star_continuous b).measurable.comp
    (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      measurable_pi_apply (finProdFinEquiv (j, i))))
  have hc (x) : |f x| ≤ C := hg.bound _ (star_box _ _)
  let v (a : Fin (N * d) → Bool) (x : Fin (N * d) → BitProb) := fun i ↦ literal (a i) (x i)
  have hv (a) : Measurable (v a) := Measurable.of_eval fun i ↦
    (literal_continuous _).measurable.comp (measurable_pi_apply i)
  have hr : mean (replicas (Fin N) (replicas (Fin d) (sym μ)))
      (fun x ↦ probe ψ (star b x)) =
      E (iid fair (N * d)) fun a ↦ mean (replicas (Fin (N * d)) μ) fun x ↦ f (v a x) := by
    rw [← mean_mixed _ _ hv hf hc]
    refine (mean_rows (sym μ) N d (fun x ↦ probe ψ (star b x))).symm.trans ?_
    exact congrArg (fun ρ ↦ mean ρ f) (mixed_replicas fair μ
      (fun c ↦ (literal_continuous c).measurable) (N * d)).symm
  rw [hr, ← E_mul]
  refine (E_rows (fun _ : Fin (N * d) ↦ fair)
    (fun a ↦ mean (replicas (Fin (N * d)) μ) fun x ↦
      let q := rows N d ℝ (Subtype.val ∘ x)
      let s := fun j ↦ (b j, a j)
      exp L / 2 * normalizer q s * ψ (clamp (posterior q s)))).symm.trans ?_
  refine E_congr fun a _ ↦ ?_
  rw [← mean_scale]
  refine congrArg (mean _) (funext fun x ↦ ?_)
  unfold f v
  rw [star_weights]
  exact (probe_eq _ _ _ _).symm

/-- Exponential series acting on tests of the two root weights. -/
@[expose] def series (A : Score → Score) (f : Score) (w : ℝ × ℝ) :=
  ∑' n : ℕ, A^[n] f w / n.factorial

/-- The unnormalized auxiliary clause operator. -/
@[expose] def fullOp (D : ℝ) (σ : ProbabilityMeasure BitProb) (f : Score) (w : ℝ × ℝ) :=
  D * clause σ f w

theorem full_power (D : ℝ) (σ : ProbabilityMeasure BitProb) (f : Score) (n : ℕ) (w : ℝ × ℝ) :
    (fullOp D σ)^[n] f w = D ^ n * (clause σ)^[n] f w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fullOp, clause, clause]
    have he (q : BitProb) : move ((fullOp D σ)^[n] f) w q =
        D ^ n * move ((clause σ)^[n] f) w q := by
      rw [move, move, ih, ih]
      ring
    rw [funext he, mean_scale, pow_succ]
    ring

theorem direct_series (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ)
    (hm : Measurable ψ) (hb : ∀ q, |ψ q| ≤ C) :
    direct μ d L ψ = exp (L - rate d L) *
      series (fullOp (rate d L) (riskLaw μ d)) (probe ψ) (1, 1) := by
  rw [direct, series, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [direct_action μ d L hm hb n, full_power, pois, sub_eq_add_neg, exp_add]
  ring

end

end

end Papers.arxiv_2611_05981.PlantedRec
