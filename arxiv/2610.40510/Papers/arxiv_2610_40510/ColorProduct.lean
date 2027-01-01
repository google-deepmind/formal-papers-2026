module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorLogMoments
public import Papers.arxiv_2610_40510.ColorFactors
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color likelihoods under a Poisson number of neighbors

The product likelihood of each color has mean one. Mixed second moments
are explicit exponentials of the centered message moments.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q} {t : ℝ}

/-- Poisson mean when the scaled degree is `t`. -/
@[expose] noncomputable def rate (q : ℕ) (t : ℝ) : ℝ := 2 * ((q : ℝ) - 1) * t

/-- Multiplier of the centered second moment in a two-color likelihood. -/
@[expose] noncomputable def slope (q : ℕ) (t : ℝ) : ℝ := 2 * t * c q

lemma rate_pos (hq : 2 ≤ q) (ht : 0 < t) : 0 < rate q t :=
  mul_pos (mul_pos (by norm_num) (q_sub_pos hq)) ht

lemma slope_pos (hq : 2 ≤ q) (ht : 0 < t) : 0 < slope q t :=
  mul_pos (by positivity) (c_pos hq)

/-- The likelihood conditional on root color `a`. -/
@[expose] noncomputable def W (a : Fin q) : Test q :=
  ⟨fun k x => ∏ i : Fin k, v a (x i), by
    refine ⟨fun k => continuous_finsetProd _ fun i _ =>
      (v_cts a).comp (continuous_apply i), ?_⟩
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (v_cts a).continuousOn
    refine ⟨1, |M|, zero_le_one, abs_nonneg _, fun k x => ?_⟩
    rw [abs_prod, one_mul]
    have hb (i : Fin k) (_ : i ∈ univ) : |v a (x i)| ≤ |M| := by
      rw [← Real.norm_eq_abs]
      exact (hM _ (Set.mem_univ _)).trans (le_abs_self _)
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod₀ (fun i _ => abs_nonneg (v a (x i))) hb⟩

lemma ev_W (a : Fin q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (W a) = ∏ i, v a (x i) := rfl

lemma W_nonneg (hq : 2 ≤ q) (a : Fin q) (k : ℕ) (x : Fin k → Msg q) :
    0 ≤ ev k x (W a) := by
  rw [ev_W]
  exact prod_nonneg fun i _ => v_nonneg hq a (x i)

/-- Square root of the likelihood, used for the sharp entropy mixing bound. -/
@[expose] noncomputable def rootW (a : Fin q) : Test q :=
  ⟨fun k x => √(ev k x (W a)), test_of_le _
    (fun k => (ev_cts (W a) k).sqrt) (1 + (W a) ^ 2) (fun k x => by
      simp only [map_add, map_one, map_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
      generalize ev k x (W a) = u
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2)]⟩)⟩

lemma ev_rootW (a : Fin q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (rootW a) = √(ev k x (W a)) := rfl

lemma ev_root_prod (hq : 2 ≤ q) (a : Fin q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (rootW a) = ∏ i, √(v a (x i)) :=
  Real.sqrt_prod univ fun i _ => v_nonneg hq a (x i)

lemma avg_product (ν : Law q) (hq : 2 ≤ q) (ht : 0 < t)
    {F : Test q} {u : Msg q → ℝ} (hu : ∀ x, 0 ≤ u x)
    (he : ∀ k x, ev k x F = ∏ i, u (x i)) :
    avg ν (rate q t) F =
      Real.exp (rate q t * ((∫ x, u x ∂(ν : Measure (Msg q))) - 1)) := by
  have hi : 0 ≤ ∫ x, u x ∂(ν : Measure (Msg q)) := integral_nonneg hu
  simp only [avg_def, atDegree_def, he, integral_fintype_prod_eq_pow, Fintype.card_fin]
  rw [(poisson_power _ hi).2, Real.coe_toNNReal _ (rate_pos hq ht).le]

lemma W_mean_degree (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) (k : ℕ) :
    atDegree ν k (W a) = 1 := by
  simp only [atDegree_def, ev_W, integral_fintype_prod_eq_pow, v_mean hq hν, one_pow]

lemma W_mean (hq : 2 ≤ q) (hν : Balanced ν) (a : Fin q) (r : ℝ) :
    avg ν r (W a) = 1 := by simp [avg_def, W_mean_degree hq hν]

lemma W_pair (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (a b : Fin q) :
    avg ν (rate q t) (W a * W b) = Real.exp (slope q t * p ν a b) := by
  rw [avg_product ν hq ht (u := fun x => v a x * v b x)
    (fun x => mul_nonneg (v_nonneg hq _ _) (v_nonneg hq _ _)) (fun k x => by
      rw [map_mul, ev_W, ev_W, prod_mul_distrib]), v_pair_mean hq hν]
  congr 1
  have hd := q_sub_pos hq
  have hq0 : (0 : ℝ) < q := by positivity
  rw [rate, slope, c, add_sub_cancel_left]
  field_simp

end Papers.arxiv_2610_40510.ColorEntropy
