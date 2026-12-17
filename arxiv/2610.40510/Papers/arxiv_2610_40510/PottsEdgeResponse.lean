module

/-
Formalization of Appendix A.3 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsProfileLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The response to switching one specified edge

The empirical edge law alone does not control the edge-by-edge marginal error.
Fix the first stub of a switch, and average its likelihood ratio over the second
stub. Near the rigid profile this gives the reciprocal interaction of the first
edge up to a constant. Taking the Gibbs expectation first gives a ratio of
partition functions, which is close to one on average under replica symmetry.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n}

lemma sum_K (a : Fin q) (β : ℝ) : ∑ b, K β a b = (q : ℝ) - 1 + β := by
  have h (b : Fin q) : K β a b = 1 + (if b = a then β - 1 else 0) := by
    by_cases h : b = a
    · simp [K, h]
    simp [K, h, Ne.symm h]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Normalized reciprocal of the interaction at a directed edge. -/
@[expose] noncomputable def reciprocal (β : ℝ) (x : Fin q × Fin q) : ℝ :=
  ((q : ℝ) - 1 + β) / ((q : ℝ) * K β x.1 x.2)

private noncomputable def ratio (β : ℝ) (x y : Fin q × Fin q) : ℝ :=
  K β x.1 y.2 * K β y.1 x.2 / (K β x.1 x.2 * K β y.1 y.2)

private noncomputable def spread (β : ℝ) (Q : Fin q → Fin q → ℝ) : ℝ :=
  ∑ x, |reciprocal β x - ∑ y : Fin q × Fin q, Q y.1 y.2 * ratio β x y|

private lemma spread_zero (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ρ : Fin q → ℝ) (Q : Fin q → Fin q → ℝ) (hm : IsEdgeMarginal ρ Q)
    (h : imbalance ρ + residual β Q = 0) : spread β Q = 0 := by
  let c := (q : ℝ) - 1 + β
  have hc : 0 < c := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; unfold c; linarith
  have hq0 : (0 : ℝ) < q := by positivity
  have he := (laws_of_zero hq hb hb1 hm h).2
  refine sum_eq_zero fun x _ => abs_eq_zero.mpr (sub_eq_zero.mpr ?_)
  have hx := (K_bounds hb hb1 x.1 x.2).2.2
  have H (a b : Fin q) : Q a b * ratio β x (a, b) =
      K β x.2 a * K β x.1 b / ((q : ℝ) * c * K β x.1 x.2) := by
    have hk := (K_bounds hb hb1 a b).2.2
    have hsym : K β a x.2 = K β x.2 a := by simp [K, eq_comm]
    rw [he]
    change K β a b / ((q : ℝ) * c) * (K β x.1 b * K β a x.2 /
      (K β x.1 x.2 * K β a b)) = _
    rw [hsym]
    field_simp
  simp only [Fintype.sum_prod_type, H, ← sum_div, ← sum_mul_sum, sum_K]
  change c / ((q : ℝ) * K β x.1 x.2) = c * c / ((q : ℝ) * c * K β x.1 x.2)
  field_simp

private lemma spread_cont (q : ℕ) (β : ℝ) :
    Continuous fun x : (Fin q → ℝ) × (Fin q → Fin q → ℝ) => |spread β x.2| := by
  refine (continuous_finsetSum _ fun a _ => (continuous_const.sub
    (continuous_finsetSum _ fun b _ => Continuous.mul ?_ continuous_const)).abs).abs
  exact ((continuous_apply _ : Continuous fun f : Fin q → ℝ => f _).comp
    (continuous_apply _ : Continuous fun f : Fin q → Fin q → ℝ => f _)).comp continuous_snd

private lemma ratio_bounds (hb : 0 < β) (hb1 : β ≤ 1) (x y : Fin q × Fin q) :
    0 ≤ ratio β x y ∧ ratio β x y ≤ 1 / (β * β) := by
  have h₁ := K_bounds hb hb1 x.1 y.2
  have h₂ := K_bounds hb hb1 y.1 x.2
  have h₃ := K_bounds hb hb1 x.1 x.2
  have h₄ := K_bounds hb hb1 y.1 y.2
  exact ⟨div_nonneg (mul_nonneg h₁.2.2.le h₂.2.2.le) (mul_nonneg h₃.2.2.le h₄.2.2.le),
    div_le_div₀ zero_le_one ((mul_le_of_le_one_right h₁.2.2.le h₂.2.1).trans h₁.2.1)
      (mul_pos hb hb) (mul_le_mul h₃.1 h₄.1 hb.le h₃.2.2.le)⟩

private lemma ratio_mean (hb : 0 < β) (hb1 : β ≤ 1) (hg : SimpleGraph.IsPairing g)
    {i j : RegHalfEdge d n} (hi : g i ≠ j) :
    (∑ σ, prob q β g σ * ratio β (edgeColors g σ i) (edgeColors g σ j)) =
      Z q β (switchPairing g i j) / Z q β g := by
  rw [Z, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  have hi' := (K_bounds hb hb1 (σ i.1) (σ (g i).1)).2.2
  have hj' := (K_bounds hb hb1 (σ j.1) (σ (g j).1)).2.2
  simp only [edgeColors, prob, ratio, div_mul_eq_mul_div, ← mul_div_assoc, ← switch_weight hg hi]
  rw [div_right_comm, mul_div_cancel_right₀ _ (mul_pos hi' hj').ne']

private lemma ratio_log_bound {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (hb1 : b ≤ 1) (h : y * b ≤ x) :
    |y / x - 1| ≤ 1 / b * |Real.log x - Real.log y| := by
  have l := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have r := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at l
  rw [Real.log_div hy.ne' hx.ne'] at r
  have hu : y / x ≤ 1 / b := by
    rw [div_le_div_iff₀ hx hb, one_mul]
    exact h
  have hlo : 1 ≤ 1 / b := (one_le_div hb).mpr hb1
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have he : y / x - 1 ≤ y / x * (Real.log y - Real.log x) := by
      have ha := mul_le_mul_of_nonneg_left l (div_pos hy hx).le
      rw [mul_sub, mul_sub, div_mul_div_cancel₀ hx.ne', div_self hy.ne'] at ha
      linarith
    rw [abs_sub_comm]
    exact he.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hy hx).le |>.trans
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _)))
  · refine le_trans (b := Real.log x - Real.log y) (by linarith) ?_
    exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hlo)

private lemma ratio_error (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsPairing g) (i j : RegHalfEdge d n) :
    |(∑ σ, prob q β g σ * ratio β (edgeColors g σ i) (edgeColors g σ j)) - 1| ≤
      1 / (β * β) * (|Real.log (Z q β g) - Real.log (Z q β (switchPairing g i j))| +
        if g i = j then 1 else 0) := by
  have hp := mul_pos hb hb
  have hu := (mul_le_of_le_one_right hb.le hb1).trans hb1
  split
  next hi =>
    have h1 := (one_le_div hp).mpr hu
    refine le_trans (b := 1 / (β * β)) (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (abs_nonneg _)))
    · refine (sub_le_self _ zero_le_one).trans ?_
      refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (ratio_bounds hb hb1 _ _).2
        (prob_pos hq hb _ σ).le).trans_eq ?_
      rw [← sum_mul, prob_sum hq hb, one_mul]
    · exact (sub_le_self _ (sum_nonneg fun σ _ => mul_nonneg (prob_pos hq hb _ σ).le
        (ratio_bounds hb hb1 _ _).1)).trans h1
  next hi =>
    rw [ratio_mean hb hb1 hg hi, add_zero]
    exact ratio_log_bound (Z_pos hq hb _) (Z_pos hq hb _) hp hu
      (switch_Z_lower q hb hb1 hg i j)

/-- Mean absolute deviation of the edge response at fixed graph and stub. -/
@[expose] noncomputable def responseError (q : ℕ) (β : ℝ) (g : RegPairing d n)
    (i : RegHalfEdge d n) : ℝ :=
  |(∑ σ, prob q β g σ * reciprocal β (edgeColors g σ i)) - 1|

private lemma response_le (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β)
    (hb1 : β ≤ 1) (hg : SimpleGraph.IsPairing g) (i : RegHalfEdge d n) :
    responseError q β g i ≤ (∑ σ, prob q β g σ * |spread β (edgeColorFreq g σ)|) +
      1 / (β * β) *
        (((∑ j, |Real.log (Z q β g) - Real.log (Z q β (switchPairing g i j))|) + 1) /
          ((d * n : ℕ) : ℝ)) := by
  let R (σ : Fin n → Fin q) (j : RegHalfEdge d n) :=
    ratio β (edgeColors g σ i) (edgeColors g σ j)
  let T (j : RegHalfEdge d n) := ∑ σ, prob q β g σ * R σ j
  let M := ((d * n : ℕ) : ℝ)
  have hM : 0 < M := by unfold M; positivity
  unfold responseError
  refine (abs_sub_le _ ((∑ j, T j) / M) _).trans (add_le_add ?_ ?_)
  · have ht : (∑ j, T j) / M = ∑ σ, prob q β g σ * ((∑ j, R σ j) / M) := by
      unfold T
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun σ _ => by rw [← mul_sum, mul_div_assoc]
    rw [ht, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (prob_pos hq hb _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (prob_pos hq hb _ _).le
    rw [show (∑ j, R σ j) / M = _ from avg_edge g σ (ratio β (edgeColors g σ i))]
    exact (single_le_sum (f := fun x => |reciprocal β x - ∑ y : Fin q × Fin q,
      edgeColorFreq g σ y.1 y.2 * ratio β x y|) (fun _ _ => abs_nonneg _)
      (mem_univ (edgeColors g σ i))).trans (le_abs_self _)
  · have h : (∑ j, T j) / M - 1 = (∑ j, (T j - 1)) / M := by
      rw [sum_sub_distrib, sum_const, card_univ, card_stubs, nsmul_eq_mul, mul_one,
        sub_div, div_self hM.ne']
    rw [h, abs_div, abs_of_pos hM, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hM.le
    refine (sum_le_sum fun j _ => ratio_error hq hb hb1 hg i j).trans_eq ?_
    simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

private lemma mean_response_le (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hb : 0 < β)
    (hb1 : β ≤ 1) :
    mean (d := d) (n := n) (fun g => (∑ i, responseError q β g i) / ((d * n : ℕ) : ℝ)) ≤
      mean (d := d) (n := n) (fun g => ∑ σ, prob q β g σ * |spread β (edgeColorFreq g σ)|) +
      1 / (β * β) * (avgLogChange d n q β + 1 / ((d * n : ℕ) : ℝ)) := by
  have hM : 0 < ((d * n : ℕ) : ℝ) := by positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mean_const (d := d) (n := n) (by positivity))) (by positivity)))
  rw [avgLogChange, ← mean_add, ← mean_scale, ← mean_add]
  refine mean_mono fun g hg => ?_
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => response_le hd hn hq hb hb1 hg.1 i) hM.le).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, card_stubs, nsmul_eq_mul, ← mul_sum, ← sum_div,
    sum_add_distrib, sum_const, card_univ, card_stubs, nsmul_eq_mul, mul_one, switchVariation]
  rw [add_div, mul_div_cancel_left₀ _ hM.ne', mul_div_assoc, add_div, div_self hM.ne',
    add_div, div_div, sq]

/-- Response at a uniformly chosen edge concentrates in mean absolute error.
The absolute value is taken before averaging over edges or graphs. -/
theorem response_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => mean (d := d) (n := n)
      (fun g => (∑ i, responseError q β g i) / ((d * n : ℕ) : ℝ)))
      (admissibleFilter d) (𝓝 0) := by
  have ht := (profile_test_limit hd hq hb hb1 hrs (fun _ => spread β) (spread_cont q β)
    (spread_zero hq hb hb1)).add
    (((avgLogChange_limit hd hq hb hb1 hrs).add (small_stub hd 1)).const_mul (1 / (β * β)))
  rw [add_zero, mul_zero, add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => mean_nonneg fun g _ =>
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_ ht
  filter_upwards [Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn
  exact mean_response_le hd hn hq hb hb1

end Papers.arxiv_2610_40510.PottsEntropy
