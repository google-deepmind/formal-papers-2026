module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsEdgeMinors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of the Potts edge residual

Pair a switch with its reverse. The physical weights times the two new edge factors
agree in the two directions, so only the change in the normalizing partition function
and the small change in the empirical distribution contribute to the sum.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n} {i j : RegHalfEdge d n}

private lemma norm_diff_aux {X Y a b : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 ≤ a) (he : a * X = b * Y) :
    a - b ≤ a * (Real.log Y - Real.log X) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h ha
  rw [mul_sub a (X / Y), ← mul_div_assoc, he, mul_div_cancel_right₀ _ hy.ne'] at h1
  linarith

private lemma norm_diff {X Y a b : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a * X = b * Y) :
    |a - b| ≤ (a + b) * |Real.log X - Real.log Y| := by
  refine abs_sub_le_iff.mpr ⟨(norm_diff_aux hx hy ha he).trans ?_,
    (norm_diff_aux hy hx hb he.symm).trans ?_⟩
  · rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (abs_nonneg _))
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (abs_nonneg _))

private noncomputable def A (β : ℝ) (g : RegPairing d n) (σ : Fin n → Fin q)
    (i j : RegHalfEdge d n) : ℝ :=
  prob q β g σ * pairMass (K β) (cross (edgeColors g σ i, edgeColors g σ j))

private lemma A_bounds (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (g : RegPairing d n) (σ : Fin n → Fin q) (i j : RegHalfEdge d n) :
    0 ≤ A β g σ i j ∧ A β g σ i j ≤ prob q β g σ :=
  ⟨mul_nonneg (prob_pos hq hb g σ).le (pairMass_K_bounds hb hb1 _).1,
    mul_le_of_le_one_right (prob_pos hq hb g σ).le (pairMass_K_bounds hb hb1 _).2⟩

private lemma A_switch (hq : 2 ≤ q) (hb : 0 < β) (hg : SimpleGraph.IsPairing g)
    (hi : g i ≠ j) (σ : Fin n → Fin q) :
    A β g σ i j * Z q β g = A β (switchPairing g i j) σ i j * Z q β (switchPairing g i j) := by
  have hc (m : RegPairing d n) (x : ℝ) : prob q β m σ * x * Z q β m = weight β m σ * x := by
    rw [prob, mul_right_comm, div_mul_cancel₀ _ (Z_pos hq hb _).ne']
  rw [A, A, hc, hc, edgeColors_switch hg hi, cross_cross]
  exact (switch_weight hg hi σ β).symm

private noncomputable def drift (q : ℕ) (β : ℝ) (g : RegPairing d n) (i j : RegHalfEdge d n) : ℝ :=
  ∑ σ : Fin n → Fin q, A β g σ i j *
    minor β (edgeColorFreq g σ) (edgeColors g σ i, edgeColors g σ j)

private lemma drift_upper (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (g : RegPairing d n) (i j : RegHalfEdge d n) : drift q β g i j ≤ 1 := by
  rw [← prob_sum hq hb g]
  refine sum_le_sum fun σ _ => ?_
  exact (mul_le_of_le_one_right (A_bounds hq hb hb1 g σ i j).1
    ((le_abs_self _).trans (minor_bound hb hb1 g σ _))).trans (A_bounds hq hb hb1 g σ i j).2

private lemma drift_aux {a b u v h r s t : ℝ} (hb : 0 ≤ b) (ha' : a ≤ s) (hb' : b ≤ t)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hab : |a - b| ≤ (a + b) * h) (hu : |u| ≤ 1)
    (hv : |v - u| ≤ r) : a * u + b * -v ≤ (s + t) * h + t * r := by
  rw [show a * u + b * -v = (a - b) * u + b * (u - v) by ring]
  apply add_le_add
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans
      (hab.trans (mul_le_mul_of_nonneg_right (add_le_add ha' hb') hh))
  · rw [abs_sub_comm] at hv
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) hb).trans
      (mul_le_mul_of_nonneg_right hb' hr)

private lemma drift_pair (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsPairing g) (hi : g i ≠ j) :
    drift q β g i j + drift q β (switchPairing g i j) i j ≤
      2 * |Real.log (Z q β g) - Real.log (Z q β (switchPairing g i j))| +
      16 / ((d * n : ℕ) : ℝ) := by
  let m := switchPairing g i j
  let L := |Real.log (Z q β g) - Real.log (Z q β m)|
  let R := 16 / ((d * n : ℕ) : ℝ)
  have he : 2 * L + R = ∑ σ, ((prob q β g σ + prob q β m σ) * L + prob q β m σ * R) := by
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib, prob_sum hq hb, prob_sum hq hb]
    ring
  rw [drift, drift, ← sum_add_distrib, he]
  refine sum_le_sum fun σ _ => ?_
  rw [edgeColors_switch hg hi, minor_cross]
  have ha := A_bounds hq hb hb1 g σ i j
  have hb' := A_bounds hq hb hb1 m σ i j
  exact drift_aux hb'.1 ha.2 hb'.2 (abs_nonneg _) (by unfold R; positivity)
    (norm_diff (Z_pos hq hb g) (Z_pos hq hb m) ha.1 hb'.1 (A_switch hq hb hg hi σ))
    (minor_bound hb hb1 g σ _) (switch_minor hb hb1 hg hi σ _)

private lemma drift_avg (q : ℕ) (β : ℝ) (g : RegPairing d n) :
    ∑ σ, prob q β g σ * residual β (edgeColorFreq g σ) = 2 * stubMean (drift q β g) := by
  have hσ (σ : Fin n → Fin q) : prob q β g σ * residual β (edgeColorFreq g σ) =
      2 * stubMean (fun i j => A β g σ i j *
        minor β (edgeColorFreq g σ) (edgeColors g σ i, edgeColors g σ j)) := by
    rw [residual_expand, mul_left_comm]
    unfold A
    let F (p : Colors q) := prob q β g σ * pairMass (K β) (cross p) *
      minor β (edgeColorFreq g σ) p
    rw [avg_edges g σ F, mul_sum (a := prob q β g σ)]
    congr 1
    exact sum_congr rfl fun p _ => by unfold F; ring
  simp_rw [hσ, ← mul_sum, stubMean, ← sum_div]
  unfold drift
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun _ _ => sum_comm

private lemma avg_increment (hd : 1 ≤ d) (hn : 1 ≤ n) (q : ℕ) (β : ℝ) (g : RegPairing d n) :
    stubMean (fun i j => |Real.log (Z q β g) - Real.log (Z q β (switchPairing g i j))| +
      16 / ((d * n : ℕ) : ℝ)) =
      switchVariation (Z q β) g / (((d * n : ℕ) : ℝ) ^ 2) + 16 / ((d * n : ℕ) : ℝ) := by
  simp only [stubMean, switchVariation, sum_add_distrib, sum_const, card_univ, card_stubs,
    nsmul_eq_mul, add_div]
  have h : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by positivity
  field_simp

/-- Geometric replica symmetry forces the mean squared weighted minors to vanish. -/
theorem residual_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => mean (d := d) (n := n) fun g => ∑ σ, prob q β g σ *
      residual β (edgeColorFreq g σ)) (admissibleFilter d) (𝓝 0) := by
  have ht := (((avgLogChange_limit hd hq hb hb1 hrs).add (small_stub hd 16)).add
    (small_stub hd ((badCount d : ℝ) * 1))).const_mul 2
  simp only [add_zero, mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => mean_nonneg fun g _ =>
    sum_nonneg fun σ _ => mul_nonneg (prob_pos hq hb g σ).le (residual_nonneg _ _)) ?_ ht
  filter_upwards [Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)] with n hn
  let H (m : RegPairing d n) (i j : RegHalfEdge d n) :=
    |Real.log (Z q β m) - Real.log (Z q β (switchPairing m i j))| + 16 / ((d * n : ℕ) : ℝ)
  have hs : mean (fun g : RegPairing d n => stubMean (drift q β g)) ≤
      mean (fun g => stubMean (H g)) + (badCount d : ℝ) * 1 / ((d * n : ℕ) : ℝ) := by
    refine switch_average hd hn _ H zero_le_one ?_ ?_
    · intro m hm i j _ hi
      unfold H
      rw [switchPairing_involutive, abs_sub_comm (Real.log (Z q β (switchPairing m i j)))]
      exact (drift_pair hq hb hb1 hm.1 hi).trans (by
        linarith [show 0 ≤ 16 / ((d * n : ℕ) : ℝ) by positivity])
    · intro m _ i j
      exact (drift_upper hq hb hb1 m i j).trans (le_add_of_nonneg_left (by unfold H; positivity))
  simp only [H, avg_increment hd hn, mean_add] at hs
  simp only [drift_avg, mean_scale]
  exact mul_le_mul_of_nonneg_left
    (hs.trans (add_le_add (add_le_add le_rfl (mean_const
       (d := d) (n := n) (by positivity))) le_rfl)) zero_le_two

end Papers.arxiv_2610_40510.PottsEntropy
