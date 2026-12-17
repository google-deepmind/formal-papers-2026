module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp entropy bound for a mixture

The binary mixing term is bounded by the geometric mean with the sharp factor
`2 log 2`. Equality at equal weights is essential for the second-order constant
in the coloring threshold. For a set of components we sum this estimate over
unordered pairs, keeping the complementary set as a single component.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Set Finset

/-- Unnormalized entropy integrand with value zero at zero. -/
@[expose] noncomputable def ent (x : ℝ) : ℝ := x * Real.log x

lemma ent_zero : ent 0 = 0 := zero_mul _

lemma ent_mul (x y : ℝ) : ent (x * y) = x * ent y + ent x * y := by
  by_cases hx : x = 0
  · simp [hx, ent_zero]
  by_cases hy : y = 0
  · simp [hy, ent_zero]
  unfold ent
  rw [Real.log_mul hx hy]; ring

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_one_add_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.log (1 + x ^ 2) ≤ x * Real.log 2 := by
  let F (u : ℝ) := Real.log (1 + u ^ 2)
  have hd (u) : HasDerivAt F (2 * u / (1 + u ^ 2)) u := by
    simpa [F] using ((hasDerivAt_pow 2 u).const_add 1).log (by positivity)
  have hc : ConvexOn ℝ (Icc 0 1) F := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu v hv huv
    have h : u * v ≤ 1 := (mul_le_of_le_one_right (interior_subset hu).1
      (interior_subset hv).2).trans (interior_subset hu).2
    rw [(hd u).deriv, (hd v).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h)]
  have h := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 x)
  norm_num [F] at h
  exact h

private lemma binary_unit {x : ℝ} (hx : 1 ≤ x) :
    ent (1 + x ^ 2) - ent (x ^ 2) ≤ 2 * Real.log 2 * x := by
  let F (u : ℝ) := ent (1 + u ^ 2) - ent (u ^ 2) - 2 * Real.log 2 * u
  have hd (u : ℝ) (hu : 1 ≤ u) :
      HasDerivAt F (2 * u * Real.log (1 + u⁻¹ ^ 2) - 2 * Real.log 2) u := by
    have hu0 : 0 < u := by linarith
    have h1 := (Real.hasDerivAt_mul_log (by positivity : 1 + u ^ 2 ≠ 0)).comp u
      ((hasDerivAt_pow 2 u).const_add 1)
    have h2 := (Real.hasDerivAt_mul_log (by positivity : u ^ 2 ≠ 0)).comp u
      (h := fun z : ℝ => z ^ 2) (hasDerivAt_pow 2 u)
    convert (h1.sub h2).sub ((hasDerivAt_id' u).const_mul (2 * Real.log 2)) using 1
    · rfl
    rw [show 1 + u⁻¹ ^ 2 = (1 + u ^ 2) / u ^ 2 by field_simp; ring,
      Real.log_div (by positivity) (by positivity)]
    norm_num
    ring
  have ha : AntitoneOn F (Icc 1 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu1 := (interior_subset hu).1
    have hu0 : 0 < u := by linarith
    rw [(hd u hu1).deriv, sub_nonpos, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := log_one_add_sq (inv_nonneg.mpr hu0.le) (inv_le_one_of_one_le₀ hu1)
    exact (mul_le_mul_of_nonneg_left h hu0.le).trans_eq (mul_inv_cancel_left₀ hu0.ne' _)
  have h := ha (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have he : F 1 = 0 := by norm_num [F, ent]
  rw [he] at h
  exact sub_nonpos.mp h

private lemma binary_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ent (x + y) ≤ ent x + ent y + 2 * Real.log 2 * Real.sqrt x * Real.sqrt y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [ent_zero]
  have hy := hx.trans_le hxy
  let u := Real.sqrt y / Real.sqrt x
  have hu : 1 ≤ u := (one_le_div (by positivity : 0 < Real.sqrt x)).mpr (Real.sqrt_le_sqrt hxy)
  have h := mul_le_mul_of_nonneg_left (binary_unit hu) hx.le
  have hu2 : x * u ^ 2 = y := by
    unfold u; rw [div_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hx.le, mul_div_cancel₀ _ hx.ne']
  have hu1 : x * (1 + u ^ 2) = x + y := by rw [mul_add, mul_one, hu2]
  have hu' : x * u = Real.sqrt x * Real.sqrt y := by
    unfold u
    rw [← mul_div_assoc, div_eq_iff (by positivity : Real.sqrt x ≠ 0), mul_right_comm,
      ← sq, Real.sq_sqrt hx.le]
  have h1 := ent_mul x (1 + u ^ 2)
  have h2 := ent_mul x (u ^ 2)
  rw [hu1] at h1
  rw [hu2] at h2
  linarith only [h, h1, h2, congrArg (fun w => 2 * Real.log 2 * w) hu']

/-- Sharp two-component entropy bound, valid also for zero weights. -/
lemma binary_entropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ent (x + y) ≤ ent x + ent y + 2 * Real.log 2 * Real.sqrt x * Real.sqrt y := by
  rcases le_total x y with h | h
  · exact binary_le hx h
  rw [add_comm x, add_comm (ent x), mul_right_comm]
  exact binary_le hy h

lemma sqrt_sum_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i) ≤ ∑ i ∈ s, Real.sqrt (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (hw i), Real.sq_sqrt (sum_nonneg fun j _ => hw j)]
    linarith [mul_nonneg (Real.sqrt_nonneg (w i)) (Real.sqrt_nonneg (∑ j ∈ s, w j))]

/-- Sum of affinities over ordered pairs of distinct indices. -/
@[expose] noncomputable def affinities {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, Real.sqrt (w i) * Real.sqrt (w j)

private lemma affinity_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (w : ι → ℝ) :
    affinities (insert i s) w = affinities s w +
      2 * Real.sqrt (w i) * ∑ j ∈ s, Real.sqrt (w j) := by
  have h (j) (hj : j ∈ s) : (insert i s).erase j = insert i (s.erase j) :=
    erase_insert_of_ne (Ne.symm (ne_of_mem_of_not_mem hj hi))
  rw [affinities, sum_insert hi, erase_insert hi]
  have hterm (j) (hj : j ∈ s) :
      (∑ k ∈ (insert i s).erase j, Real.sqrt (w j) * Real.sqrt (w k)) =
      Real.sqrt (w j) * Real.sqrt (w i) + ∑ k ∈ s.erase j, Real.sqrt (w j) * Real.sqrt (w k) := by
    rw [h j hj, sum_insert (show i ∉ s.erase j from fun he => hi (mem_erase.mp he).2)]
  have hsum := sum_congr rfl hterm
  rw [hsum, sum_add_distrib, ← mul_sum, ← sum_mul, affinities]
  ring

/-- Split off the individual terms of a sum and retain the sharp pairwise correction. -/
lemma ent_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    ent (∑ i ∈ s, w i) ≤ ∑ i ∈ s, ent (w i) + Real.log 2 * affinities s w := by
  induction s using Finset.induction_on with
  | empty => simp [ent_zero, affinities]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, affinity_insert hi]
    have h := binary_entropy (hw i) (sum_nonneg (s := s) fun j _ => hw j)
    have h' := mul_le_mul_of_nonneg_left (sqrt_sum_le s hw)
      (show 0 ≤ 2 * Real.log 2 * Real.sqrt (w i) from
        mul_nonneg (mul_nonneg zero_le_two log_two_pos.le) (Real.sqrt_nonneg _))
    linarith only [h, h', ih]

end Papers.arxiv_2610_40510.ColorEntropy
