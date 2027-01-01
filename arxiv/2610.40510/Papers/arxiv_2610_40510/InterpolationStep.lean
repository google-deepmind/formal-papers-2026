module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.InterpolationKernel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local interpolation inequality for fractional moments

The spin law conditional on existing fields normalizes each partition function. The
outer law of the fields is then tilted by the fractional power of this partition
function. Under these two laws the cost of a new interaction is the logarithm in
`interpolation_kernel_inequality`.
-/

public section
namespace Papers.arxiv_2610_40510.Interpolation

open Finset

/-- Nonnegative weights of total mass one on a finite set. -/
structure Law (T : Type*) [Fintype T] where
  /-- Point masses. -/
  p : T → ℝ
  /-- Nonnegativity of point masses. -/
  nonneg : ∀ t, 0 ≤ p t
  /-- Total mass. -/
  total : ∑ t, p t = 1

variable {S Θ T U I : Type*} [Fintype S] [Fintype T] [Fintype U]

lemma Law.bounds (p : Law T) {x : T → ℝ} {a b : ℝ} (h : ∀ t, a ≤ x t ∧ x t ≤ b) :
    a ≤ ∑ t, p.p t * x t ∧ ∑ t, p.p t * x t ≤ b := by
  have he (v : ℝ) : ∑ t, p.p t * v = v := by rw [← sum_mul, p.total, one_mul]
  constructor
  · exact (he a).ge.trans (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (h t).1 (p.nonneg t))
  · exact (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (h t).2 (p.nonneg t)).trans_eq (he b)

lemma Law.pos (p : Law T) {x : T → ℝ} (h : ∀ t, 0 < x t) : 0 < ∑ t, p.p t * x t := by
  obtain ⟨t, ht⟩ : ∃ t, 0 < p.p t := by
    by_contra! hn
    have := sum_nonpos (s := (univ : Finset T)) (f := p.p) (fun t _ => hn t)
    linarith [p.total]
  exact sum_pos' (fun t _ => mul_nonneg (p.nonneg _) (h t).le)
    ⟨_, mem_univ t, mul_pos ht (h t)⟩

/-- Normalize positive unnormalized weights. -/
noncomputable def normalized {w : U → ℝ} (hw : ∀ u, 0 < w u) [Nonempty U] : Law U where
  p u := w u / ∑ a, w a
  nonneg u := div_nonneg (hw _).le (sum_nonneg fun a _ => (hw a).le)
  total := by rw [← sum_div, div_self (sum_pos (fun a _ => hw a) univ_nonempty).ne']

/-- Tilt a finite law by a positive function. -/
noncomputable def Law.tilt (p : Law T) {z : T → ℝ} (hz : ∀ t, 0 < z t) : Law T where
  p t := p.p t * z t / ∑ s, p.p s * z s
  nonneg t := div_nonneg (mul_nonneg (p.nonneg t) (hz t).le) (p.pos hz).le
  total := by rw [← sum_div, div_self (p.pos hz).ne']

lemma Law.log_tilt (p : Law T) {z : T → ℝ} (hz : ∀ t, 0 < z t)
    {x : T → ℝ} (hx : ∀ t, 0 < x t) :
    Real.log (∑ t, (p.tilt hz).p t * x t) =
      Real.log (∑ t, p.p t * (z t * x t)) - Real.log (∑ t, p.p t * z t) := by
  simp only [tilt, div_mul_eq_mul_div, mul_assoc, ← sum_div]
  exact Real.log_div (p.pos (fun t => mul_pos (hz t) (hx t))).ne' (p.pos hz).ne'

/-- The two models use nonnegative feature vectors of norm at most one.
The entries indexed by `S` are spins and those indexed by `Θ` are fields. -/
structure Model (S Θ : Type*) [Fintype S] where
  /-- Single-vertex activity. -/
  a : S → ℝ
  /-- Activities are strictly positive. -/
  active : ∀ s, 0 < a s
  /-- Interaction strength. -/
  r : ℝ
  /-- Antiferromagnetic sign. -/
  r0 : 0 ≤ r
  /-- Strictly positive interactions at finite temperature. -/
  r1 : r < 1
  /-- Feature vector. -/
  v : S ⊕ Θ → S → ℝ
  /-- The inner products lie in the unit interval. -/
  unit : ∀ x y, 0 ≤ ∑ i, v x i * v y i ∧ ∑ i, v x i * v y i ≤ 1

namespace Model
variable (A : Model S Θ)

/-- Interaction loss. -/
@[expose] noncomputable def loss (x y : S ⊕ Θ) : ℝ := A.r * ∑ c, A.v x c * A.v y c

/-- Factor contributed by a single edge, a site, or a pair of fields. -/
@[expose] noncomputable def bond (x y : S ⊕ Θ) : ℝ := 1 - A.loss x y

lemma loss_bounds (x y : S ⊕ Θ) : 0 ≤ A.loss x y ∧ A.loss x y ≤ A.r :=
  ⟨mul_nonneg A.r0 (A.unit x y).1, mul_le_of_le_one_right A.r0 (A.unit x y).2⟩

lemma bond_pos (x y : S ⊕ Θ) : 0 < A.bond x y :=
  sub_pos.mpr ((A.loss_bounds x y).2.trans_lt A.r1)

lemma bond_comm (x y : S ⊕ Θ) : A.bond x y = A.bond y x := by
  simp only [bond, loss, mul_comm (A.v x _) (A.v y _)]

/-- Worst-case decrease in log fractional moment per interaction. -/
@[expose] noncomputable def cost (m : ℝ) : ℝ := -Real.log ((1 - A.r) ^ m)

/-- Logarithmic contribution of two fresh fields. -/
@[expose] noncomputable def correction [Fintype Θ] (p : Law Θ) (m : ℝ) : ℝ :=
  Real.log (∑ a, ∑ b, p.p a * p.p b * A.bond (.inr a) (.inr b) ^ m)

lemma cost_nonneg {m : ℝ} (hm : 0 < m) : 0 ≤ A.cost m :=
  neg_nonneg.mpr (Real.log_nonpos (Real.rpow_nonneg (sub_pos.mpr A.r1).le _)
    (Real.rpow_le_one (sub_pos.mpr A.r1).le (sub_le_self _ A.r0) hm.le))

lemma correction_nonpos [Fintype Θ] (p : Law Θ) {m : ℝ} (hm : 0 < m) : A.correction p m ≤ 0 := by
  unfold correction
  apply Real.log_nonpos (sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (p.nonneg _) (p.nonneg _))
      (Real.rpow_nonneg (A.bond_pos _ _).le _))
  refine (sum_le_sum (fun a _ => sum_le_sum (fun b _ => mul_le_of_le_one_right
    (mul_nonneg (p.nonneg a) (p.nonneg b)) (Real.rpow_le_one (A.bond_pos _ _).le
      (sub_le_self _ (A.loss_bounds _ _).1) hm.le)))).trans_eq ?_
  simp only [← mul_sum, p.total, mul_one]

/-- Interaction loss averaged over an existing Gibbs distribution. -/
@[expose] noncomputable def avgLoss (s : U → I → S) (q : Law U) (x y : I ⊕ Θ) : ℝ :=
  ∑ u, q.p u * A.loss (Sum.map (s u) id x) (Sum.map (s u) id y)

lemma avgLoss_psd [Fintype Θ] [Fintype I] (s : U → I → S) (q : Law U) :
    PSDKernel (A.avgLoss s q) := by
  let f := fun (x : I ⊕ Θ) (uc : U × S) => A.v (Sum.map (s uc.1) id x) uc.2
  have h := PSDKernel.gram (w := fun uc : U × S => q.p uc.1 * A.r)
    (fun _ => mul_nonneg (q.nonneg _) A.r0) f
  unfold avgLoss loss
  simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc, f] using h

lemma avgLoss_bounds (s : U → I → S) (q : Law U) (x y : I ⊕ Θ) :
    0 ≤ A.avgLoss s q x y ∧ A.avgLoss s q x y ≤ A.r :=
  q.bounds (fun _ => A.loss_bounds _ _)

lemma avgLoss_fields (s : U → I → S) (q : Law U) (a b : Θ) :
    A.avgLoss s q (.inr a) (.inr b) = A.loss (.inr a) (.inr b) := by
  simp only [avgLoss, Sum.map_inr, id_eq, ← sum_mul, q.total, one_mul]

lemma pow_bounds (s : U → I → S) (q : Law U) (x y : I ⊕ Θ) {m : ℝ} (hm : 0 < m) :
    (1 - A.r) ^ m ≤ (1 - A.avgLoss s q x y) ^ m ∧ (1 - A.avgLoss s q x y) ^ m ≤ 1 := by
  obtain ⟨h0, h1⟩ := A.avgLoss_bounds s q x y
  have ha : 0 < 1 - A.r := sub_pos.mpr A.r1
  exact ⟨Real.rpow_le_rpow ha.le (by linarith) hm.le,
    Real.rpow_le_one (by linarith) (by linarith) hm.le⟩

end Model

/-- Log fractional moment for an existing family of spin weights. -/
@[expose] noncomputable def logMoment (P : Law T) (m : ℝ) (W : T → U → ℝ) : ℝ :=
  Real.log (∑ t, P.p t * (∑ u, W t u) ^ m)

namespace Model
variable (A : Model S Θ) (s : U → I → S) (P : Law T)
  {m : ℝ} {W : T → U → ℝ}

/-- Weights after one additional interaction. -/
@[expose] noncomputable def addBond (W : T → U → ℝ) (x y : I ⊕ Θ) (t : T) (u : U) : ℝ :=
  W t u * A.bond (Sum.map (s u) id x) (Sum.map (s u) id y)

/-- Increment from one additional pair of sites, allowing the two sites to coincide. -/
@[expose] noncomputable def pairInc (m : ℝ) (W : T → U → ℝ) (i j : I) : ℝ :=
  logMoment P m (A.addBond s W (.inl i) (.inl j)) - logMoment P m W

/-- Increment from one additional field averaged independently of the old ones. -/
@[expose] noncomputable def siteInc [Fintype Θ] (p : Law Θ) (m : ℝ)
    (W : T → U → ℝ) (i : I) : ℝ :=
  Real.log (∑ t, P.p t * ∑ a, p.p a * (∑ u, A.addBond s W (.inl i) (.inr a) t u) ^ m) -
    logMoment P m W

variable [Nonempty U]

omit [Fintype T] in
private lemma tilted_kernel (hW : ∀ t u, 0 < W t u) (x y : I ⊕ Θ) (t : T) :
    (∑ u, W t u) * (1 - A.avgLoss s (normalized (hW t)) x y) =
      ∑ u, A.addBond s W x y t u := by
  have h : 0 < ∑ u, W t u := sum_pos (fun u _ => hW t u) univ_nonempty
  simp only [avgLoss, normalized, addBond, bond, mul_sub, mul_one, sum_sub_distrib, mul_sum]
  refine congrArg ((∑ u, W t u) - ·) (sum_congr rfl fun u _ => ?_)
  rw [← mul_assoc, mul_div_cancel₀ _ h.ne']

private lemma pairInc_eq (hW : ∀ t u, 0 < W t u)
    (hz : ∀ t, 0 < (∑ u, W t u) ^ m) (i j : I) :
    A.pairInc s P m W i j = Real.log (∑ t, (P.tilt hz).p t *
      (1 - A.avgLoss s (normalized (hW t)) (.inl i) (.inl j)) ^ m) := by
  have hb (t : T) : 0 < 1 - A.avgLoss s (normalized (hW t)) (.inl i) (.inl j) :=
    sub_pos.mpr ((A.avgLoss_bounds _ _ _ _).2.trans_lt A.r1)
  rw [P.log_tilt hz (fun t => Real.rpow_pos_of_pos (hb t) m)]
  have he (t : T) : (∑ u, W t u) ^ m *
      (1 - A.avgLoss s (normalized (hW t)) (.inl i) (.inl j)) ^ m =
      (∑ u, A.addBond s W (.inl i) (.inl j) t u) ^ m := by
    rw [← Real.mul_rpow (sum_nonneg fun u _ => (hW t u).le) (hb t).le,
      A.tilted_kernel s hW]
  simp only [he, pairInc, logMoment]

variable [Fintype Θ] (p : Law Θ)

private lemma siteInc_eq (hW : ∀ t u, 0 < W t u)
    (hz : ∀ t, 0 < (∑ u, W t u) ^ m) (i : I) :
    A.siteInc s P p m W i = Real.log (∑ t, (P.tilt hz).p t *
      ∑ a, p.p a * (1 - A.avgLoss s (normalized (hW t)) (.inl i) (.inr a)) ^ m) := by
  have hb (t : T) (a : Θ) : 0 < 1 - A.avgLoss s (normalized (hW t)) (.inl i) (.inr a) :=
    sub_pos.mpr ((A.avgLoss_bounds _ _ _ _).2.trans_lt A.r1)
  rw [P.log_tilt hz (fun t => p.pos (fun a => Real.rpow_pos_of_pos (hb t a) m))]
  unfold siteInc logMoment
  congr 2
  refine sum_congr rfl fun t _ => congrArg (P.p t * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm ((∑ u, W t u) ^ m), ← Real.mul_rpow
    (sum_nonneg fun u _ => (hW t u).le) (hb t a).le, A.tilted_kernel s hW]

omit [Nonempty U] [Fintype Θ] in
private lemma log_bounds {x : ℝ} (hx : (1 - A.r) ^ m ≤ x ∧ x ≤ 1) :
    -A.cost m ≤ Real.log x ∧ Real.log x ≤ 0 := by
  have hp := Real.rpow_pos_of_pos (sub_pos.mpr A.r1) m
  rw [cost, neg_neg]
  exact ⟨Real.log_le_log hp hx.1, Real.log_nonpos (hp.le.trans hx.1) hx.2⟩

omit [Fintype Θ] in
lemma pairInc_bounds (hm : 0 < m) (hW : ∀ t u, 0 < W t u) (i j : I) :
    -A.cost m ≤ A.pairInc s P m W i j ∧ A.pairInc s P m W i j ≤ 0 := by
  have hz (t : T) : 0 < (∑ u, W t u) ^ m :=
    Real.rpow_pos_of_pos (sum_pos (fun u _ => hW t u) univ_nonempty) _
  rw [A.pairInc_eq s P hW hz]
  exact A.log_bounds ((P.tilt hz).bounds fun _ => A.pow_bounds _ _ _ _ hm)

lemma siteInc_bounds (hm : 0 < m) (hW : ∀ t u, 0 < W t u) (i : I) :
    -A.cost m ≤ A.siteInc s P p m W i ∧ A.siteInc s P p m W i ≤ 0 := by
  have hz (t : T) : 0 < (∑ u, W t u) ^ m :=
    Real.rpow_pos_of_pos (sum_pos (fun u _ => hW t u) univ_nonempty) _
  rw [A.siteInc_eq s P p hW hz]
  exact A.log_bounds ((P.tilt hz).bounds fun _ => p.bounds fun _ => A.pow_bounds _ _ _ _ hm)

/-- The one-step comparison for a fixed partial graph and any list of free sites. -/
theorem compare_increments [Fintype I] (hm : 0 < m) (hm1 : m < 1)
    (hW : ∀ t u, 0 < W t u) :
    ∑ i, ∑ j, A.pairInc s P m W i j + (Fintype.card I : ℝ) ^ 2 * A.correction p m ≤
      2 * Fintype.card I * ∑ i, A.siteInc s P p m W i := by
  have hz (t : T) : 0 < (∑ u, W t u) ^ m :=
    Real.rpow_pos_of_pos (sum_pos (fun u _ => hW t u) univ_nonempty) _
  let R := P.tilt hz
  let x := fun t => A.avgLoss s (normalized (hW t))
  have hk := interpolation_kernel_inequality hm hm1 A.r1 R.nonneg R.total p.nonneg p.total
    (x := x) (fun _ => A.avgLoss_psd _ _) (fun _ _ _ => (A.avgLoss_bounds _ _ _ _).1)
    (fun _ _ _ => (A.avgLoss_bounds _ _ _ _).2)
  have he : (∑ t, R.p t * ∑ a, ∑ b, p.p a * p.p b * (1 - x t (.inr a) (.inr b)) ^ m) =
      ∑ a, ∑ b, p.p a * p.p b * A.bond (.inr a) (.inr b) ^ m := by
    simp only [x, avgLoss_fields, ← sum_mul, R.total, one_mul, bond]
  rw [he] at hk
  simp only [A.pairInc_eq s P hW hz, A.siteInc_eq s P p hW hz]
  exact hk

end Model
end Papers.arxiv_2610_40510.Interpolation
