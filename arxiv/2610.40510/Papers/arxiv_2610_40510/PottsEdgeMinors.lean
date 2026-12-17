module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsCorrelations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted minors of the edge-color distribution

For two independently sampled oriented edges, crossing their heads exchanges the
positive and negative terms of a weighted minor of the empirical distribution.
The sum of squared minors is thus twice an expectation over ordered pairs of stubs.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n} {i j : RegHalfEdge d n}

/-- Endpoint colors of two oriented edges. -/
abbrev Colors (q : ℕ) := (Fin q × Fin q) × (Fin q × Fin q)

/-- Keep the tails and exchange the heads. -/
@[expose] def cross (p : Colors q) : Colors q := ((p.1.1, p.2.2), (p.2.1, p.1.2))

lemma cross_cross (p : Colors q) : cross (cross p) = p := rfl

/-- Product of two entries of the empirical edge distribution. -/
@[expose] noncomputable def pairMass (Q : Fin q → Fin q → ℝ) (p : Colors q) : ℝ :=
  Q p.1.1 p.1.2 * Q p.2.1 p.2.2

/-- Cross-multiplied minor of the matrix with entries `Q a b / K β a b`. -/
@[expose] noncomputable def minor (β : ℝ) (Q : Fin q → Fin q → ℝ) (p : Colors q) : ℝ :=
  pairMass Q p * pairMass (K β) (cross p) - pairMass Q (cross p) * pairMass (K β) p

/-- Total squared residual for rank one after removing the physical edge factor. -/
@[expose] noncomputable def residual (β : ℝ) (Q : Fin q → Fin q → ℝ) : ℝ :=
  ∑ p : Colors q, minor β Q p ^ 2

lemma residual_nonneg (β : ℝ) (Q : Fin q → Fin q → ℝ) : 0 ≤ residual β Q :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma minor_cross (β : ℝ) (Q : Fin q → Fin q → ℝ) (p : Colors q) :
    minor β Q (cross p) = -minor β Q p := by
  rw [minor, minor, cross_cross, neg_sub]

lemma residual_expand (β : ℝ) (Q : Fin q → Fin q → ℝ) :
    residual β Q = 2 * ∑ p : Colors q,
      pairMass Q p * (pairMass (K β) (cross p) * minor β Q p) := by
  let f (p : Colors q) := pairMass Q p * (pairMass (K β) (cross p) * minor β Q p)
  have hsum : ∑ p, f (cross p) = ∑ p, f p :=
    Fintype.sum_equiv (Equiv.mk cross cross cross_cross cross_cross) _ _ fun _ => rfl
  change residual β Q = 2 * ∑ p, f p
  rw [residual, two_mul, ← hsum]
  conv_rhs => lhs; rw [hsum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold f
  rw [cross_cross, minor_cross, minor]
  ring

private lemma prod_bounds {x y : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (k : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x * y ∧ x * y ≤ 1 :=
  ⟨mul_nonneg h.1 k.1, (mul_le_of_le_one_right h.1 k.2).trans h.2⟩

lemma pairMass_K_bounds (hb : 0 < β) (hb1 : β ≤ 1) (p : Colors q) :
    0 ≤ pairMass (K β) p ∧ pairMass (K β) p ≤ 1 :=
  prod_bounds ⟨(K_bounds hb hb1 _ _).2.2.le, (K_bounds hb hb1 _ _).2.1⟩
    ⟨(K_bounds hb hb1 _ _).2.2.le, (K_bounds hb hb1 _ _).2.1⟩

lemma minor_bound (hb : 0 < β) (hb1 : β ≤ 1) (g : RegPairing d n)
    (σ : Fin n → Fin q) (p : Colors q) : |minor β (edgeColorFreq g σ) p| ≤ 1 := by
  have hm (x : Colors q) : 0 ≤ pairMass (edgeColorFreq g σ) x ∧
      pairMass (edgeColorFreq g σ) x ≤ 1 :=
    prod_bounds (edgeColorFreq_bounds g σ _ _) (edgeColorFreq_bounds g σ _ _)
  rw [minor, abs_sub_le_iff]
  have h1 := prod_bounds (hm p) (pairMass_K_bounds hb hb1 (cross p))
  have h2 := prod_bounds (hm (cross p)) (pairMass_K_bounds hb hb1 p)
  constructor <;> linarith

private lemma prod_diff {x y z w r : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (h1 : |x - z| ≤ r) (h2 : |y - w| ≤ r) : |x * y - z * w| ≤ 2 * r := by
  rw [show x * y - z * w = x * (y - w) + (x - z) * w by ring, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans h2
  · rw [abs_mul, abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw.2).trans h1

lemma switch_minor (hb : 0 < β) (hb1 : β ≤ 1) (hg : SimpleGraph.IsPairing g)
    (hi : g i ≠ j) (σ : Fin n → Fin q) (p : Colors q) :
    |minor β (edgeColorFreq (switchPairing g i j) σ) p - minor β (edgeColorFreq g σ) p| ≤
      16 / ((d * n : ℕ) : ℝ) := by
  let Q := edgeColorFreq g σ
  let Q' := edgeColorFreq (switchPairing g i j) σ
  have h (x y : Colors q) :
      |(pairMass Q' x - pairMass Q x) * pairMass (K β) y| ≤
        2 * (4 / ((d * n : ℕ) : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (pairMass_K_bounds hb hb1 y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pairMass_K_bounds hb hb1 y).2).trans
      (prod_diff (edgeColorFreq_bounds (switchPairing g i j) σ _ _)
        (edgeColorFreq_bounds g σ _ _) (switch_freq hg hi σ _ _) (switch_freq hg hi σ _ _))
  rw [minor, minor, sub_sub_sub_comm, ← sub_mul, ← sub_mul]
  refine (abs_sub _ _).trans ((add_le_add (h p (cross p)) (h (cross p) p)).trans_eq ?_)
  ring

/-- Colors on the edge directed out of a stub. -/
@[expose] def edgeColors (g : RegPairing d n) (σ : Fin n → Fin q)
    (i : RegHalfEdge d n) : Fin q × Fin q := (σ i.1, σ (g i).1)

lemma edgeColors_switch (hg : SimpleGraph.IsPairing g) (hi : g i ≠ j)
    (σ : Fin n → Fin q) :
    (edgeColors (switchPairing g i j) σ i, edgeColors (switchPairing g i j) σ j) =
      cross (edgeColors g σ i, edgeColors g σ j) := by
  simp only [edgeColors, (switchPairing_apply hg hi).1, (switchPairing_apply hg hi).2.1, cross]

private lemma avg_edge (g : RegPairing d n) (σ : Fin n → Fin q) (f : Fin q × Fin q → ℝ) :
    (∑ i, f (edgeColors g σ i)) / ((d * n : ℕ) : ℝ) =
      ∑ x, edgeColorFreq g σ x.1 x.2 * f x := by
  rw [← sum_fiberwise_of_maps_to (g := edgeColors g σ) (t := univ) (fun _ _ => mem_univ _),
    sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => f x) (fun i hi => congrArg f (mem_filter.mp hi).2),
    sum_const, nsmul_eq_mul, edgeColorFreq, halfEdgeEdgeCount, div_mul_eq_mul_div]
  congr 3

lemma avg_edges (g : RegPairing d n) (σ : Fin n → Fin q) (f : Colors q → ℝ) :
    stubMean (fun i j => f (edgeColors g σ i, edgeColors g σ j)) =
      ∑ p : Colors q, pairMass (edgeColorFreq g σ) p * f p := by
  rw [stubMean, sq, ← div_div]
  have h (i) := avg_edge g σ (fun x => f (edgeColors g σ i, x))
  rw [sum_div]
  simp_rw [h]
  rw [avg_edge g σ (fun x => ∑ y, edgeColorFreq g σ y.1 y.2 * f (x, y))]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [pairMass, mul_sum, mul_assoc]

end Papers.arxiv_2610_40510.PottsEntropy
