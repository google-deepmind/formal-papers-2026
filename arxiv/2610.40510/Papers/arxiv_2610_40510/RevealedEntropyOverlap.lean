module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyCompare

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Exponential Overlap Bound (Section 5.2, Lemma 5.6)

Proves **Lemma 5.6** (`lem:exponential-overlap`, Section 5.2) conditionally on the revealed-entropy
upper bound of **Lemma 4.20** for Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Elementary Bernstein inequality (`exp u ≤ 1 + u + u²` for `u ≤ 1` and finite product-space
   two-sided exponential tail `pi_bounded_sum_abs_tail`).
2. `exponential_overlap_of_revealed_entropy`: under `SafeBetheKernel`,
   `UniqueVariationalMaximizer`, and the Lemma 4.20 revealed-entropy bound,
   `𝔼_{ℚ_n}[μ_G^{⊗2}(‖ρ(σ, σ') - π ⊗ π‖_∞ > η)] ≤ exp(-c n)` for all sufficiently large
   admissible `n`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section OverlapFromRevealedEntropy

/-- Elementary Bernstein exponential bound: `exp u ≤ 1 + u + u²` for all `u ≤ 1`. -/
private lemma exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  let h : ℝ → ℝ := fun x => Real.exp (-x) * (1 + x + x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt h (Real.exp (-x) * (x * (1 - x))) x := fun x => by
    have d1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have d2 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2) (1 + 2 * x) x := by
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := (hasDerivAt_id x).const_add 1
      have hb : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1) * 1) x :=
        (hasDerivAt_id x).pow 2
      simpa using ha.fun_add hb
    convert d1.mul d2 using 1; ring
  have hge1 : 1 ≤ h u := by
    have h0 : h 0 = 1 := by simp [h]
    rcases le_total 0 u with hu0 | hu0
    · have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).hasDerivWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hx'.1 (by linarith [hx'.2])))
      exact h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu⟩ hu0
    · have hanti : AntitoneOn h (Set.Iic (0 : ℝ)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).hasDerivWithinAt)
          (fun x hx => by
            have hx' : x ≤ 0 := interior_subset hx
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (mul_nonpos_of_nonpos_of_nonneg hx' (by linarith)))
      exact h0 ▸ hanti hu0 le_rfl hu0
  have hmul := mul_le_mul_of_nonneg_left hge1 (Real.exp_pos u).le
  have hsimp : Real.exp u * h u = 1 + u + u ^ 2 := by
    dsimp only [h]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- Finite product-space two-sided Bernstein tail inequality for bounded mean-zero variables. -/
theorem pi_bounded_sum_abs_tail {n : ℕ} {α : Type*} [Fintype α]
    {w : Fin n → α → ℝ} (hw_nn : ∀ v x, 0 ≤ w v x) (hw_sum : ∀ v, ∑ x : α, w v x = 1)
    {X : Fin n → α → ℝ} (hX_bd : ∀ v x, |X v x| ≤ 1)
    (hX_mean : ∀ v, ∑ x : α, w v x * X v x = 0)
    {σsq lam t : ℝ} (hX_var : ∀ v, ∑ x : α, w v x * (X v x) ^ 2 ≤ σsq)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → α => t ≤ |∑ v : Fin n, X v (y v)|),
        (∏ v : Fin n, w v (y v)) ≤
      2 * Real.exp (-lam * t + (n : ℝ) * lam ^ 2 * σsq) := by
  have hone_side : ∀ (Y : Fin n → α → ℝ), (∀ v x, |Y v x| ≤ 1) →
      (∀ v, ∑ x : α, w v x * Y v x = 0) →
      (∀ v, ∑ x : α, w v x * (Y v x) ^ 2 ≤ σsq) →
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → α => t ≤ ∑ v : Fin n, Y v (y v)),
          (∏ v : Fin n, w v (y v)) ≤
        Real.exp (-lam * t + (n : ℝ) * lam ^ 2 * σsq) := fun Y hYb hYm hYv => by
    have hmgf_v : ∀ v : Fin n,
        ∑ x : α, w v x * Real.exp (lam * Y v x) ≤ Real.exp (lam ^ 2 * σsq) := fun v => by
      have h1 : ∑ x : α, w v x * Real.exp (lam * Y v x) ≤
          ∑ x : α, w v x * (1 + lam * Y v x + (lam * Y v x) ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (exp_le_one_add_add_sq (by
            have := (abs_le.mp (hYb v x)).2; nlinarith)) (hw_nn v x)
      have h2 : ∑ x : α, w v x * (1 + lam * Y v x + (lam * Y v x) ^ 2) ≤ 1 + lam ^ 2 * σsq := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw_sum v]
        have hlin : ∑ x : α, w v x * (lam * Y v x) = 0 := by
          rw [show (∑ x : α, w v x * (lam * Y v x)) = lam * ∑ x : α, w v x * Y v x by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hYm v, mul_zero]
        have hquad : ∑ x : α, w v x * (lam * Y v x) ^ 2 ≤ lam ^ 2 * σsq := by
          rw [show (∑ x : α, w v x * (lam * Y v x) ^ 2) = lam ^ 2 * ∑ x : α, w v x * (Y v x) ^ 2 by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
          exact mul_le_mul_of_nonneg_left (hYv v) (sq_nonneg lam)
        linarith
      exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (lam ^ 2 * σsq)]))
    have hmgf : ∑ y : Fin n → α, (∏ v : Fin n, w v (y v)) * Real.exp (lam * ∑ v, Y v (y v)) ≤
        Real.exp ((n : ℝ) * lam ^ 2 * σsq) := by
      have hfac : ∑ y : Fin n → α, (∏ v : Fin n, w v (y v)) * Real.exp (lam * ∑ v, Y v (y v)) =
          ∏ v : Fin n, ∑ x : α, w v x * Real.exp (lam * Y v x) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      rw [hfac]
      calc ∏ v : Fin n, ∑ x : α, w v x * Real.exp (lam * Y v x)
          ≤ ∏ _v : Fin n, Real.exp (lam ^ 2 * σsq) :=
            Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun x _ =>
              mul_nonneg (hw_nn v x) (Real.exp_pos _).le) fun v _ => hmgf_v v
        _ = Real.exp ((n : ℝ) * lam ^ 2 * σsq) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; ring
    have hmarkov : Real.exp (lam * t) *
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → α => t ≤ ∑ v : Fin n, Y v (y v)),
          (∏ v : Fin n, w v (y v)) ≤
        ∑ y : Fin n → α, (∏ v : Fin n, w v (y v)) * Real.exp (lam * ∑ v, Y v (y v)) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun y hy => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2 hlam0.le))
          (Finset.prod_nonneg fun v _ => hw_nn v (y v))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
          mul_nonneg (Finset.prod_nonneg fun v _ => hw_nn v (y v)) (Real.exp_pos _).le)
    have hcomb := hmarkov.trans hmgf
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-lam * t)).le
    rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul,
      ← Real.exp_add] at hmul
    exact hmul
  have h1 := hone_side X hX_bd hX_mean hX_var
  have h2 := hone_side (fun v x => -X v x) (fun v x => by simpa using hX_bd v x)
    (fun v => by simp [mul_neg, hX_mean v]) (fun v => by simpa using hX_var v)
  have hunion : ∑ y ∈ Finset.univ.filter (fun y : Fin n → α => t ≤ |∑ v : Fin n, X v (y v)|),
      (∏ v : Fin n, w v (y v)) ≤
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → α => t ≤ ∑ v : Fin n, X v (y v)),
        (∏ v : Fin n, w v (y v))) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → α => t ≤ ∑ v : Fin n, (-X v (y v))),
        (∏ v : Fin n, w v (y v))) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hnn : 0 ≤ ∏ v : Fin n, w v (y v) := Finset.prod_nonneg fun v _ => hw_nn v (y v)
    by_cases habs : t ≤ |∑ v : Fin n, X v (y v)|
    · simp only [habs, ↓reduceIte]
      rcases le_total 0 (∑ v : Fin n, X v (y v)) with h0 | h0
      · have hp : t ≤ ∑ v : Fin n, X v (y v) := by rwa [abs_of_nonneg h0] at habs
        simp only [hp, ↓reduceIte]; split_ifs <;> linarith
      · have hn : t ≤ ∑ v : Fin n, -X v (y v) := by
          rw [Finset.sum_neg_distrib]; rwa [abs_of_nonpos h0] at habs
        simp only [hn, ↓reduceIte]; split_ifs <;> linarith
    · simp only [habs, ↓reduceIte]; split_ifs <;> linarith
  linarith

private def overlapRevealEvent {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (t s η' : ℝ) (ξ : Fin n → Bool) (σ σ' : Fin n → Ω) : Prop :=
  ∃ a c : Ω, s * η' * (n : ℝ) / 2 ≤
    |∑ v : Fin n, if ξ v = true then
      ((if σ v = a ∧ σ' v = c then (1 : ℝ) else 0) -
        (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0|

open Classical in
private lemma overlap_piece1 {n : ℕ} (hn1 : 1 ≤ n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t s η' : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hη'_pos : 0 < η') (hη'_le1 : η' ≤ 1)
    (σ σ' : Fin n → Ω)
    (hbad : ∃ a c : Ω, η' < |empiricalOverlap σ σ' a c -
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re|) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Bool =>
        ¬ overlapRevealEvent bk t s η' ξ σ σ'),
      (∏ v : Fin n, if ξ v = true then s else 1 - s) ≤
      2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨a, c, hac⟩ := hbad
  let y : Fin n → ℝ := fun v =>
    (if σ v = a ∧ σ' v = c then (1 : ℝ) else 0) - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re
  have hy_bd : ∀ v, |y v| ≤ 1 := fun v => by
    have hπ1 : 0 ≤ (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re :=
      mul_nonneg (hk.π_nonneg a) (hk.π_nonneg c)
    have hπ2 : (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re ≤ 1 := by
      nlinarith [hk.π_le_one a, hk.π_nonneg c, hk.π_le_one c]
    dsimp only [y]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hsum_y : |∑ v : Fin n, y v| > η' * (n : ℝ) := by
    have heq : ∑ v : Fin n, y v =
        (n : ℝ) * (empiricalOverlap σ σ' a c - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) := by
      simp only [y, empiricalOverlap, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, one_div]
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos hn_pos, mul_comm]
    exact mul_lt_mul_of_pos_right hac hn_pos
  let X : Fin n → Bool → ℝ := fun v bb => ((if bb = true then (1 : ℝ) else 0) - s) * y v
  have hsub : Finset.univ.filter (fun ξ : Fin n → Bool =>
        ¬ overlapRevealEvent bk t s η' ξ σ σ') ⊆
      Finset.univ.filter (fun ξ : Fin n → Bool =>
        s * η' * (n : ℝ) / 2 ≤ |∑ v, X v (ξ v)|) := by
    intro ξ hξ
    have hnotH : ¬ overlapRevealEvent bk t s η' ξ σ σ' := (Finset.mem_filter.mp hξ).2
    have hlt : |∑ v : Fin n, if ξ v = true then y v else 0| < s * η' * (n : ℝ) / 2 := by
      by_contra hge; push Not at hge; exact hnotH ⟨a, c, hge⟩
    have hXeq : ∑ v : Fin n, X v (ξ v) =
        (∑ v : Fin n, if ξ v = true then y v else 0) - s * ∑ v : Fin n, y v := by
      simp only [X, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun v _ => by cases ξ v <;> simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hXeq]
    have htri := abs_sub_abs_le_abs_sub (s * ∑ v, y v) (∑ v, if ξ v = true then y v else 0)
    rw [abs_sub_comm, abs_mul, abs_of_pos hs0] at htri
    have hsy : s * (η' * (n : ℝ)) < s * |∑ v, y v| := mul_lt_mul_of_pos_left hsum_y hs0
    linarith
  have hbern := pi_bounded_sum_abs_tail (n := n) (α := Bool)
    (w := fun _ bb => if bb = true then s else 1 - s)
    (fun _ bb => by cases bb <;> simp <;> linarith)
    (fun _ => by simp)
    (X := X)
    (fun v bb => by
      rw [abs_mul]
      have h1 : |(if bb = true then (1 : ℝ) else 0) - s| ≤ 1 := by
        cases bb <;> simp only [↓reduceIte, Bool.false_eq_true, zero_sub, abs_neg] <;>
          rw [abs_le] <;> constructor <;> linarith
      nlinarith [hy_bd v, abs_nonneg ((if bb = true then (1 : ℝ) else 0) - s), abs_nonneg (y v)])
    (fun v => by simp [X]; ring)
    (σsq := s)
    (fun v => by
      have hsq : y v ^ 2 ≤ 1 := by nlinarith [sq_abs (y v), hy_bd v, abs_nonneg (y v)]
      have heq : ∑ bb : Bool, (if bb = true then s else 1 - s) * (X v bb) ^ 2 =
          s * (1 - s) * y v ^ 2 := by simp [X]; ring
      rw [heq]; nlinarith [sq_nonneg (y v), sq_nonneg s])
    (lam := η' / 4) (by positivity) (by linarith) (t := s * η' * (n : ℝ) / 2)
  have hexp_eq : -(η' / 4) * (s * η' * (n : ℝ) / 2) + (n : ℝ) * (η' / 4) ^ 2 * s =
      -(s * η' ^ 2 / 16) * (n : ℝ) := by ring
  rw [hexp_eq] at hbern
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ξ _ _ =>
    Finset.prod_nonneg fun v _ => by cases ξ v <;> simp <;> linarith).trans hbern

open Classical in
private lemma overlap_piece2 {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t s η' : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hη'_pos : 0 < η') (hη'_le1 : η' ≤ 1) :
    ∑ ξ : Fin n → Bool, (∏ v : Fin n, if ξ v = true then s else 1 - s) *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if overlapRevealEvent bk t s η' ξ σ σ' then (1 : ℝ) else 0) ≤
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := by
  let α := Bool × Ω × Ω
  let w3 : Fin n → α → ℝ := fun _ p =>
    (if p.1 = true then s else 1 - s) * (bk.π (t : ℂ) p.2.1).re * (bk.π (t : ℂ) p.2.2).re
  have hw3_nn : ∀ v p, 0 ≤ w3 v p := fun _ p =>
    mul_nonneg (mul_nonneg (by cases p.1 <;> simp <;> linarith) (hk.π_nonneg _)) (hk.π_nonneg _)
  have hw3_sum : ∀ v, ∑ p : α, w3 v p = 1 := fun v => by
    calc ∑ p : α, w3 v p
        = ∑ b : Bool, ∑ a : Ω, ∑ c : Ω,
            ((if b = true then s else 1 - s) * (bk.π (t : ℂ) a).re) * (bk.π (t : ℂ) c).re := by
          simp only [w3, α]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      _ = ∑ b : Bool, ∑ a : Ω, (if b = true then s else 1 - s) * (bk.π (t : ℂ) a).re :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [← Finset.mul_sum, hk.π_sum, mul_one]
      _ = ∑ b : Bool, (if b = true then s else 1 - s) :=
          Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, hk.π_sum, mul_one]
      _ = 1 := by simp
  let enc : (Fin n → Bool) × (Fin n → Ω) × (Fin n → Ω) ≃ (Fin n → α) :=
    { toFun := fun q v => (q.1 v, q.2.1 v, q.2.2 v)
      invFun := fun y => (fun v => (y v).1, fun v => (y v).2.1, fun v => (y v).2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hreidx : ∑ ξ : Fin n → Bool, (∏ v : Fin n, if ξ v = true then s else 1 - s) *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if overlapRevealEvent bk t s η' ξ σ σ' then (1 : ℝ) else 0) =
      ∑ y : Fin n → α, (∏ v : Fin n, w3 v (y v)) *
        (if overlapRevealEvent bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
            (fun v => (y v).2.2) then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp enc]
    simp only [Fintype.sum_prod_type, enc, Equiv.coe_fn_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun σ' _ => ?_
    have hprod : (∏ v : Fin n, w3 v (ξ v, σ v, σ' v)) =
        (∏ v : Fin n, if ξ v = true then s else 1 - s) *
          (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
          (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) := by
      simp only [w3, Finset.prod_mul_distrib]
    rw [hprod]; ring
  rw [hreidx]
  have hunion : ∀ y : Fin n → α,
      (if overlapRevealEvent bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
          (fun v => (y v).2.2) then (1 : ℝ) else 0) ≤
      ∑ a : Ω, ∑ c : Ω, if s * η' * (n : ℝ) / 2 ≤
        |∑ v : Fin n, if (y v).1 = true then
          ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0| then (1 : ℝ) else 0 := fun y => by
    let ind : Ω → Ω → ℝ := fun a c =>
      if s * η' * (n : ℝ) / 2 ≤
        |∑ v : Fin n, if (y v).1 = true then
          ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0| then 1 else 0
    have hind_nn : ∀ a c : Ω, 0 ≤ ind a c := fun a c => by
      dsimp only [ind]; split_ifs <;> positivity
    change _ ≤ ∑ a : Ω, ∑ c : Ω, ind a c
    by_cases hH : overlapRevealEvent bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
        (fun v => (y v).2.2)
    · simp only [hH, ↓reduceIte]
      obtain ⟨a, c, hac⟩ := hH
      have h1 : (1 : ℝ) = ind a c := by simp [ind, hac]
      rw [h1]
      have hle1 : ind a c ≤ ∑ c' : Ω, ind a c' :=
        Finset.single_le_sum (fun c' _ => hind_nn a c') (Finset.mem_univ c)
      have hle2 : ∑ c' : Ω, ind a c' ≤ ∑ a' : Ω, ∑ c' : Ω, ind a' c' :=
        Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun c' _ => hind_nn a' c')
          (Finset.mem_univ a)
      exact hle1.trans hle2
    · simp only [hH, ↓reduceIte]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => hind_nn a c
  have hsingle : ∀ a c : Ω,
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → α =>
        s * η' * (n : ℝ) / 2 ≤ |∑ v : Fin n, if (y v).1 = true then
          ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0|),
        ∏ v : Fin n, w3 v (y v) ≤ 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := fun a c => by
    let X : Fin n → α → ℝ := fun _ p => if p.1 = true then
      (if p.2.1 = a ∧ p.2.2 = c then (1 : ℝ) else 0) -
        (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re else 0
    have hπac1 : 0 ≤ (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re :=
      mul_nonneg (hk.π_nonneg a) (hk.π_nonneg c)
    have hπac2 : (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re ≤ 1 := by
      nlinarith [hk.π_le_one a, hk.π_nonneg c, hk.π_le_one c]
    have hbern := pi_bounded_sum_abs_tail (n := n) (α := α) hw3_nn hw3_sum (X := X)
      (fun _ p => by dsimp only [X]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
      (fun _ => by
        simp only [w3, X, α, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
          Bool.false_eq_true, mul_zero, Finset.sum_const_zero, add_zero]
        have hsum1 : ∑ a' : Ω, ∑ c' : Ω,
            s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
              ((if a' = a ∧ c' = c then (1 : ℝ) else 0) -
                (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) =
            s * ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re *
                ((∑ a' : Ω, (bk.π (t : ℂ) a').re) * ∑ c' : Ω, (bk.π (t : ℂ) c').re)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hA : ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
              (if a' = a ∧ c' = c then (1 : ℝ) else 0) =
              s * ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) := by
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single c]
              · simp [mul_assoc]
              · intro c' _ hc'; simp [hc']
              · intro hc; exact absurd (Finset.mem_univ c) hc
            · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have hB : ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
              ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) =
              s * ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re *
                ((∑ a' : Ω, (bk.π (t : ℂ) a').re) * ∑ c' : Ω, (bk.π (t : ℂ) c').re)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring
          rw [hA, hB]
        rw [hsum1, hk.π_sum, mul_one, mul_one, sub_self, mul_zero])
      (σsq := s)
      (fun _ => by
        simp only [w3, X, α, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
          Bool.false_eq_true, sq, mul_zero, Finset.sum_const_zero, add_zero]
        calc ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
                (((if a' = a ∧ c' = c then (1 : ℝ) else 0) -
                  (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) *
                ((if a' = a ∧ c' = c then (1 : ℝ) else 0) -
                  (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re))
            ≤ ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re * 1 :=
              Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun c' _ => by
                refine mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (mul_nonneg hs0.le (hk.π_nonneg _)) (hk.π_nonneg _))
                split_ifs <;> nlinarith
          _ = s := by
              simp_rw [mul_one, ← Finset.mul_sum, hk.π_sum, mul_one,
                ← Finset.mul_sum, hk.π_sum, mul_one])
      (lam := η' / 4) (by positivity) (by linarith) (t := s * η' * (n : ℝ) / 2)
    have hexp_eq : -(η' / 4) * (s * η' * (n : ℝ) / 2) + (n : ℝ) * (η' / 4) ^ 2 * s =
        -(s * η' ^ 2 / 16) * (n : ℝ) := by ring
    rwa [hexp_eq] at hbern
  calc ∑ y : Fin n → α, (∏ v : Fin n, w3 v (y v)) *
          (if overlapRevealEvent bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
              (fun v => (y v).2.2) then (1 : ℝ) else 0)
      ≤ ∑ a : Ω, ∑ c : Ω, ∑ y ∈ Finset.univ.filter (fun y : Fin n → α =>
          s * η' * (n : ℝ) / 2 ≤ |∑ v : Fin n, if (y v).1 = true then
            ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0|),
          ∏ v : Fin n, w3 v (y v) := by
        refine (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hunion y)
            (Finset.prod_nonneg fun v _ => hw3_nn v (y v))).trans ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun y _ => by split_ifs <;> simp
    _ ≤ ∑ _a : Ω, ∑ _c : Ω, 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hsingle a c
    _ = 2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
private lemma overlap_piece3 {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t s η' b : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (ξ : Fin n → Bool) :
    ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
        (if overlapRevealEvent bk t s η' ξ σ σ' ∧
            pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
              b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
    Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
        (if overlapRevealEvent bk t s η' ξ σ σ' then (1 : ℝ) else 0) := by
  have hZ_pos : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  have hμ_nn : ∀ σ : Fin n → Ω, 0 ≤ partialGibbsProb bk g t σ := fun σ => by
    simp only [partialGibbsProb, hZ_pos.ne', ↓reduceIte]
    exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZ_pos.le
  let Valid : Finset (Fin n → Option Ω) :=
    Finset.univ.filter fun m => ∀ v : Fin n, (m v).isSome ↔ ξ v = true
  have hmask_valid : ∀ σ, revealMask ξ σ ∈ Valid := fun σ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by cases h : ξ v <;> simp [revealMask, h]⟩
  let Hm (m m' : Fin n → Option Ω) : Prop :=
    ∃ a c : Ω, s * η' * (n : ℝ) / 2 ≤
      |∑ v : Fin n, (match m v, m' v with
        | some x, some y =>
          (if x = a ∧ y = c then (1 : ℝ) else 0) - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re
        | _, _ => 0)|
  have hH_mask : ∀ σ σ',
      overlapRevealEvent bk t s η' ξ σ σ' ↔ Hm (revealMask ξ σ) (revealMask ξ σ') := fun σ σ' => by
    simp only [overlapRevealEvent, Hm, revealMask]
    refine exists_congr fun a => exists_congr fun c => ?_
    have heq : ∀ v : Fin n,
        (if ξ v = true then ((if σ v = a ∧ σ' v = c then (1 : ℝ) else 0) -
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0) =
        match (if ξ v = true then some (σ v) else none),
              (if ξ v = true then some (σ' v) else none) with
        | some x, some y =>
          (if x = a ∧ y = c then (1 : ℝ) else 0) - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re
        | _, _ => 0 := fun v => by cases ξ v <;> simp
    simp_rw [heq]
  have hmask_prior_eq : ∀ m ∈ Valid,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) = maskPrior bk t m := fun m hm => by
    have hprod := Fintype.prod_sum (fun (v : Fin n) (a : Ω) =>
      if (if ξ v = true then some a else none) = m v then (bk.π (t : ℂ) a).re else 0)
    have hlhs : (∏ v : Fin n, ∑ a : Ω,
        if (if ξ v = true then some a else none) = m v then (bk.π (t : ℂ) a).re else 0) =
        maskPrior bk t m := Finset.prod_congr rfl fun v _ => by
      by_cases hξ : ξ v = true
      · have his : (m v).isSome = true := ((Finset.mem_filter.mp hm).2 v).mpr hξ
        cases hmv : m v with
        | none => simp [hmv] at his
        | some b => simp [hξ]
      · have hnone : m v = none := Option.not_isSome_iff_eq_none.mp fun hs =>
          hξ (((Finset.mem_filter.mp hm).2 v).mp hs)
        simpa [hξ, hnone] using hk.π_sum
    rw [hlhs] at hprod
    rw [hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hmeq : revealMask ξ σ = m
    · simp only [hmeq, ↓reduceIte]
      exact Finset.prod_congr rfl fun v _ => by
        have hv := congrFun hmeq v; simp [revealMask] at hv; simp [hv]
    · simp only [hmeq, ↓reduceIte]
      have hex : ∃ v, (if ξ v = true then some (σ v) else none) ≠ m v := by
        by_contra hall; push Not at hall; exact hmeq (funext hall)
      obtain ⟨v₀, hv₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])).symm
  have hll_mask : ∀ (σ : Fin n → Ω), 0 < maskProb bk g t ξ (revealMask ξ σ) →
      pinnedLogLik bk t (g, σ, ξ) =
        Real.log (maskProb bk g t ξ (revealMask ξ σ)) -
          Real.log (maskPrior bk t (revealMask ξ σ)) := fun σ hm_pos => by
    have hfilt_eq : Finset.univ.filter (fun ς : Fin n → Ω => ∀ v, ξ v = true → ς v = σ v) =
        Finset.univ.filter (fun ς : Fin n → Ω => revealMask ξ ς = revealMask ξ σ) := by
      ext ς; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, revealMask]
      exact ⟨fun h v => by by_cases hv : ξ v = true <;> simp [hv, h v],
        fun h v hv => by simpa [hv] using h v⟩
    have hpin_eq : pinnedPartitionFn bk g t σ ξ / partialPartitionFn bk g t =
        maskProb bk g t ξ (revealMask ξ σ) := by
      unfold pinnedPartitionFn maskProb
      rw [hfilt_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun ς _ => by simp [partialGibbsProb, hZ_pos.ne']
    have hpin_pos : 0 < pinnedPartitionFn bk g t σ ξ := by
      have := (div_eq_iff hZ_pos.ne').mp hpin_eq
      rw [this]; exact mul_pos hm_pos hZ_pos
    have hlog_prior : Real.log (maskPrior bk t (revealMask ξ σ)) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
          Real.log ((bk.π (t : ℂ) (σ v)).re) := by
      rw [maskPrior, Real.log_prod fun v _ => by
          cases h : ξ v <;> simp [revealMask, h, (hk.π_pos _).ne'],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by cases h : ξ v <;> simp [revealMask, h]
    unfold pinnedLogLik pinnedFreeEnergy
    rw [← hpin_eq, Real.log_div hpin_pos.ne' hZ_pos.ne', hlog_prior]; ring
  have hlhs_grp : ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
        (if overlapRevealEvent bk t s η' ξ σ σ' ∧
            pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
              b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
      ∑ m ∈ Valid, ∑ m' ∈ Valid,
        if Hm m m' then
          Real.exp (b * (n : ℝ) / 2) * (maskPrior bk t m * maskPrior bk t m')
        else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ _ => hmask_valid σ)]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ' _ => hmask_valid σ')]
    refine Finset.sum_le_sum fun m' hm' => ?_
    have hmp_nn : ∀ mm : Fin n → Option Ω, 0 ≤ maskPrior bk t mm := fun mm =>
      Finset.prod_nonneg fun v _ => by
        cases mm v with | none => norm_num | some a => exact hk.π_nonneg a
    have hmp_pos : ∀ mm : Fin n → Option Ω, 0 < maskPrior bk t mm := fun mm =>
      Finset.prod_pos fun v _ => by
        cases mm v with | none => exact zero_lt_one | some a => exact hk.π_pos a
    by_cases hH : Hm m m'
    · simp only [hH, ↓reduceIte]
      by_cases hpos : 0 < maskProb bk g t ξ m ∧ 0 < maskProb bk g t ξ m'
      · by_cases hlog : (Real.log (maskProb bk g t ξ m) - Real.log (maskPrior bk t m)) +
            (Real.log (maskProb bk g t ξ m') - Real.log (maskPrior bk t m')) ≤
            b * (n : ℝ) / 2
        · have hpr_pos : 0 < maskPrior bk t m * maskPrior bk t m' :=
            mul_pos (hmp_pos m) (hmp_pos m')
          have hle_exp : maskProb bk g t ξ m * maskProb bk g t ξ m' ≤
              Real.exp (b * (n : ℝ) / 2) * (maskPrior bk t m * maskPrior bk t m') := by
            have h1 : Real.log (maskProb bk g t ξ m * maskProb bk g t ξ m' /
                (maskPrior bk t m * maskPrior bk t m')) ≤ b * (n : ℝ) / 2 := by
              rw [Real.log_div (mul_pos hpos.1 hpos.2).ne' hpr_pos.ne',
                Real.log_mul hpos.1.ne' hpos.2.ne',
                Real.log_mul (hmp_pos m).ne' (hmp_pos m').ne']
              linarith
            have h2 := Real.exp_le_exp.mpr h1
            rw [Real.exp_log (div_pos (mul_pos hpos.1 hpos.2) hpr_pos),
              div_le_iff₀ hpr_pos] at h2
            exact h2
          calc ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
                ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
                  partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                    (if overlapRevealEvent bk t s η' ξ σ σ' ∧
                        pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                          b * (n : ℝ) / 2 then (1 : ℝ) else 0)
              ≤ ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
                  ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
                    partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' :=
                Finset.sum_le_sum fun σ' _ => Finset.sum_le_sum fun σ _ => by
                  split_ifs <;> nlinarith [mul_nonneg (hμ_nn σ) (hμ_nn σ')]
            _ = maskProb bk g t ξ m * maskProb bk g t ξ m' := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
            _ ≤ Real.exp (b * (n : ℝ) / 2) * (maskPrior bk t m * maskPrior bk t m') := hle_exp
        · have h0 : ∀ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
              ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
                partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                  (if overlapRevealEvent bk t s η' ξ σ σ' ∧
                      pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                        b * (n : ℝ) / 2 then (1 : ℝ) else 0) = 0 := by
            intro σ' hσ' σ hσ
            have hmσ : revealMask ξ σ = m := (Finset.mem_filter.mp hσ).2
            have hmσ' : revealMask ξ σ' = m' := (Finset.mem_filter.mp hσ').2
            have hll1 := hll_mask σ (hmσ.symm ▸ hpos.1)
            have hll2 := hll_mask σ' (hmσ'.symm ▸ hpos.2)
            rw [hmσ] at hll1; rw [hmσ'] at hll2
            have hnot : ¬ (overlapRevealEvent bk t s η' ξ σ σ' ∧
                pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                  b * (n : ℝ) / 2) := fun ⟨_, hle'⟩ => hlog (by linarith)
            simp [hnot]
          rw [Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ hσ => h0 σ' hσ' σ hσ]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hmp_nn m) (hmp_nn m'))
      · have h0 : ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
              partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                (if overlapRevealEvent bk t s η' ξ σ σ' ∧
                    pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                      b * (n : ℝ) / 2 then (1 : ℝ) else 0) = 0 := by
          rcases not_and_or.mp hpos with h1 | h2
          · have hm0 : maskProb bk g t ξ m = 0 :=
              le_antisymm (not_lt.mp h1) (Finset.sum_nonneg fun σ _ => hμ_nn σ)
            refine Finset.sum_eq_zero fun σ' _ => Finset.sum_eq_zero fun σ hσ => ?_
            have hσ0 : partialGibbsProb bk g t σ = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ_nn τ).mp hm0 σ hσ
            simp [hσ0]
          · have hm0 : maskProb bk g t ξ m' = 0 :=
              le_antisymm (not_lt.mp h2) (Finset.sum_nonneg fun σ _ => hμ_nn σ)
            refine Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ _ => ?_
            have hσ0 : partialGibbsProb bk g t σ' = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ_nn τ).mp hm0 σ' hσ'
            simp [hσ0]
        rw [h0]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hmp_nn m) (hmp_nn m'))
    · simp only [hH, ↓reduceIte]
      refine (Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ hσ => ?_).le
      have hnotH : ¬ overlapRevealEvent bk t s η' ξ σ σ' := by
        rw [hH_mask, (Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hσ').2]; exact hH
      simp [hnotH]
  have hrhs_grp : Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
        (if overlapRevealEvent bk t s η' ξ σ σ' then (1 : ℝ) else 0) =
      ∑ m ∈ Valid, ∑ m' ∈ Valid,
        if Hm m m' then
          Real.exp (b * (n : ℝ) / 2) * (maskPrior bk t m * maskPrior bk t m')
        else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ _ => hmask_valid σ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ' _ => hmask_valid σ'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    by_cases hH : Hm m m'
    · simp only [hH, ↓reduceIte]
      have hcond : ∀ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            overlapRevealEvent bk t s η' ξ σ σ' := fun σ' hσ' σ hσ => by
        rw [hH_mask, (Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hσ').2]; exact hH
      have h1 : ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
              (if overlapRevealEvent bk t s η' ξ σ σ' then (1 : ℝ) else 0) =
          ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) :=
        Finset.sum_congr rfl fun σ' hσ' => Finset.sum_congr rfl fun σ hσ => by
          simp [hcond σ' hσ' σ hσ]
      have h2 : ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) =
          maskPrior bk t m * maskPrior bk t m' := by
        simp_rw [← Finset.sum_mul, hmask_prior_eq m hm, ← Finset.mul_sum, hmask_prior_eq m' hm']
      rw [h1, h2]
    · simp only [hH, ↓reduceIte]
      have h0 : ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
              (if overlapRevealEvent bk t s η' ξ σ σ' then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ hσ => by
          have hnotH : ¬ overlapRevealEvent bk t s η' ξ σ σ' := by
            rw [hH_mask, (Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hσ').2]; exact hH
          simp [hnotH]
      rw [h0, mul_zero]
  exact hlhs_grp.trans_eq hrhs_grp.symm

/-- **Conditional Lemma 5.6 (`lem:exponential-overlap`, Section 5.2)**: under
`UniqueVariationalMaximizer` and the revealed-entropy upper bound of Lemma 4.20, the two-replica
empirical overlap concentrates exponentially around `π ⊗ π` under `ℚ_n`. -/
theorem exponential_overlap_of_revealed_entropy {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (huniq : UniqueVariationalMaximizer bk d t)
    (h420 : ∀ s : ℝ, 0 < s → s < 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (d * n) →
      let P := (plantedMeasure d n bk t).prod (revealMeasure n s)
      (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤
        maxRevealedBethe bk d t s + ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
        ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk y.1 t σ * partialGibbsProb bk y.1 t σ' *
            if ∃ a b : Ω, η < |empiricalOverlap σ σ' a b -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re| then (1 : ℝ) else 0)
          ∂plantedMeasure d n bk t ≤ Real.exp (-c * (n : ℝ)) := by
  classical
  have : Nonempty Ω := hk.nonempty
  let η' : ℝ := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have hη'_le1 : η' ≤ 1 := min_le_right η 1
  have hη'_leη : η' ≤ η := min_le_left η 1
  have ho := maxRevealedBethe_little_o_s hk huniq
  have hev_s : ∀ᶠ s : ℝ in 𝓝[>] 0, |maxRevealedBethe bk d t s / s| < η' ^ 2 / 256 := by
    have h := (Metric.tendsto_nhds.mp ho) (η' ^ 2 / 256) (by positivity)
    filter_upwards [h] with s hs
    simpa only [Real.dist_eq, sub_zero] using hs
  have hioo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨s, ⟨hs0, hs1⟩, hs_small⟩ := (Filter.Eventually.and hioo hev_s).exists
  let b : ℝ := s * η' ^ 2 / 16
  have hb_pos : 0 < b := by positivity
  have hmax_le : maxRevealedBethe bk d t s ≤ b / 16 := by
    have h2 : maxRevealedBethe bk d t s / s < η' ^ 2 / 256 :=
      lt_of_le_of_lt (le_abs_self _) hs_small
    have h3 := (div_lt_iff₀ hs0).mp h2
    dsimp only [b]; linarith
  obtain ⟨N₁, hN₁⟩ := h420 s hs0 hs1 (b / 16) (by positivity)
  obtain ⟨c₀, hc₀, N₂, hN₂, htail⟩ := pinnedLogLik_exp_tail hd hk hs0.le hs1.le
    (show (0 : ℝ) < b / 8 by positivity)
  obtain ⟨_, _, _, _, _, _, N₃, hN₃, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (show (0 : ℝ) < 1 / 2 by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  let r₀ : ℝ := min (b / 2) c₀
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) hc₀
  let Ctot : ℝ := 4 + 2 * (Fintype.card Ω : ℝ) ^ 2
  have hCtot_ge1 : 1 ≤ Ctot := by
    have : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) ^ 2 := sq_nonneg _
    dsimp only [Ctot]; linarith
  let N₄ : ℕ := Nat.ceil (2 * Real.log Ctot / r₀) + 1
  refine ⟨r₀ / 2, half_pos hr₀_pos, max N₁ (max N₂ (max N₃ (max N₄ 1))),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))), fun n hn heven => ?_⟩
  have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_N2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_N3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hn))
  have hn_N4 : N₄ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn1)
  have h2j : 2 * (d * n / 2) = d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']; norm_num
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t :=
    (hE3 n (d * n / 2) hn_N3 (by omega) hθ).1
  have hcm_prob : IsProbabilityMeasure (cmPartialMeasure d n (d * n / 2)) :=
    isProbabilityMeasure_cmPartialMeasure (by omega)
  have hq_prob : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hb_prob : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0.le hs1.le
  have hr_prob : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0.le hs1.le
  let P := (plantedMeasure d n bk t).prod (revealMeasure n s)
  have hmean_le : ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤ b / 8 * (n : ℝ) := by
    have h1 := hN₁ n hn_N1 heven
    dsimp only at h1
    have h2 : (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤ b / 8 := by linarith
    rw [one_div, inv_mul_le_iff₀ hn_pos] at h2
    linarith
  have hll_tail : P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} ≤
      Real.exp (-c₀ * (n : ℝ)) := by
    have hsub : {x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) |
          b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} ⊆
        {x | (b / 8) * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
          ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P} := by
      intro x hx
      change b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) at hx
      change (b / 8) * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
        ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P
      linarith
    exact (measureReal_mono hsub).trans (htail n hn_N2 heven)
  let wG (g : RegPairing d n) : ℝ :=
    (cmPartialMeasure d n (d * n / 2)).real {g} * partialPartitionFn bk g t /
      partialFirstMoment d n (d * n / 2) bk t
  have hwG_nn : ∀ g, 0 ≤ wG g := fun g =>
    div_nonneg (mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) ha_pos.le
  have hwG_sum : ∑ g : RegPairing d n, wG g = 1 := by
    simp only [wG, ← Finset.sum_div]
    have hint : (∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} *
        partialPartitionFn bk g t) = partialFirstMoment d n (d * n / 2) bk t := by
      rw [partialFirstMoment, integral_fintype Integrable.of_finite]; rfl
    rw [hint, div_self ha_pos.ne']
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v : Fin n, if ξ v = true then s else 1 - s
  have hwξ_nn : ∀ ξ, 0 ≤ wξ ξ := fun ξ => Finset.prod_nonneg fun v _ => by
    cases ξ v <;> simp <;> linarith
  have hwξ_sum : ∑ ξ : Fin n → Bool, wξ ξ = 1 := by
    have hprod := Fintype.prod_sum (fun (_ : Fin n) (bb : Bool) =>
      if bb = true then s else 1 - s)
    have h1 : (∏ _v : Fin n, ∑ bb : Bool, if bb = true then s else 1 - s) = 1 := by simp
    rw [h1] at hprod
    exact hprod.symm
  have hμ_sum : ∀ g : RegPairing d n, ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ = 1 := fun g => by
    have hZne := (hk.partialPartitionFn_pos g).ne'
    simp only [partialGibbsProb, hZne, ↓reduceIte, ← Finset.sum_div]
    exact div_self hZne
  have hμ_nn : ∀ (g : RegPairing d n) (σ : Fin n → Ω),
      0 ≤ partialGibbsProb bk g t σ := fun g σ => by
    have hZpos := hk.partialPartitionFn_pos g
    simp only [partialGibbsProb, hZpos.ne', ↓reduceIte]
    exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZpos.le
  let Bad (σ σ' : Fin n → Ω) : Prop :=
    ∃ a c : Ω, η' < |empiricalOverlap σ σ' a c - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re|
  let H := overlapRevealEvent (n := n) bk t s η'
  have hpiece1 : ∀ σ σ' : Fin n → Ω, Bad σ σ' →
      ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Bool => ¬ H ξ σ σ'), wξ ξ ≤
        2 * Real.exp (-b * (n : ℝ)) := fun σ σ' hbad =>
    overlap_piece1 hn1 hk hs0 hs1 hη'_pos hη'_le1 σ σ' hbad
  have hpiece2 : ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if H ξ σ σ' then (1 : ℝ) else 0) ≤
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-b * (n : ℝ)) :=
    overlap_piece2 hk hs0 hs1 hη'_pos hη'_le1
  have hpiece3 : ∀ (g : RegPairing d n) (ξ : Fin n → Bool),
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
              b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
      Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if H ξ σ σ' then (1 : ℝ) else 0) := fun g ξ =>
    overlap_piece3 hk g ξ
  -- Rewrite LHS integral as weighted sum over `g, σ, σ', ξ`
  have hlhs_eq : ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      partialGibbsProb bk y.1 t σ * partialGibbsProb bk y.1 t σ' *
        if ∃ a c : Ω, η < |empiricalOverlap σ σ' a c -
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re| then (1 : ℝ) else 0)
      ∂plantedMeasure d n bk t ≤
      ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
        ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
            (if Bad σ σ' then (1 : ℝ) else 0) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun g _ => ?_
    simp_rw [smul_eq_mul, ← Finset.sum_mul,
      plantedMeasure, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos,
      ← Finset.sum_div, ← Finset.mul_sum]
    change wG g * _ ≤ _
    rw [hwξ_sum, one_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ_nn g σ) (hμ_nn g σ'))) (hwG_nn g)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; obtain ⟨a, c, hac⟩ := h1; exact ⟨a, c, lt_of_le_of_lt hη'_leη hac⟩
    · exact zero_le_one
    · exact le_rfl
  have hdecomp_pt : ∀ (g : RegPairing d n) (ξ : Fin n → Bool) (σ σ' : Fin n → Ω),
      (if Bad σ σ' then (1 : ℝ) else 0) ≤
      (if Bad σ σ' ∧ ¬ H ξ σ σ' then (1 : ℝ) else 0) +
      (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
          b * (n : ℝ) / 2 then (1 : ℝ) else 0) +
      (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) +
      (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ', ξ) then (1 : ℝ) else 0) := by
    intro g ξ σ σ'
    by_cases hB : Bad σ σ'
    · by_cases hH : H ξ σ σ'
      · by_cases hL : pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
            b * (n : ℝ) / 2
        · simp [hB, hH, hL]; split_ifs <;> norm_num
        · push Not at hL
          by_cases h1 : b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ)
          · simp [hB, hH, h1, not_le.mpr hL]; split_ifs <;> norm_num
          · have h2 : b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ', ξ) := by linarith
            simp [hB, hH, h1, h2, not_le.mpr hL]
      · simp [hB, hH]; split_ifs <;> norm_num
    · simp only [hB, ↓reduceIte, false_and]; split_ifs <;> norm_num
  have hll_sum : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) =
      P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} := by
    have h1 : ∀ g ξ, ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) =
        ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) := fun g ξ =>
      Finset.sum_congr rfl fun σ _ => by
        rw [show (∑ σ' : Fin n → Ω, partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
              (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0)) =
            (∑ σ' : Fin n → Ω, partialGibbsProb bk g t σ') * (partialGibbsProb bk g t σ *
              (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0)) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, hμ_sum g, one_mul]
    simp_rw [h1]
    have hint_ind : P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} =
        ∫ x, (if b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) then
          (1 : ℝ) else 0) ∂P := by
      have hite : (fun x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) =>
            if b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) then (1 : ℝ) else 0) =
          {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)}.indicator (fun _ => 1) := by
        ext x; by_cases h : b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) <;> simp [h]
      rw [hite, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    rw [hint_ind]
    rw [show P = (plantedMeasure d n bk t).prod (revealMeasure n s) from rfl, revealMeasure,
      integral_prod_pi_eq_sum (plantedMeasure d n bk t) (fun _ : Fin n => bernoulliBoolMeasure s)
        (fun x => if b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) then (1 : ℝ) else 0),
      Fintype.sum_prod_type]
    have hber : ∀ bb : Bool, (bernoulliBoolMeasure s).real {bb} = if bb = true then s else 1 - s :=
      fun bb => by cases bb <;> simp [bernoulliBoolMeasure_real_false hs1.le,
        bernoulliBoolMeasure_real_true hs0.le]
    simp_rw [hber]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [plantedMeasure, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos]
    have hZne := (hk.partialPartitionFn_pos g).ne'
    simp only [wG, wξ, partialGibbsProb, hZne, ↓reduceIte]
    field_simp [hZne, ha_pos.ne']
  have hll_sum' : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ', ξ) then (1 : ℝ) else 0) =
      P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} := by
    rw [← hll_sum]
    refine Finset.sum_congr rfl fun g _ => congrArg (wG g * ·)
      (Finset.sum_congr rfl fun ξ _ => congrArg (wξ ξ * ·) ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun σ _ => by ring
  have hsum_split : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if Bad σ σ' then (1 : ℝ) else 0) ≤
      2 * Real.exp (-b * (n : ℝ)) +
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) +
      2 * Real.exp (-c₀ * (n : ℝ)) := by
    have hstep := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
          Finset.sum_le_sum fun σ' (_ : σ' ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left (hdecomp_pt g ξ σ σ')
              (mul_nonneg (hμ_nn g σ) (hμ_nn g σ'))) (hwξ_nn ξ)) (hwG_nn g)
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
      mul_add, Finset.sum_add_distrib] at hstep
    have hT1 : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
        ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
            (if Bad σ σ' ∧ ¬ H ξ σ σ' then (1 : ℝ) else 0) ≤
        2 * Real.exp (-b * (n : ℝ)) := by
      calc ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
            ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
              partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                (if Bad σ σ' ∧ ¬ H ξ σ σ' then (1 : ℝ) else 0)
          = ∑ g : RegPairing d n, wG g * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
              partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                (if Bad σ σ' then ∑ ξ ∈ Finset.univ.filter (fun ξ => ¬ H ξ σ σ'), wξ ξ
                  else 0) := by
            refine Finset.sum_congr rfl fun g _ => congrArg (wG g * ·) ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ' _ => ?_
            by_cases hB : Bad σ σ'
            · simp only [hB, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> ring
            · simp [hB]
        _ ≤ ∑ g : RegPairing d n, wG g * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
              partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                (2 * Real.exp (-b * (n : ℝ))) :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ =>
                mul_le_mul_of_nonneg_left (by
                  split_ifs with hB
                  · exact hpiece1 σ σ' hB
                  · positivity) (mul_nonneg (hμ_nn g σ) (hμ_nn g σ'))) (hwG_nn g)
        _ = 2 * Real.exp (-b * (n : ℝ)) := by
            have hinner : ∀ g : RegPairing d n,
                ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
                  partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                    (2 * Real.exp (-b * (n : ℝ))) = 2 * Real.exp (-b * (n : ℝ)) := fun g => by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hμ_sum g, mul_one]
              rw [hμ_sum g, one_mul]
            simp_rw [hinner, ← Finset.sum_mul, hwG_sum, one_mul]
    have hT2 : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
        ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
            (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
        2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) := by
      calc ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
            ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
              partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                    b * (n : ℝ) / 2 then (1 : ℝ) else 0)
          ≤ ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
              (Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
                (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
                  (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
                    (if H ξ σ σ' then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                (hpiece3 g ξ) (hwξ_nn ξ)) (hwG_nn g)
        _ = Real.exp (b * (n : ℝ) / 2) * ∑ ξ : Fin n → Bool, wξ ξ *
              ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
                (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
                  (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
                    (if H ξ σ σ' then (1 : ℝ) else 0) := by
            rw [← Finset.sum_mul, hwG_sum, one_mul]
            simp_rw [mul_left_comm (wξ _) (Real.exp (b * (n : ℝ) / 2)), ← Finset.mul_sum]
        _ ≤ Real.exp (b * (n : ℝ) / 2) *
              (2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-b * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hpiece2 (Real.exp_pos _).le
        _ = 2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hll_sum, hll_sum'] at hstep
    linarith
  have hexp_all : 2 * Real.exp (-b * (n : ℝ)) +
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) +
      2 * Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-(r₀ / 2) * (n : ℝ)) := by
    have he1 : Real.exp (-b * (n : ℝ)) ≤ Real.exp (-r₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (b / 2) c₀])
    have he2 : Real.exp (-(b / 2) * (n : ℝ)) ≤ Real.exp (-r₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (b / 2) c₀])
    have he3 : Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-r₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right (b / 2) c₀])
    have hCtot_le : Ctot ≤ Real.exp ((r₀ / 2) * (n : ℝ)) := by
      have hceil : 2 * Real.log Ctot / r₀ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
      have h1 : Real.log Ctot ≤ (r₀ / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hr₀_pos).mp hceil; linarith
      calc Ctot = Real.exp (Real.log Ctot) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((r₀ / 2) * (n : ℝ)) := Real.exp_le_exp.mpr h1
    calc 2 * Real.exp (-b * (n : ℝ)) +
            2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) +
            2 * Real.exp (-c₀ * (n : ℝ))
        ≤ Ctot * Real.exp (-r₀ * (n : ℝ)) := by
          have h2 : 2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) ≤
              2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-r₀ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
          dsimp only [Ctot]
          linarith
      _ ≤ Real.exp ((r₀ / 2) * (n : ℝ)) * Real.exp (-r₀ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hCtot_le (Real.exp_pos _).le
      _ = Real.exp (-(r₀ / 2) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  exact hlhs_eq.trans (hsum_split.trans hexp_all)

end OverlapFromRevealedEntropy

end Papers.arxiv_2610_40510
