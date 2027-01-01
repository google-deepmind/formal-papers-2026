module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsEdgeLimit
public import Papers.arxiv_2610_40510.InterpolationPotts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigidity of the positive-temperature Potts profile

At zero residual the edge law divided entrywise by the physical kernel has rank one.
With uniform color marginals its row sums must coincide, even for two colors.
The resulting profile contributes exactly the Bethe prediction to the weighted
first moment.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {β : ℝ} {ρ : Fin q → ℝ} {Q : Fin q → Fin q → ℝ}

private lemma weighted_row (f : Fin q → ℝ) (a : Fin q) (β : ℝ) :
    ∑ b, K β a b * f b = (∑ b, f b) - (1 - β) * f a := by
  have h (b : Fin q) : K β a b * f b =
      f b - (if b = a then (1 - β) * f b else 0) := by
    by_cases h : a = b
    · rw [h]; simp [K]; ring
    simp [K, h, Ne.symm h]
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

private lemma minor_zero (hb : 0 < β) (hb1 : β ≤ 1) (h : residual β Q = 0)
    (a b c e : Fin q) :
    Q a b / K β a b * (Q c e / K β c e) = Q a e / K β a e * (Q c b / K β c b) := by
  have hm := (sum_eq_zero_iff_of_nonneg (f := fun p => minor β Q p ^ 2)
    (fun _ _ => sq_nonneg _)).mp h ((a, b), (c, e)) (mem_univ _)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hm)
  simp only [pairMass, cross] at he
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (pairMass_K_pos a b c e) (pairMass_K_pos a e c b)]
  exact he
where
  pairMass_K_pos (a b c e : Fin q) : K β a b * K β c e ≠ 0 :=
    (mul_pos (K_bounds hb hb1 a b).2.2 (K_bounds hb hb1 c e).2.2).ne'

private lemma row_const {r : Fin q → ℝ} (hr : ∀ a, 0 ≤ r a) (hs : 0 < ∑ a, r a)
    (hb : 0 < β) (hb1 : β ≤ 1)
    (heq : ∀ a, r a * ((∑ b, r b) - (1 - β) * r a) = (∑ b, r b) / q) (a b : Fin q) :
    r a = r b := by
  by_cases hab : a = b
  · rw [hab]
  have hle : r a + r b ≤ ∑ c, r c := by
    rw [← sum_pair hab]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hr c
  have hpos : 0 < (∑ c, r c) - (1 - β) * (r a + r b) := by
    have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hb1)
    linarith [mul_pos hb hs]
  have hprod : (r a - r b) * ((∑ c, r c) - (1 - β) * (r a + r b)) = 0 := by
    linarith only [heq a, heq b]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')

/-- Vanishing weighted minors and uniform rows force the uniform Bethe edge law. -/
lemma profile_rigidity (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hm : IsEdgeMarginal ρ Q) (hu : ∀ a, ρ a = 1 / (q : ℝ)) (h : residual β Q = 0)
    (a b : Fin q) : Q a b = K β a b / ((q : ℝ) * ((q : ℝ) - 1 + β)) := by
  obtain ⟨_, hρ, hQ, hsym, hrow⟩ := hm
  let T (a b) := Q a b / K β a b
  let r (a) := ∑ b, T a b
  let s := ∑ a, r a
  have kt (a b) : K β a b * T a b = Q a b :=
    mul_div_cancel₀ _ (K_bounds hb hb1 a b).2.2.ne'
  have hT (a b) : T a b = T b a := by simp only [T, hsym a b, K, eq_comm (a := a)]
  have hle (a b) : Q a b ≤ T a b := by
    exact (le_div_iff₀ (K_bounds hb hb1 a b).2.2).mpr
      (mul_le_of_le_one_right (hQ a b) (K_bounds hb hb1 a b).2.1)
  have hr (a) : ρ a ≤ r a := (hrow a).symm.le.trans (sum_le_sum fun b _ => hle a b)
  have hs : 0 < s := zero_lt_one.trans_le (hρ ▸ sum_le_sum (s := univ) fun a _ => hr a)
  have hr0 (a) : 0 ≤ r a := sum_nonneg fun b _ => (hQ a b).trans (hle a b)
  have hid (a b) : T a b * s = r a * r b := by
    unfold s r
    rw [mul_sum, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e _ => (minor_zero hb hb1 h a b c e).trans
      (congrArg (T a e * ·) (hT c b))
  have heq (a) : r a * (s - (1 - β) * r a) = s / (q : ℝ) := by
    change r a * ((∑ b, r b) - (1 - β) * r a) = _
    rw [← weighted_row, mul_sum]
    calc
      _ = ∑ b, Q a b * s := sum_congr rfl fun b _ => by
        rw [mul_left_comm, ← hid, ← mul_assoc, kt]
      _ = _ := by rw [← sum_mul, hrow, hu]; ring
  have hc := row_const hr0 hs hb hb1 heq
  have ht (c) : T a c = T a b := mul_right_cancel₀ hs.ne' (by rw [hid, hid, hc c b])
  have hval : ((q : ℝ) - 1 + β) * T a b = 1 / (q : ℝ) := by
    have hw := weighted_row (T a) a β
    simp only [kt, hrow, hu] at hw
    rw [sum_congr rfl (g := fun _ => T a b) (fun c _ => ht c), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ht a] at hw
    linarith
  have hq0 : (0 : ℝ) < q := by positivity
  have hc0 : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have ht' : T a b = 1 / ((q : ℝ) * ((q : ℝ) - 1 + β)) := by
    rw [← div_div, eq_div_iff hc0.ne', mul_comm, hval]
  rw [← kt a b, ht', ← mul_div_assoc, mul_one]

/-- Difference between the Bethe free energy and the weighted profile exponent. -/
@[expose] noncomputable def loss (d : ℕ) (β : ℝ) (ρ : Fin q → ℝ)
    (Q : Fin q → Fin q → ℝ) : ℝ :=
  (pottsPhi d q (β : ℂ)).re - (profileEntropicRate d ρ Q +
    (d : ℝ) / 2 * (∑ a, Q a a) * Real.log β)

/-- The unique simultaneous zero gives both the vertex and edge laws. -/
lemma laws_of_zero (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hm : IsEdgeMarginal ρ Q) (h : imbalance ρ + residual β Q = 0) :
    (∀ a, ρ a = 1 / (q : ℝ)) ∧ ∀ a b, Q a b = K β a b / ((q : ℝ) * ((q : ℝ) - 1 + β)) := by
  have him : 0 ≤ imbalance ρ := sum_nonneg fun _ _ => sq_nonneg _
  have hr := residual_nonneg β Q
  have hu (a) : ρ a = 1 / (q : ℝ) := by
    have h0 : imbalance ρ = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (f := fun b => (ρ b - 1 / (q : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)).mp h0 a (mem_univ _)))
  exact ⟨hu, profile_rigidity hq hb hb1 hm hu (show residual β Q = 0 by linarith)⟩

lemma loss_zero (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hm : IsEdgeMarginal ρ Q) (h : imbalance ρ + residual β Q = 0) :
    loss d β ρ Q = 0 := by
  obtain ⟨hu, he⟩ := laws_of_zero hq hb hb1 hm h
  let c := (q : ℝ) - 1 + β
  have hc : 0 < c := by
    have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
    unfold c; linarith
  have hq0 : (0 : ℝ) < q := by positivity
  have hlog (a b) : Q a b * Real.log (Q a b) =
      (if b = a then Q a b * Real.log β else 0) - Q a b * (Real.log q + Real.log c) := by
    have hh : Real.log (Q a b) = Real.log (K β a b) - (Real.log q + Real.log c) := by
      rw [he, Real.log_div (K_bounds hb hb1 a b).2.2.ne' (mul_pos hq0 hc).ne',
        Real.log_mul hq0.ne' hc.ne']
    rw [hh, mul_sub]
    by_cases h : b = a
    · simp [h, K]
    simp [K, h, Ne.symm h]
  have hev : ∑ a, ρ a * Real.log (ρ a) = -Real.log q := by
    calc
      _ = ∑ a, ρ a * (-Real.log q) := sum_congr rfl fun a _ => by
        rw [hu, one_div, Real.log_inv]
      _ = _ := by rw [← sum_mul, hm.2.1, one_mul]
  have hee : ∑ a, ∑ b, Q a b * Real.log (Q a b) =
      (∑ a, Q a a) * Real.log β - (Real.log q + Real.log c) := by
    simp only [hlog, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul,
      hm.2.2.2.2, hm.2.1, one_mul]
  rw [loss, profileEntropicRate, hev, hee, Interpolation.pottsPhi_re d hq hb.le,
    Real.log_div hc.ne' hq0.ne']
  unfold c
  ring

end Papers.arxiv_2610_40510.PottsEntropy
