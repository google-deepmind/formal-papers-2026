module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorStrong
public import Papers.arxiv_2610_40510.ColorWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing costs for the individual and pooled colors

Bound the interactions with the pooled block by a tangent to the square
root at the size of that block. The pairwise term inside the other block
uses a symmetric charge to the two participating colors.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Real Finset
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ} {a : Fin q} {s : Finset (Fin q)}

/-- Upper bound on the interaction of a single color with a disjoint block. -/
@[expose] noncomputable def cross (a : Fin q) (s : Finset (Fin q)) : Test q :=
  √(#s : ℝ) • rootW a + (√(#s : ℝ))⁻¹ • ∑ b ∈ s, rootW a * W b

private lemma sqrt_tangent (s : Finset (Fin q)) {w : Fin q → ℝ} (hw : ∀ b, 0 ≤ w b) :
    2 * √(∑ b ∈ s, w b) ≤ √(#s : ℝ) + (√(#s : ℝ))⁻¹ * ∑ b ∈ s, w b := by
  rcases s.eq_empty_or_nonempty with he | he
  · simp [he]
  have h : 0 < √(#s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr he))
  have ht : 0 ≤ ∑ b ∈ s, w b := sum_nonneg fun b _ => hw b
  rw [inv_mul_eq_div]
  field_simp
  nlinarith [sq_nonneg (√(#s : ℝ) - √(∑ b ∈ s, w b)), Real.sq_sqrt ht]

lemma cross_eval (hq : 2 ≤ q) (a : Fin q) (s : Finset (Fin q)) (k : ℕ) (x : Fin k → Msg q) :
    2 * √(ev k x (W a)) * √(∑ b ∈ s, ev k x (W b)) ≤ ev k x (cross a s) := by
  have he := mul_le_mul_of_nonneg_left
    (sqrt_tangent s (fun b => W_nonneg hq b k x)) (Real.sqrt_nonneg (ev k x (W a)))
  simp only [cross, map_add, map_smul, map_sum, map_mul, smul_eq_mul, ev_rootW, ← mul_sum]
  linarith only [he]

lemma cross_mean (h : Regime q t) (hν : Balanced ν) (ha : a ∉ s) :
    avg ν (rate q t) (cross a s) ≤ 2 * √(#s : ℝ) * K q t (z ν a) := by
  have hm : (∑ b ∈ s, avg ν (rate q t) (rootW a * W b)) ≤ (#s : ℝ) * K q t (z ν a) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb => root_mixed h.two h.pos hν (ne_of_mem_of_not_mem hb ha).symm
  have he : (√(#s : ℝ))⁻¹ * (#s : ℝ) = √(#s : ℝ) := by
    have hh := Real.sq_sqrt (Nat.cast_nonneg #s : (0 : ℝ) ≤ #s)
    conv_lhs => rhs; rw [← hh]
    generalize √(#s : ℝ) = u
    by_cases hu : u = 0
    · simp [hu]
    field_simp
  simp only [cross, map_add, map_smul, map_sum, smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (root_mean h.two h.pos hν a) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (√(#s : ℝ))⁻¹))).trans_eq ?_
  rw [← mul_assoc (√(#s : ℝ))⁻¹, he]
  ring

/-- Pairwise cost among separate colors. -/
@[expose] noncomputable def internal (s : Finset (Fin q)) : Test q :=
  ∑ a ∈ s, ∑ b ∈ s.erase a, rootW a * rootW b

lemma internal_eval (s : Finset (Fin q)) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (internal s) = affinities s (fun a => ev k x (W a)) := by
  simp only [internal, affinities, map_sum, map_mul, ev_rootW]

lemma internal_mean (h : Regime q t) (hν : Balanced ν) (s : Finset (Fin q)) :
    avg ν (rate q t) (internal s) ≤ ∑ a ∈ s, q * J t (z ν a) := by
  let j (a) := J t (z ν a)
  have hj (a) : 0 ≤ j a := (exp_pos _).le
  simp only [internal, map_sum]
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, (j a + j b) / 2 := by
      refine sum_le_sum fun a _ => le_trans (sum_le_sum fun b hb =>
        root_pair h.two h.pos hν (mem_erase.mp hb).1.symm) ?_
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun b _ _ =>
        div_nonneg (add_nonneg (hj a) (hj b)) zero_le_two
    _ = ∑ a ∈ s, (#s : ℝ) * j a := by
      simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_q s)) (hj a)

end Papers.arxiv_2610_40510.ColorEntropy
