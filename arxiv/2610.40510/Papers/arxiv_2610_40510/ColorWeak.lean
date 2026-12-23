module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy of the pooled colors

The entire pooled mass has a single logarithm. Split its coefficient by
color and apply the row estimates, treating a zero pooled mass separately.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Real Finset
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ} {a : Fin q}

/-- Entropy integrand with the normalization of a uniform color. -/
@[expose] noncomputable def shift (q : ℕ) (x : ℝ) : ℝ := ent x - L q * x

lemma shift_eq (hq : (0 : ℝ) < q) (y : ℝ) : shift q y = y * log (y / q) := by
  by_cases hy : y = 0
  · simp [hy, shift, ent_zero]
  rw [shift, ent, L, Real.log_div hy hq.ne']
  ring

/-- Entropy of the sum of likelihoods in a block, before division by `q`. -/
@[expose] noncomputable def block (s : Finset (Fin q)) : Test q :=
  entropy (∑ a ∈ s, W a) - L q • ∑ a ∈ s, W a

lemma ev_block (s : Finset (Fin q)) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (block s) = shift q (∑ a ∈ s, ev k x (W a)) := by
  simp only [block, map_sub, ev_entropy, map_smul, smul_eq_mul, map_sum, shift]

private lemma low_eval (ν : Law q) (a : Fin q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (lowCost ν a) = ev k x (W a) * (log (A #(weak ν)) - 1 +
      (∑ b ∈ low ν a, ev k x (W b)) / (A #(weak ν) * q)) := by
  simp only [lowCost, map_add, map_smul, smul_eq_mul, map_sum, map_mul, ← mul_sum]
  ring

private lemma high_eval (h : Regime q t) (ν : Law q) (a : Fin q) (k : ℕ)
    (x : Fin k → Msg q) :
    ev k x (W a) * log (1 + exp 5 / q * ∑ b ∈ high ν a, ev k x (W b)) ≤
      ev k x (if (high ν a).Nonempty then highCost ν t a else 0) := by
  split
  · simp only [highCost, map_add, map_smul, smul_eq_mul, map_sum, ev_centered h.two]
    exact log_exception h _ (W_nonneg h.two a k x) (sum_nonneg fun b _ => W_nonneg h.two b k x)
  · rename_i hn
    simp [not_nonempty_iff_eq_empty.mp hn]

private lemma weak_point (h : Regime q t) (ha : a ∈ weak ν) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (W a) * log ((∑ b ∈ weak ν, ev k x (W b)) / q) ≤ ev k x (weakCost ν t a) := by
  let w := fun b => ev k x (W b)
  let s := ∑ b ∈ low ν a, w b
  let y := ∑ b ∈ high ν a, w b
  have hw (b) : 0 ≤ w b := W_nonneg h.two b k x
  have hs : 0 ≤ s := sum_nonneg fun b _ => hw b
  have hy : 0 ≤ y := sum_nonneg fun b _ => hw b
  have he : s + y = ∑ b ∈ weak ν, w b := sum_split ν a w
  have hlow : w a * log ((s + y) / q) ≤
      w a * (log (A #(weak ν)) - 1 + s / (A #(weak ν) * q) + log (1 + exp 5 / q * y)) := by
    rcases (hw a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have hp : 0 < s + y := by
      rw [he]
      exact h0.trans_le (single_le_sum (fun b _ => hw b) ha)
    exact mul_le_mul_of_nonneg_left (log_split h.qpos _ hs hy hp) h0.le
  rw [he, mul_add] at hlow
  rw [weakCost, map_add, low_eval]
  exact hlow.trans (add_le_add_right (high_eval h ν a k x) _)

lemma weak_block (h : Regime q t) (hν : Balanced ν) :
    avg ν (rate q t) (block (weak ν)) ≤
      ∑ a ∈ weak ν, (t * edge ν a - allowance #(weak ν) * (#(strong ν) / (q : ℝ))) := by
  have he : avg ν (rate q t) (block (weak ν)) ≤
      avg ν (rate q t) (∑ a ∈ weak ν, weakCost ν t a) := by
    apply avg_le
    intro k x
    rw [ev_block, shift_eq h.qpos, sum_mul, map_sum]
    exact sum_le_sum fun a ha => weak_point h ha k x
  rw [map_sum] at he
  exact he.trans (sum_le_sum fun _ ha => weak_cost h hν ha)

end Papers.arxiv_2610_40510.ColorEntropy
