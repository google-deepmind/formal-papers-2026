module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorMixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From block bounds to the coloring vertex inequality

Use the sharp entropy split for the two groups and then for the individual
strong colors. The two allowances cancel exactly, leaving only the sum of
the coordinate edge costs.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Real Finset
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ}

private lemma shift_split (s : Finset (Fin q)) (w b : Fin q → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hb : ∀ a, 2 * √(w a) * √(∑ i ∈ sᶜ, w i) ≤ b a) :
    shift q (∑ i, w i) ≤ shift q (∑ i ∈ sᶜ, w i) +
      ((∑ a ∈ s, (shift q (w a) + log 2 * b a)) + log 2 * affinities s w) := by
  have hs := sum_nonneg (s := s) fun a _ => hw a
  have hc := sum_nonneg (s := sᶜ) fun a _ => hw a
  have h1 := binary_entropy hs hc
  have h2 := ent_finset s hw
  have h3 := mul_le_mul_of_nonneg_right (sqrt_sum_le s hw) (sqrt_nonneg (∑ i ∈ sᶜ, w i))
  have h4 := sum_le_sum (s := s) fun a _ => hb a
  rw [← sum_mul, ← mul_sum] at h4
  rw [← sum_add_sum_compl s w]
  simp only [shift, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 log_two_pos.le,
    mul_le_mul_of_nonneg_left h4 log_two_pos.le]

private noncomputable def individual (ν : Law q) (a : Fin q) : Test q :=
  entropy (W a) - L q • W a + log 2 • cross a (weak ν)

private noncomputable def strongPart (ν : Law q) : Test q :=
  (∑ a ∈ strong ν, individual ν a) + log 2 • internal (strong ν)

private lemma vertex_point (hq : 2 ≤ q) (ν : Law q) (k : ℕ) (x : Fin k → Msg q) :
    ev k x (block univ) ≤ ev k x (block (weak ν) + strongPart ν) := by
  simp only [ev_block, strongPart, individual, map_add, map_smul, smul_eq_mul, map_sum,
    map_sub, ev_entropy, internal_eval]
  exact shift_split (strong ν) (fun a => ev k x (W a))
    (fun a => ev k x (cross a (weak ν))) (fun a => W_nonneg hq a k x)
    (fun a => cross_eval hq a (weak ν) k x)

private lemma average_individual (h : Regime q t) (hν : Balanced ν) {a : Fin q}
    (ha : a ∈ strong ν) :
    avg ν (rate q t) (individual ν a) + log 2 * (q * J t (z ν a)) ≤
      t * edge ν a + allowance #(weak ν) * (#(weak ν) / (q : ℝ)) := by
  have ha' : a ∉ weak ν := fun h => (mem_compl.mp h) ha
  have h1 := mul_le_mul_of_nonneg_left (cross_mean h hν ha') log_two_pos.le
  simp only [individual, map_add, map_sub, map_smul, smul_eq_mul, W_entropy h.two h.pos hν,
    W_mean h.two hν, mul_one]
  linarith only [h1, strong_cost h hν ha (card_le_q (weak ν))]

private lemma strong_block (h : Regime q t) (hν : Balanced ν) :
    avg ν (rate q t) (strongPart ν) ≤
      ∑ a ∈ strong ν, (t * edge ν a + allowance #(weak ν) * (#(weak ν) / (q : ℝ))) := by
  rw [strongPart, map_add, map_smul, smul_eq_mul, map_sum]
  have h1 := mul_le_mul_of_nonneg_left (internal_mean h hν (strong ν)) log_two_pos.le
  refine (add_le_add_right h1 _).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ ha => average_individual h hν ha

/-- Unnormalized entropy of the entire vertex likelihood is paid for by the edges. -/
lemma vertex_bound (h : Regime q t) (hν : Balanced ν) :
    avg ν (rate q t) (block univ) ≤ t * ∑ a, edge ν a := by
  have h1 := avg_le ν (rate q t) (vertex_point h.two ν)
  rw [map_add] at h1
  refine (h1.trans (add_le_add (weak_block h hν) (strong_block h hν))).trans_eq ?_
  rw [← sum_add_sum_compl (strong ν) (edge ν), ← weak]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

end Papers.arxiv_2610_40510.ColorEntropy
