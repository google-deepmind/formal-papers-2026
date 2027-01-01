module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.NeighborhoodSplit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform collision and high-degree budgets for one exposure
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ}
variable {b : ℕ}

/-- Error budget for each of the length and label tests. -/
@[expose] def loss (k : ℕ) := exp (-(k : ℝ) ^ 4 / 2)

theorem loss_pos (k : ℕ) : 0 < loss k := exp_pos _

/-- Bounds shared by the successive adaptive exposures. -/
structure Scale (n k b : ℕ) (μ : ℝ) : Prop where
  hk : 2 ≤ k
  hkn : k ≤ n
  pos : 0 ≤ μ
  rate : (active (k - 1)).card * μ ≤ (k : ℝ) ^ 4 / 4
  clean : ∀ (z : Assignment n) (v : Fin n) (V : Finset (Fin n)) (j : ℕ),
    V.card ≤ b → j < k ^ 4 →
    1 - loss k ≤ ((univ.filter (RowClean z v V (k := k) (j := j))).card : ℝ) /
      (Fintype.card (RowClause k z v) : ℝ) ^ j

open Filter in
theorem eventual_scale (hk : 8 ≤ k) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 * log k → Scale n k b μ := by
  have hk' : 2 ≤ k := by omega
  filter_upwards [eventually_ge_atTop k, eventual_rowClean hk' (k ^ 4) b (loss_pos k)] with n hn hc
  intro μ hu hl
  refine ⟨hk', hn, hu, ?_, fun z v V j hv hj ↦ hc z v V j hv hj.le⟩
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (rowClause_pos hk' hn (fun _ ↦ false) v)
  have hp : ((active (k - 1)).card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast patterns_bound c
  have hr : 8 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : μ ≤ (k : ℝ) ^ 2 / 4 := by
    nlinarith [log_le_sub_one_of_pos (show 0 < (k : ℝ) by linarith)]
  exact (mul_le_mul hp hm hu (sq_nonneg _)).trans_eq (by ring)

/-- The exponential moment majorant of a rejected count, on an arbitrary
finite mark space. This also applies to incident marks in the remainder. -/
theorem exp_count {A : Type} [Fintype A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (P : A → Prop) [DecidablePred P]
    (hr : (∑ a, if P a then p a else 0) ≤ (k : ℝ) ^ 4 / 4) :
    ∃ c ≤ loss k, HasSum (fun x : Cloud A ↦ weight p x *
      exp (((univ.filter fun i ↦ P (x.2 i)).card : ℝ) - (k : ℝ) ^ 4)) c := by
  let a (i : A) : ℝ := if P i then 1 else 0
  have hh := weight_exp_sum (a := a) hp (hasSum_fintype _).summable (hasSum_fintype _).summable
  have he : ∑' i, p i * (exp (a i) - 1) =
      (∑ i, if P i then p i else 0) * (exp 1 - 1) := by
    rw [tsum_fintype, sum_mul]
    exact sum_congr rfl fun i _ ↦ by by_cases hi : P i <;> simp [a, hi]
  rw [he] at hh
  refine ⟨_, ?_, (hh.div_const (exp ((k : ℝ) ^ 4))).congr_fun ?_⟩
  · rw [← exp_sub, loss, exp_le_exp]
    have ht : exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_d9]
    have hs : 0 ≤ ∑ i, if P i then p i else 0 :=
      sum_nonneg fun i _ ↦ by split <;> [exact hp _; exact le_rfl]
    linarith only [mul_le_mul_of_nonneg_left ht hs, hr]
  · intro x
    simp only [shift, a, sum_boole, exp_sub, mul_div_assoc]

theorem Scale.length_sum (h : Scale n k b μ) :
    ∃ c ≤ loss k, HasSum (fun x : Cloud ↥(active (k - 1)) ↦
      weight (fun _ ↦ μ) x * exp (x.1 - (k : ℝ) ^ 4)) c := by
  simpa using exp_count (p := fun _ : ↥(active (k - 1)) ↦ μ) (fun _ ↦ h.pos) (fun _ ↦ True)
    (k := k) (by simpa using h.rate)

end

end

end Papers.arxiv_2611_05981.Neighborhood
