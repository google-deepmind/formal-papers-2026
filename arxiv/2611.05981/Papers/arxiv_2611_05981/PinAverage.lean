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

public import Papers.arxiv_2611_05981.PinInformation

/-!
# Summing the loss of conditional entropy over pin counts
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {n M : ℕ}

theorem shift_loss (h : ℕ → ℝ) {b : ℝ} (hb : ∀ u, 0 ≤ h u ∧ h u ≤ b) (M s : ℕ) :
    ∑ u ∈ range M, (h u - h (u + s)) ≤ s * b := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ht : ∑ u ∈ range M, (h (u + s + 1) - h (u + s)) =
        h (M + s) - h s := by
      simpa [add_right_comm] using sum_range_sub (fun i ↦ h (i + s)) M
    simp only [sum_sub_distrib, Nat.cast_succ, ← add_assoc] at ih ht ⊢
    linarith only [ht, ih, (hb s).2, (hb (M + s)).1]

theorem cost_sum (hn : 0 < n) (p : CoreLaw.Dist (Assignment n)) (M l : ℕ) :
    ∑ u ∈ range M, afterPin hn p u (cost hn l) ≤ l * ((l : ℝ) - 1) * log 2 / 2 := by
  simp only [cost_pinned]
  rw [sum_comm]
  apply le_trans (sum_le_sum fun s _ ↦ shift_loss _ (bitH_bounds hn p) M s)
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih]

theorem E_idx (hM : 0 < M) (f : ℕ → ℝ) :
    E (uniformIdx hM) (fun u ↦ f u.val) = (∑ u ∈ range M, f u) / M := by
  simp only [E, uniformIdx, ← mul_sum, Fin.sum_univ_eq_sum_range, div_eq_inv_mul]

/-- Randomization over the number of pins, their locations and their values. -/
@[expose] def pinned (hn : 0 < n) (hM : 0 < M) (p : CoreLaw.Dist (Assignment n))
    (f : CoreLaw.Dist (Assignment n) → ℝ) :=
  E (uniformIdx hM) fun u ↦ afterPin hn p u.val f

theorem cost_bound (hn : 0 < n) (hM : 0 < M) (p : CoreLaw.Dist (Assignment n)) (l : ℕ) :
    pinned hn hM p (cost hn l) ≤ l * ((l : ℝ) - 1) * log 2 / (2 * M) := by
  rw [pinned, E_idx hM (fun u ↦ afterPin hn p u (cost hn l)), ← div_div]
  exact div_le_div_of_nonneg_right (cost_sum hn p M l) (by positivity)

/-- Total variation from the product of marginals, averaged over ordered tuples. -/
@[expose] def deviation (hn : 0 < n) (l : ℕ) (p : CoreLaw.Dist (Assignment n)) :=
  E (sites hn l) fun I ↦ tv (jointLaw p (bit ∘ I)) (independent p (bit ∘ I))

theorem E_sq_bound {A : Type} [Fintype A] {p : CoreLaw.Dist A} {f g : A → ℝ}
    (h : ∀ x, 2 * f x ^ 2 ≤ g x) : 2 * E p f ^ 2 ≤ E p g := by
  apply le_trans (mul_le_mul_of_nonneg_left (E_sq p f) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← E_mul]
  exact E_mono fun x _ ↦ h x

/-- Lemma 6.8. Random pins make a fresh tuple approximately independent in total variation. -/
theorem factorization (hn : 0 < n) (hM : 0 < M) (p : CoreLaw.Dist (Assignment n)) (l : ℕ) :
    pinned hn hM p (deviation hn l) ≤ √(l * ((l : ℝ) - 1) * log 2 / (4 * M)) := by
  have ht : 2 * pinned hn hM p (deviation hn l) ^ 2 ≤ pinned hn hM p (cost hn l) := by
    refine E_sq_bound fun _ ↦ E_sq_bound fun _ ↦ E_sq_bound fun _ ↦ E_sq_bound fun _ ↦ ?_
    exact pinsker _ _ (joint_ac _ _)
  refine le_sqrt_of_sq_le ?_
  apply le_trans (show pinned hn hM p (deviation hn l) ^ 2 ≤
      (l * ((l : ℝ) - 1) * log 2 / (2 * M)) / 2 by
    linarith only [ht.trans (cost_bound hn hM p l)])
  rw [div_div, show 2 * (M : ℝ) * 2 = 4 * M by ring]

end

end

end Papers.arxiv_2611_05981.Pinning
