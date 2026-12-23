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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-set probabilities along a finite walk

For Lemma 7.9 we follow the part of the law that stays in a chosen set of
states. At each step the discarded mass is bounded by the corresponding
unconditional marginal. An energy estimate for the surviving part then
bounds the probability of ending in a prescribed set.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {P : A → A → ℝ}
    {u : ℕ → A → ℝ} {G : Finset A} {q b : ℝ}

/-- The deterministic step that removes the mass outside `G`. -/
private theorem restrict_mass {f p : A → ℝ} (hp : ∀ x, f x ≤ p x)
    (G : Finset A) :
    (∑ x, (p x - (if x ∈ G then f x else 0))) ≤
      (∑ x, (p x - f x)) + ∑ x ∈ Gᶜ, p x := by
  rw [show Gᶜ = univ.filter (fun x ↦ x ∉ G) by ext; simp, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases h : x ∈ G
  · simp [h]
  · simp only [h, not_false_eq_true, ↓reduceIte]
    linarith [hp x]

private theorem restrict_square {f : A → ℝ} (G : Finset A) :
    (∑ x, (if x ∈ G then f x else 0) ^ 2) ≤ ∑ x, f x ^ 2 := by
  refine sum_le_sum fun x _ ↦ ?_
  split
  · exact le_rfl
  · simp [sq_nonneg]

omit [DecidableEq A] in
private theorem prediction_mass (hr : ∀ x, ∑ y, P x y = 1) (f : A → ℝ) :
    (∑ y, ∑ x, f x * P x y) = ∑ x, f x := by
  rw [sum_comm]
  simp only [← mul_sum, hr, mul_one]

omit [DecidableEq A] in
private theorem iterates_nonnegative (hp : ∀ x y, 0 ≤ P x y)
    (hu0 : ∀ x, 0 ≤ u 0 x)
    (hu : ∀ t y, u (t + 1) y = ∑ x, u t x * P x y) (t : ℕ) (x : A) : 0 ≤ u t x := by
  induction t generalizing x with
  | zero => exact hu0 x
  | succ t ih =>
    rw [hu]
    exact sum_nonneg fun y _ ↦ mul_nonneg (ih y) (hp y x)

private theorem surviving_mass (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ x, ∑ y, P x y = 1)
    (hu0 : ∀ x, 0 ≤ u 0 x) (h1 : ∑ x, u 0 x = 1)
    (hu : ∀ t y, u (t + 1) y = ∑ x, u t x * P x y)
    (hq : q ≤ 1) (hb : 0 ≤ b)
    (hstep : ∀ f : A → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 < f x → x ∈ G) → (∑ x, f x) ≤ 1 →
      (∑ y, (∑ x, f x * P x y) ^ 2) ≤ (∑ x, f x ^ 2) - q * ((∑ x, f x ^ 2) - b)) (t : ℕ) :
    ∃ f : A → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ u t x) ∧ (∀ x, 0 < f x → x ∈ G) ∧
      (∑ x, (u t x - f x)) ≤ (∑ j ∈ range (t + 1), ∑ x ∈ Gᶜ, u j x) ∧
      (∑ x, f x ^ 2) ≤ b + Real.exp (-q * t) := by
  have hmass (j : ℕ) : ∑ x, u j x = 1 := by
    induction j with
    | zero => exact h1
    | succ j ih => simp only [hu, prediction_mass hr, ih]
  have hpos := iterates_nonnegative hp hu0 hu
  induction t with
  | zero =>
    refine ⟨fun x ↦ if x ∈ G then u 0 x else 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      split <;> first | exact le_rfl | exact hu0 _
    · intro x
      dsimp only
      split <;> first | exact le_rfl | exact hu0 _
    · intro x h
      by_contra hn
      simp [hn] at h
    · simpa using restrict_mass (f := u 0) (p := u 0) (fun _ ↦ le_rfl) G
    · refine (restrict_square G).trans ?_
      have hx (x : A) : u 0 x ≤ 1 := (single_le_sum (f := u 0)
        (fun y _ ↦ hu0 y) (mem_univ x)).trans_eq h1
      have hsq := sum_le_sum (s := univ) fun x _ ↦
        (show u 0 x ^ 2 ≤ u 0 x by rw [sq]; exact mul_le_of_le_one_right (hu0 x) (hx x))
      simpa only [Nat.cast_zero, mul_zero, Real.exp_zero] using
        hsq.trans (h1.le.trans (le_add_of_nonneg_left hb))
  | succ t ih =>
    obtain ⟨f, hf, hf', hg, hbad, hsq⟩ := ih
    let p (y : A) := ∑ x, f x * P x y
    have hp0 (y : A) : 0 ≤ p y := sum_nonneg fun x _ ↦ mul_nonneg (hf _) (hp x y)
    have hp' (y : A) : p y ≤ u (t + 1) y := by
      rw [hu]
      exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hf' x) (hp x y)
    refine ⟨fun x ↦ if x ∈ G then p x else 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      split <;> first | exact le_rfl | exact hp0 _
    · intro x
      dsimp only
      split <;> first | exact hp' _ | exact hpos _ _
    · intro x h
      by_contra hn
      simp [hn] at h
    · refine (restrict_mass hp' G).trans ?_
      rw [sum_range_succ]
      refine add_le_add ?_ le_rfl
      rw [sum_sub_distrib, hmass, show ∑ x, p x = ∑ x, f x from prediction_mass hr f]
      rwa [sum_sub_distrib, hmass] at hbad
    · have hf1 := (sum_le_sum (s := univ) fun x _ ↦ hf' x).trans_eq (hmass t)
      refine ((restrict_square G).trans (hstep f hf hg hf1)).trans ?_
      rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
      have hs := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hq)
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q)) (Real.exp_pos (-q * t)).le
      linarith only [hs, he]

/-- The probability of ending in a small set at any time after `N` is
bounded by the sum of the first `N+1` bad-state probabilities and the
contribution controlled by the squared norm. -/
theorem mass_bound (hp : ∀ x y, 0 ≤ P x y) (hr : ∀ x, ∑ y, P x y = 1)
    (hu0 : ∀ x, 0 ≤ u 0 x) (h1 : ∑ x, u 0 x = 1)
    (hu : ∀ t y, u (t + 1) y = ∑ x, u t x * P x y)
    (hq : q ≤ 1) (hb : 0 ≤ b)
    (hstep : ∀ f : A → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 < f x → x ∈ G) → (∑ x, f x) ≤ 1 →
      (∑ y, (∑ x, f x * P x y) ^ 2) ≤ (∑ x, f x ^ 2) - q * ((∑ x, f x ^ 2) - b))
    (hcon : ∀ f : A → ℝ, (∑ y, (∑ x, f x * P x y) ^ 2) ≤ ∑ x, f x ^ 2)
    (B : Finset A) {N t : ℕ} (ht : N ≤ t) :
    (∑ x ∈ B, u t x) ≤ (∑ j ∈ range (N + 1), ∑ x ∈ Gᶜ, u j x) +
      Real.sqrt (B.card * (b + Real.exp (-q * N))) := by
  have hf : ∃ f : A → ℝ, (∀ x, f x ≤ u t x) ∧
      (∑ x, (u t x - f x)) ≤ (∑ j ∈ range (N + 1), ∑ x ∈ Gᶜ, u j x) ∧
      (∑ x, f x ^ 2) ≤ b + Real.exp (-q * N) := by
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨f, _, hle, _, hbad, hsq⟩ := surviving_mass hp hr hu0 h1 hu hq hb hstep N
      exact ⟨f, hle, hbad, hsq⟩
    | succ t ht ih =>
      obtain ⟨f, hle, hbad, hsq⟩ := ih
      refine ⟨fun y ↦ ∑ x, f x * P x y, ?_, ?_, (hcon f).trans hsq⟩
      · intro y
        rw [hu]
        exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hle x) (hp x y)
      · simpa only [hu, sum_sub_distrib, prediction_mass hr] using hbad
  obtain ⟨f, hle, hbad, hsq⟩ := hf
  have ha := (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun x _ _ ↦ sub_nonneg.mpr (hle x))).trans hbad
  have hB := (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun x _ _ ↦ sq_nonneg (f x))).trans hsq
  have hsmall : ∑ x ∈ B, f x ≤ Real.sqrt (B.card * (b + Real.exp (-q * N))) := by
    exact Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_left hB (by positivity)))
  rw [sum_sub_distrib] at ha
  linarith only [ha, hsmall]

end

end Papers.arxiv_2611_05981.Escape
