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

public import Papers.arxiv_2611_05981.SquareField

/-!
# Comparing compensated Poisson shifts on one bounded test
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

variable {A B : Type} {p : A → ℝ} {q : B → ℝ} {y : A → ℝ} {z : B → ℝ}
  {f g : ℝ → ℝ}

theorem shifts_le (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hf : Probe f) (hg : Probe g)
    (h : ∀ t, f t ≤ g t) (y : A → ℝ) (t : ℝ) :
    applyShifts p y f t ≤ applyShifts p y g t :=
  (hf.weighted_sum hp hs _).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (h _) (hp i)) (hg.weighted_sum hp hs _)

theorem coefficients (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f)
    (h : ∀ t, applyShifts p y f t ≤ applyShifts q z f t) (n : ℕ) (t : ℝ) :
    coeff p y f n t ≤ coeff q z f n t := by
  induction n generalizing t with
  | zero => simp only [coeff_zero, le_refl]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
    rw [coeff_succ hf hp hs, coeff_succ hf hq hr]
    apply le_trans (shifts_le hp hs (hf.coeff_test hp hs y n) (hf.coeff_test hq hr z n) ih y t)
    rw [shifts_coeff hp hs hq hr hf, shifts_coeff hq hr hq hr hf]
    exact shifts_le (tupleWeight_nonneg hq n) (tupleWeight_sum hq hr n)
      (hf.shifts hp hs y) (hf.shifts hq hr z) h _ _

theorem cloud_le (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f)
    (h : ∀ t, applyShifts p y f t ≤ applyShifts q z f t) (t : ℝ) :
    exp (∑' i, p i) * applyShifts (weight p) (shift y) f t ≤
      exp (∑' i, q i) * applyShifts (weight q) (shift z) f t :=
  hasSum_le (fun n ↦ coefficients hp hs hq hr hf h n t)
    (coeff_series hf hp hs y t) (coeff_series hf hq hr z t)

/-- A compensated Poisson translation operator. -/
structure Kernel where
  /-- Type of the jump marks. -/
  Mark : Type
  /-- Intensity at a mark. -/
  wt : Mark → ℝ
  /-- Jump of the half log odds. -/
  jump : Mark → ℝ
  /-- Constant subtracted from the infinitesimal generator. -/
  offset : ℝ
  /-- Positivity of the intensity. -/
  pos : ∀ i, 0 ≤ wt i
  /-- Finiteness of the intensity. -/
  finite : Summable wt
  /-- Sign of the compensating term. -/
  nonneg : 0 ≤ offset

namespace Kernel

variable (K : Kernel)

/-- Action of the compensated generator on a bounded test. -/
@[expose] def gen (f : ℝ → ℝ) (t : ℝ) := applyShifts K.wt K.jump f t - K.offset * f t

/-- Action of the exponential of the generator on a bounded test. -/
@[expose] def act (f : ℝ → ℝ) (t : ℝ) :=
  exp ((∑' i, K.wt i) - K.offset) * applyShifts (weight K.wt) (shift K.jump) f t

/-- Add a null event with the given intensity. -/
@[expose] def pad {c : ℝ} (hc : 0 ≤ c) : Kernel where
  Mark := Unit ⊕ K.Mark
  wt := Sum.elim (fun _ ↦ c) K.wt
  jump := Sum.elim (fun _ ↦ 0) K.jump
  offset := c + K.offset
  pos := by
    rintro (_|i)
    · exact hc
    · exact K.pos i
  finite := Summable.sum _ (hasSum_fintype _).summable K.finite
  nonneg := add_nonneg hc K.nonneg

theorem pad_split {c : ℝ} (hc : 0 ≤ c) : Split (K.pad hc).wt (K.pad hc).jump
    (fun _ : Unit ↦ c) (fun _ ↦ 0) K.wt K.jump := by
  intro φ hφ
  exact Summable.tsum_sum (f := fun i ↦ (K.pad hc).wt i * φ ((K.pad hc).jump i))
    (hasSum_fintype _).summable (hφ.weighted_sum K.pos K.finite K.jump)

end Kernel

end

end

end Papers.arxiv_2611_05981.Square
