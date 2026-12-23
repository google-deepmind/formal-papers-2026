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

public import Papers.arxiv_2611_05981.LocalBase

/-!
# Reading a bit marginal from a joint experiment
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n l : ℕ} {C : ℝ}

theorem marg_mean (P : Law n) (i : Fin n) :
    marg P i = E P (fun x ↦ if x i then 1 else 0) := by
  change P.pr (fun x ↦ x i = true) = _
  rw [← E_indicator]
  exact E_congr fun x _ ↦ by cases x i <;> simp

theorem marg_restrict (T : Finset (Assignment n)) (I : Fin l → Fin n) (i : Fin l) :
    marg (restrict T I) i = marg (uniformSet T) (I i) := by
  rw [marg_mean, restrict, E_image, marg_mean]
  rfl

theorem marg_independent (p : Fin l → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : Fin l) :
    marg (independentBits p) i = p i := by
  rw [marg_mean, independentBits,
    E_draw_at (fun j ↦ coin (p j)) i (fun a : Bool ↦ if a then 1 else 0)]
  simp [E, coin_wt (hp i), signed]

theorem marg_lip (P Q : Law n) (i : Fin n) : |marg P i - marg Q i| ≤ tv P Q :=
  pr_sub P Q (fun x ↦ x i = true)

/-- Evaluate a scalar function on the prior and posterior of the first bit. -/
@[expose] def readBit (f : ℝ → ℝ → ℝ) : Test 1 :=
  fun P Q ↦ f (marg P 0) (marg Q 0)

theorem copies_read (X : Signal) (f : ℝ → ℝ → ℝ) : copies X (readBit f) = X.test f := by
  unfold copies readBit
  have hp (x : Fin 1 → X.Sample) :
      marg (independentBits (X.prior ∘ x)) 0 = X.prior (x 0) :=
    marg_independent _ (fun _ ↦ X.closed _) _
  have hq (x : Fin 1 → X.Sample) :
      marg (independentBits (X.post ∘ x)) 0 = X.post (x 0) :=
    marg_independent _ (fun _ ↦ X.unit _) _
  simp only [hp, hq]
  exact E_draw_at _ 0 (fun x ↦ f (X.prior x) (X.post x))

/-- Absolute change in the conditional probability of one. -/
@[expose] def shiftSize (p q : ℝ) := |q - p|

/-- Bayes risk of guessing the bit under zero-one loss. -/
@[expose] def errorRate (_ q : ℝ) := min q (1 - q)

theorem distance_lip (a b c : ℝ) : abs (|a - c| - |b - c|) ≤ |a - b| := by
  rw [abs_le]
  have h := abs_sub_le a b c
  have h' := abs_sub_le b a c
  rw [abs_sub_comm b a] at h'
  constructor <;> linarith

theorem shift_control : Controls 1 (readBit shiftSize) := by
  refine ⟨zero_le_one, fun p q ↦ ?_, fun p p' q ↦ ?_, fun p q q' ↦ ?_⟩
  · rw [readBit, shiftSize, abs_abs]
    obtain ⟨h₁, h₂⟩ := marg_mem p 0
    obtain ⟨h₃, h₄⟩ := marg_mem q 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [one_mul]
    unfold readBit shiftSize
    rw [abs_sub_comm (marg q 0) (marg p 0), abs_sub_comm (marg q 0) (marg p' 0)]
    exact (distance_lip _ _ _).trans (marg_lip _ _ _)
  rw [one_mul]
  exact (distance_lip _ _ _).trans (marg_lip _ _ _)

theorem risk_lip (p q : ℝ) :
    |min p (1 - p) - min q (1 - q)| ≤ |p - q| := by
  rw [abs_le]
  have h := le_abs_self (p - q)
  have h' := neg_le_abs (p - q)
  rcases le_total p (1 - p) with hp|hp <;> rcases le_total q (1 - q) with hq|hq
  · rw [min_eq_left hp, min_eq_left hq]
    constructor <;> linarith
  · rw [min_eq_left hp, min_eq_right hq]
    constructor <;> linarith
  · rw [min_eq_right hp, min_eq_left hq]
    constructor <;> linarith
  rw [min_eq_right hp, min_eq_right hq]
  constructor <;> linarith

theorem error_control : Controls 1 (readBit errorRate) := by
  refine ⟨zero_le_one, fun p q ↦ ?_, fun p p' q ↦ ?_, fun p q q' ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := marg_mem q 0
    rw [readBit, errorRate, abs_of_nonneg (le_min ha (sub_nonneg.mpr hb))]
    exact (min_le_left _ _).trans hb
  · change |errorRate _ _ - errorRate _ _| ≤ _
    unfold errorRate
    rw [sub_self, abs_zero, one_mul]
    exact tv_nonneg _ _
  rw [one_mul]
  exact (risk_lip _ _).trans (marg_lip _ _ _)

end

end

end Papers.arxiv_2611_05981.LocalLaw
