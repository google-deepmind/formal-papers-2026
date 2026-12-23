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

public import Papers.arxiv_2611_05981.LocalBits

/-!
# The star update on an independent block of children
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l d N : ℕ} {u : Fin (N * d) → ℝ} {r : Fin N → Fin d → ℝ}

theorem accept_bits (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin N → Signs d) (b : Bool) :
    (independentBits u).pr (accepts s b) = weight b (rows N d ℝ u) s := by
  rw [independentBits, pr_accepts]
  have he : (fun i ↦ (coin (u i)).wt true) = u := funext fun i ↦ coin_wt (hu i) true
  rw [he]

theorem total_followed (P : Law l) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin N → Signs d) :
    total l s (followed P (independentBits u)) = normalizer (rows N d ℝ u) s := by
  classical
  have he (b : Bool) : (followed P (independentBits u)).pr
      (fun x ↦ accepts s b (right l (N * d) x)) = weight b (rows N d ℝ u) s := by
    rw [followed, image_pr, ← E_indicator, E_pair, ← accept_bits hu, ← E_indicator]
    simp only [right_append, E_const]
  simp only [total, he, Fintype.sum_bool, normalizer, add_comm]

theorem entry_followed (P : Law l) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin N → Signs d) (z : Assignment (l + 1)) :
    entry l s (followed P (independentBits u)) z =
      weight (z 0) (rows N d ℝ u) s * P.wt (Fin.tail z) := by
  classical
  rw [entry, followed, image_pr, ← E_indicator, E_pair, ← accept_bits hu, ← E_indicator]
  simp only [left_append, right_append]
  rw [E_comm]
  refine Eq.trans ?_ (E_scale _ _ _)
  refine E_congr fun y _ ↦ ?_
  by_cases h : accepts s (z 0) y <;> simp [h, E]

theorem posterior_weight (hr : ∀ j i, r j i ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin N → Signs d) (h : normalizer r s ≠ 0) (b : Bool) :
    normalizer r s * (coin (posterior r s)).wt b = weight b r s := by
  rw [coin_wt (posterior_bounds s hr), posterior, ite_eq_right h]
  cases b
  · simp only [signed, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, mul_div_cancel₀ _ h]
    rw [normalizer, add_sub_cancel_right]
  exact mul_div_cancel₀ _ h

theorem push_followed (P : Law l) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin N → Signs d) (h : normalizer (rows N d ℝ u) s ≠ 0) :
    push l s (followed P (independentBits u)) =
      withHead (posterior (rows N d ℝ u) s) P := by
  refine dist_eq fun z ↦ mul_left_cancel₀ h ?_
  rw [← total_followed P hu, push_wt, total_followed P hu, entry_followed P hu]
  change _ = _ * ((coin _).wt (z 0) * P.wt (Fin.tail z))
  rw [← mul_assoc, posterior_weight (r := rows N d ℝ u) (fun _ _ ↦ hu _) s h]

theorem pull_followed (P Q : Law l) (f : Test (l + 1))
    {v : Fin (N * d) → ℝ} (hu : ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (s : Fin N → Signs d) :
    let p := rows N d ℝ u
    let q := rows N d ℝ v
    pull l s f (followed P (independentBits u)) (followed Q (independentBits v)) =
      normalizer q s / normalizer p s *
        f (withHead (posterior p s) P) (withHead (posterior q s) Q) := by
  intro p q
  have hu' := fun j ↦ Set.Ioo_subset_Icc_self (hu j)
  have hp : 0 < normalizer p s :=
    add_pos (weight_pos hd _ _ _ fun _ _ ↦ hu _) (weight_pos hd _ _ _ fun _ _ ↦ hu _)
  rw [pull, total_followed P hu', total_followed Q hv, push_followed P hu' s hp.ne']
  by_cases h : normalizer q s = 0
  · unfold q at h
    rw [h, zero_div, zero_mul, zero_mul]
  rw [push_followed Q hv s h]

end

end

end Papers.arxiv_2611_05981.LocalLaw
