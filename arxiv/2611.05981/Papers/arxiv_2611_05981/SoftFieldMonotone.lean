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

public import Papers.arxiv_2611_05981.SoftFieldComparison
import Mathlib.Tactic.Linarith

/-!
# Order in the depth and density parameters and finite-depth continuity
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter

variable {γ γ' : ℝ} {s r : ℕ}

/-- The frozen boundary is the least informative law for these tests. -/
theorem fields_depth (γ : ℝ) (hr : r ≤ s) : Precedes (fields γ r) (fields γ s) := by
  induction r generalizing s with
  | zero => exact (fields_regular γ s).from_frozen
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [fields, fields]
      exact (ih (by omega : r ≤ s)).update_le (fields_regular γ r) (fields_regular γ s)
        (exp_pos _).le le_rfl

theorem fields_parameter (h : γ ≤ γ') (r : ℕ) : Precedes (fields γ' r) (fields γ r) := by
  induction r with
  | zero => exact .refl frozen
  | succ r ih =>
    rw [fields, fields]
    exact ih.update_le (fields_regular γ' r) (fields_regular γ r) (exp_pos _).le
      (exp_le_exp.mpr (neg_le_neg h))

theorem M_mono (γ : ℝ) : Monotone (M γ) :=
  fun _ _ hr ↦ (fields_depth γ hr).total_le

theorem H_mono (γ : ℝ) : Monotone (H γ) :=
  fun _ _ hr ↦ (fields_depth γ hr).h_le

theorem deficit_mono (γ : ℝ) : Monotone (fun r ↦ M γ r - H γ r) :=
  fun _ _ hr ↦ (fields_depth γ hr).gap_le (fields_regular _ _) (fields_regular _ _)

theorem M_antitone (r : ℕ) : Antitone (fun γ ↦ M γ r) :=
  fun _ _ h ↦ (fields_parameter h r).total_le

theorem H_antitone (r : ℕ) : Antitone (fun γ ↦ H γ r) :=
  fun _ _ h ↦ (fields_parameter h r).h_le

theorem H_nonneg (γ : ℝ) (r : ℕ) : 0 ≤ H γ r :=
  (H_zero γ).symm.le.trans (H_mono γ (Nat.zero_le _))

theorem M_pos (γ : ℝ) (r : ℕ) : 0 < M γ (r + 1) := by
  rw [M_step]
  exact exp_pos _

theorem H_dist_le (γ γ' : ℝ) (r : ℕ) : dist (H γ r) (H γ' r) ≤ dist (M γ r) (M γ' r) := by
  have aux (a b : ℝ) (hab : a ≤ b) : dist (H a r) (H b r) ≤ dist (M a r) (M b r) := by
    have ht : H b r ≤ H a r := H_antitone r hab
    have hm : M b r ≤ M a r := M_antitone r hab
    have hd : M b r - H b r ≤ M a r - H a r :=
      (fields_parameter hab r).gap_le (fields_regular _ _) (fields_regular _ _)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith only [hd]
  rcases le_total γ γ' with h|h
  · exact aux _ _ h
  · rw [dist_comm, dist_comm (M _ _)]
    exact aux _ _ h

theorem continuous_fields (r : ℕ) :
    Continuous (fun γ ↦ M γ r) ∧ Continuous (fun γ ↦ H γ r) := by
  have aux (n : ℕ) (hm : Continuous (fun γ ↦ M γ n)) : Continuous (fun γ ↦ H γ n) := by
    rw [Metric.continuous_iff] at hm ⊢
    intro a ε hε
    obtain ⟨δ, hδ, h⟩ := hm a ε hε
    exact ⟨δ, hδ, fun b hb ↦ (H_dist_le b a n).trans_lt (h b hb)⟩
  induction r with
  | zero => simp only [M_zero, H_zero, continuous_const, and_self]
  | succ r ih =>
    have hm : Continuous (fun γ ↦ M γ (r + 1)) := by
      simp only [M_step]
      exact (ih.2.sub continuous_id).rexp
    exact ⟨hm, aux _ hm⟩

end

end

end Papers.arxiv_2611_05981.SoftField
