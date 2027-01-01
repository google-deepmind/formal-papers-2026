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

public import Papers.arxiv_2611_05981.EscapeTail
public import Papers.arxiv_2611_05981.EscapeUnforced
import Mathlib.Tactic.Linarith

/-!
# A variable tree tolerance for the escape estimate
-/

namespace Papers.arxiv_2611_05981.Escape

public section

noncomputable section

open Finset Filter Augmentation Connectivity

variable {n k m : ℕ}

/-- A symmetric local update and a score large enough to leave room for
tree failures, the expansion estimate, and a concentration margin. -/
@[expose] def FlowAt (hkn : k ≤ n) (m D : ℕ) (η : ℝ) : Prop :=
  ∃ (K : Kernels n k) (L : ℕ) (g : Scores n k), LocalUpdates D K ∧
    L ≤ ⌈Real.log k ^ 6⌉₊ ∧ MarkedScore L g ∧ Dominates D K g ∧
      ∀ z, 4 * η * n ≤ poissonMass (clauseWeight hkn) (total g z) m

/-- Unforced roots give symmetric single-variable updates for any tolerance
allowed by their expected number. -/
theorem unforced_flow_at (hk : 2 ≤ k) (hkn : k ≤ n) (D : ℕ) {η : ℝ}
    (hm : ∀ z, 4 * η * n ≤ poissonMass (clauseWeight hkn) (total unforcedScore z) m) :
    FlowAt hkn m D η := by
  obtain ⟨K, hu, hd⟩ := unforced_updates (n := n) (k := k) D
  have hp : (1 : ℝ) < k := by exact_mod_cast hk
  exact ⟨K, 1, unforcedScore, hu, Nat.ceil_pos.mpr (pow_pos (Real.log_pos hp) 6),
    unforced_marked, hd, hm⟩

/-- It suffices that the tolerance pays for the entropy of the Hamming ball
and two small error terms. The walk length factor depends only on the width,
degree cutoff and tolerance. -/
theorem eventual_escape_at :
    ∀ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η → 1 / (k : ℝ) ≤ η → 128 * repairScale k ^ 10 ≤ η →
      (∀ (n : ℕ) (z : Assignment n),
        ((ball k (repairScale k) z).card : ℝ) ≤ Real.exp (η / 8 * n)) →
      ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
        m ≤ 2 ^ k * n → FlowAt hkn m D η → ∀ t : ℕ, T * n ≤ t → ∀ z,
          poissonMass (clauseWeight hkn) (ConnectEvents.shortRate t k D (repairScale k) η z) m ≤
            Real.exp (-4 * repairScale k ^ 10 * n) := by
  filter_upwards [eventual_score_tail_at, eventually_ge_atTop 2] with k ht hk
  intro η hη hi hs hball D
  obtain ⟨hρ, _, hρ'⟩ := repairScale_bounds hk
  have hc := flowConstant_pos k D hη
  filter_upwards [eventual_rates hη hρ hρ'.le hs hc] with T hT
  filter_upwards [hT, ht] with n hn htail
  intro hkn m hm h t htime z
  obtain ⟨K, L, g, hu, hL, hg, hd, hμ⟩ := h
  refine (escape_le (by omega) hkn hc (min_le_left _ _) htime (hu.expansion (by omega) η)
    ?_ (hball n) z).trans hn
  refine initialMass_of_root_tail hkn g (fun S x i ↦ (hg.unit S x i).2) (hd.mem_good hu) ?_
  intro x
  apply htail hkn m hm L hL g hg x (3 * η * n)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg n)]) (hμ x)

end

end

end Papers.arxiv_2611_05981.Escape
