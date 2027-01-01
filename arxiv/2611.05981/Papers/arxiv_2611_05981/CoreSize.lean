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

public import Papers.arxiv_2611_05981.CoreReliability
public import Papers.arxiv_2611_05981.CoreConditional
import Mathlib.Tactic.Ring

/-!
# Lemma 5.5 and the probability of a bad core
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open Filter ForcingDrift PoissonSupport
open scoped NNReal

variable {k n : ℕ} {a : ℝ≥0}

theorem nested_failure (hk : Large k) (hn : 8 * k ≤ n)
    (hn' : (k : ℝ) ^ 3 ≤ eps k * n) (hd : k - 1 + 1 ≤ n) (ha : Supercritical k a)
    (hb : 2 * (n + 1 : ℝ) * rowTail k n ≤ slack n k) :
    (draw (source hd a)).pr (fun r ↦
      ¬Bounds k (core (actual n) r) (single (actual n) r)) ≤ slack n k := by
  rw [(same hd a).compare (fun U H ↦ ¬Bounds k U H)]
  exact le_trans ((draw _).mono fun _ h hu ↦ h (Reliable.bounds hk hn hu))
    ((reliable hk hn hn' hd ha).trans hb)

theorem core_size :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hd : k - 1 + 1 ≤ n) (a : ℝ≥0),
      Supercritical k a →
      (draw (source hd a)).pr (fun r ↦
        ¬Bounds k (core (actual n) r) (single (actual n) r)) ≤ slack n k := by
  filter_upwards [eventually_large] with k hk
  have hn : ∀ᶠ n : ℕ in atTop, (k : ℝ) ^ 3 / eps k ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (8 * k), hn, rows_absorb hk] with n hn0 hn' ht
  rw [div_le_iff₀ hk.eps_pos, mul_comm] at hn'
  exact fun hd _ ha ↦ nested_failure hk hn0 hn' hd ha ht

/-- The good core event, retaining the bound on the single rows. -/
@[expose] def Sound (k : ℕ) (r : Fin n → Row n) :=
  Bounds k (core (actual n) r) (single (actual n) r) ∧
    ¬Intermediate k (core (actual n) r) r

theorem core_failure :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hd : k - 1 + 1 ≤ n) (a : ℝ≥0),
      Supercritical k a →
      (law hd a).real {ω | ¬Sound k (profiles ω)} ≤ 3 * slack n k := by
  filter_upwards [eventually_large, core_size] with k hk hs
  filter_upwards [hs, eventually_ge_atTop (2 * k), grid_absorb hk] with n hn hu hc
  intro hd a ha
  rw [profiles_law hd a (fun r ↦ ¬Sound k r)]
  have h := gap_mass hk hu hc hd a
  have ht := ((draw (source hd a)).union _ _).trans (add_le_add (hn hd a ha) h)
  refine le_trans ((draw _).mono ?_) (ht.trans_eq (by ring))
  intro r hr
  exact or_iff_not_imp_left.mpr fun hg ↦
    ⟨not_not.mp hg, not_not.mp fun h' ↦ hr ⟨not_not.mp hg, h'⟩⟩

theorem poisson_size :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hd : k - 1 + 1 ≤ n) (a : ℝ≥0),
      Supercritical k a →
      1 - slack n k ≤ (law hd a).real {ω | Bounds k
        (core (actual n) (profiles ω)) (single (actual n) (profiles ω))} := by
  filter_upwards [core_size] with k hs
  filter_upwards [hs] with n hn
  intro hd a ha
  have ht := hn hd a ha
  rw [Dist.compl] at ht
  rw [profiles_law hd a (fun r ↦ Bounds k (core (actual n) r) (single (actual n) r))]
  exact sub_le_comm.mp ht

end

end

end Papers.arxiv_2611_05981.CoreLaw
