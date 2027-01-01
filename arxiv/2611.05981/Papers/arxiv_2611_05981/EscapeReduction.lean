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

public import Papers.arxiv_2611_05981.EscapeWalk
public import Papers.arxiv_2611_05981.EscapeSymmetry
public import Papers.arxiv_2611_05981.EscapeStationary
public import Papers.arxiv_2611_05981.EscapeRates
public import Papers.arxiv_2611_05981.ConnectivityRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reducing Lemma 7.9 to two static estimates

The walk events are averaged over the starting assignment. Stationarity
keeps the full tree test in each bad-state probability. Sign symmetry is
needed only for the short-displacement event, so the good set need not be
equivariant. Both properties are proved for the multiset law used in the
reduction of Theorem 1.1.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Filter Finset Augmentation ConnectEvents Connectivity Spread

variable {n k t N D m : ℕ} {c η ρ : ℝ}

/-- Average bad-state probability at time zero, with the full local tree test. -/
@[expose] def InitialMass (hkn : k ≤ n) (m D : ℕ) (η ρ : ℝ)
    (G : Multiset (RandomClause n k) → Finset (Assignment n)) : Prop :=
  (∑ z, poissonMass (clauseWeight hkn) (missRate D η G z 0) m) ≤
    2 ^ n * Real.exp (-10 * ρ ^ 8 * n)

private theorem average_le {F : Assignment n → ℝ} {H : Assignment n → ℕ → ℝ} {a b : ℝ}
    (hf : ∀ x y, F x = F y) (hs : ∀ j, (∑ z, H z j) = ∑ z, H z 0)
    (hg : (∑ z, H z 0) ≤ 2 ^ n * a)
    (h : ∀ z, F z ≤ (∑ j ∈ range (N + 1), H z j) + b) (z : Assignment n) :
    F z ≤ ((N : ℝ) + 1) * a + b := by
  have ht := sum_le_sum (s := univ) (fun x _ ↦ (hf z x).le.trans (h x))
  rw [sum_add_distrib, sum_comm (s := univ) (t := range (N + 1))] at ht
  simp only [hs, sum_const, card_univ, Assignment, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat] at ht
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ n)
  linarith only [ht, mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]

/-- Finite-time version of the conditional escape estimate. -/
theorem escape_le (hn : 0 < n) (hkn : k ≤ n) (hc : 0 < c) (hc' : c ≤ 1) (ht : N ≤ t)
    {G : Multiset (RandomClause n k) → Finset (Assignment n)} (he : SmallExpansion η c G)
    (hg : InitialMass hkn m D η ρ G)
    (hB : ∀ z : Assignment n, ((ball k ρ z).card : ℝ) ≤ Real.exp (η / 8 * n))
    (z : Assignment n) :
    poissonMass (clauseWeight hkn) (shortRate t k D ρ η z) m ≤
      ((N : ℝ) + 1) * Real.exp (-10 * ρ ^ 8 * n) +
        Real.sqrt (Real.exp (η / 8 * n) * (2 / Real.exp (η * Real.log 2 / 2 * n) +
          Real.exp (-(c ^ 2 / 2) * N))) :=
  average_le (H := fun x j ↦ poissonMass (clauseWeight hkn) (missRate D η G x j) m)
    (F := fun x ↦ poissonMass (clauseWeight hkn) (shortRate t k D ρ η x) m)
    (short_symmetry hkn m) (miss_stationary hn hkn m D η G) hg
    (fun x ↦ poisson_walk_bound hn hkn hc hc' ht he x (hB x)) z

/-- Lemma 7.9 for any good sets satisfying the static expansion and initial
mass bounds. The time cutoff is uniform in the dimension and clause count. -/
theorem eventual_escape :
    ∀ᶠ k : ℕ in atTop, ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (hkn : k ≤ n) (m D : ℕ) (G : Multiset (RandomClause n k) → Finset (Assignment n)),
        SmallExpansion (treeTolerance k) c G →
        InitialMass hkn m D (treeTolerance k) (repairScale k) G →
        ∀ t : ℕ, T * n ≤ t → ∀ z, poissonMass (clauseWeight hkn)
          (shortRate t k D (repairScale k) (treeTolerance k) z) m ≤
            Real.exp (-4 * repairScale k ^ 10 * n) := by
  filter_upwards [eventually_ge_atTop 16, eventual_ball] with k hk hball
  intro c hc hc'
  have hη : 0 < treeTolerance k := by
    have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    rw [treeTolerance, ite_eq_left (show 2 ≤ k by omega)]
    exact div_pos (pow_pos (Real.log_pos hk') _) (by positivity)
  obtain ⟨hρ, _, hρ'⟩ := repairScale_bounds (k := k) (by omega)
  filter_upwards [eventual_rates hη hρ hρ'.le (scale_small hk) hc] with T hT
  filter_upwards [hT] with n hn
  intro hkn m D G he hg t ht z
  exact (escape_le (by omega) hkn hc hc' ht he hg (hball n) z).trans hn

end

end Papers.arxiv_2611_05981.Escape
