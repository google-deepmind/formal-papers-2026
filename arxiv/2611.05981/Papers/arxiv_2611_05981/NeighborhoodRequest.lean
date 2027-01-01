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

public import Papers.arxiv_2611_05981.NeighborhoodSeal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison under arbitrary bounded continuations
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {f : Multiset (RandomClause n k) → ℝ} {ε : ℝ}

/-- A uniform bound on labels and exposures below a vertex at height t. -/
@[expose] def cost (k t : ℕ) := (1 + 2 * k ^ 5) ^ t

/-- A uniform bound on the accumulated error at height t. -/
@[expose] def error (k t : ℕ) := 2 * cost k t * loss k

theorem cost_pos (k t : ℕ) : 0 < cost k t := by unfold cost; positivity

theorem error_nn (k t : ℕ) : 0 ≤ error k t :=
  mul_nonneg (by positivity) (loss_pos _).le

theorem cost_succ (hj : j < k ^ 4) (t : ℕ) :
    1 + j * (k - 1) * (1 + cost k t) ≤ cost k (t + 1) := by
  have hj' : j * (k - 1) ≤ k ^ 5 :=
    (Nat.mul_le_mul hj.le (Nat.sub_le _ _)).trans_eq (pow_succ k 4).symm
  have hp : 1 ≤ cost k t := cost_pos k t
  have hm : 1 + cost k t ≤ 2 * cost k t := by omega
  refine (Nat.add_le_add hp (Nat.mul_le_mul hj' hm)).trans_eq ?_
  rw [show cost k (t + 1) = (1 + 2 * k ^ 5) * cost k t from pow_succ' _ _]
  ring

theorem error_succ (hj : j < k ^ 4) (t : ℕ) :
    (j * (k - 1) : ℕ) * error k t + 2 * loss k ≤ error k (t + 1) := by
  have h : 1 + j * (k - 1) * cost k t ≤ cost k (t + 1) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)) _).trans (cost_succ hj t)
  have hh : 1 + ((j * (k - 1) : ℕ) : ℝ) * cost k t ≤ cost k (t + 1) := by exact_mod_cast h
  unfold error
  linarith only [mul_le_mul_of_nonneg_right hh (loss_pos k).le]

/-- Reference value of an exploration, averaged over all uninspected clauses. -/
@[expose] def value (μ : ℝ) (z : Assignment n) (f : Multiset (RandomClause n k) → ℝ)
    (L : Ledger n k) := remaining μ z L.done L.form f

/-- Starting condition for a request at a vertex. -/
@[expose] def Ready (L : Ledger n k) (H t : ℕ) (v : Fin n) :=
  v ∈ L.seen ∧ v ∉ L.done ∧ L.level v + t = H

/-- Every bounded payoff dominated after completion is dominated already
in expectation, up to the prescribed exposure error. -/
@[expose] def Simulates (μ : ℝ) (z : Assignment n) (o : Fin n) (H b : ℕ)
    (f : Multiset (RandomClause n k) → ℝ) (t : ℕ) : Prop :=
  ∀ (L : Ledger n k) (v : Fin n), Well L z o H → Ready L H t v →
    L.seen.card + cost k t ≤ b →
    ∀ (g : Sample k t → ℝ), Pay g → ∀ ε : ℝ, 0 ≤ ε →
      (∀ (M : Ledger n k) (x : Sample k t),
        Processed L M z o H (cost k t) {v} → Seal M z t v x → g x ≤ value μ z f M + ε) →
      avg (mass (active (k - 1)) μ t) g ≤ value μ z f L + ε + error k t

theorem simulate_zero (μ : ℝ) (z : Assignment n) (o : Fin n) (H b : ℕ)
    (f : Multiset (RandomClause n k) → ℝ) : Simulates μ z o H b f 0 := by
  intro L v hw hv _ g _ ε _ hd
  have hv' : v ∉ L.pending H := fun h ↦ by
    have hu := (mem_pending.mp h).2.1
    have he := hv.2.2
    omega
  have ht : Processed L L z o H (cost k 0) {v} :=
    ⟨hw, .refl _, by simp [sdiff_singleton_eq_erase, erase_eq_of_notMem hv'], Nat.le_add_right _ _⟩
  have he : avg (mass (active (k - 1)) μ 0) g = g () := by
    change (∑' i : Unit, (1 : ℝ) * g i) = _
    rw [tsum_fintype, Fintype.sum_unique, one_mul]
  rw [he]
  exact (hd L () ht trivial).trans (le_add_of_nonneg_right (error_nn _ _))

end

end

end Papers.arxiv_2611_05981.Neighborhood
