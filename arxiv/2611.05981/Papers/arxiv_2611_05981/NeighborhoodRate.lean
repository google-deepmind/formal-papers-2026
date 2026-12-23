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

public import Papers.arxiv_2611_05981.NeighborhoodCoding
public import Papers.arxiv_2611_05981.NeighborhoodPoisson
public import Papers.arxiv_2611_05981.RowSplitMark
import Mathlib.Tactic.Ring

/-!
# Rates for unexamined active clauses
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ}

/-- Intensity per active signed clause at fixed forward mean. -/
@[expose] def per (n k : ℕ) (μ : ℝ) := μ / ((n - 1).choose (k - 1) : ℝ)

theorem per_nn (n k : ℕ) (hu : 0 ≤ μ) : 0 ≤ per n k μ :=
  div_nonneg hu (Nat.cast_nonneg _)

theorem per_card (hk : 2 ≤ k) (z : Assignment n) (v : Fin n) (μ : ℝ) :
    per n k μ = μ / Fintype.card (RowClause k z v) := by
  rw [rowClause_card (by omega)]
  rfl

theorem per_forcing (hk : 2 ≤ k) (hkn : k ≤ n) (m : ℕ) (z : Assignment n)
    (v : Fin n) (c : RandomClause n k) :
    per n k (forcingMean n k m) = (m : ℝ) * clauseWeight hkn c := by
  rw [per_card hk z v, rowMean_eq hk hkn m z v, Row.marked_sum]
  simp only [Row.uniform_weight hkn, sum_const, card_univ, nsmul_eq_mul]
  rw [div_eq_iff (Nat.cast_pos.mpr (rowClause_pos hk hkn z v)).ne']
  ring

/-- Active intensities remaining after all rows at vertices in B were inspected. -/
@[expose] def fresh (μ : ℝ) (z : Assignment n) (B : Finset (Fin n))
    (a : RandomClause n k) :=
  if Escape.active z a ∧ Disjoint (drawClause a).vars B then per n k μ else 0

/-- Intensities of the signed row at the next vertex. -/
@[expose] def entry (μ : ℝ) (B : Finset (Fin n)) (i : Item k z v) :=
  if Disjoint (drawClause (signed i)).vars B then per n k μ else 0

theorem fresh_nn (hu : 0 ≤ μ) (z : Assignment n) (B : Finset (Fin n)) (a : RandomClause n k) :
    0 ≤ fresh μ z B a := by
  unfold fresh
  split
  · exact per_nn _ _ hu
  · exact le_rfl

theorem entry_nn (hu : 0 ≤ μ) (B : Finset (Fin n)) (i : Item k z v) : 0 ≤ entry μ B i := by
  unfold entry
  split
  · exact per_nn _ _ hu
  · exact le_rfl

theorem entry_bound (hk : 2 ≤ k) (hkn : k ≤ n) (hu : 0 ≤ μ)
    (z : Assignment n) (v : Fin n) (B : Finset (Fin n)) :
    ∑' i : Item k z v, entry μ B i ≤ (active (k - 1)).card * μ := by
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Item k z v, per n k μ := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold entry
      split
      · exact le_rfl
      · exact per_nn _ _ hu
    _ = _ := by
      rw [per_card hk z v, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_coe, Nat.cast_mul]
      have hp : 0 < (Fintype.card (RowClause k z v) : ℝ) :=
        Nat.cast_pos.mpr (rowClause_pos hk hkn z v)
      rw [mul_div_assoc', div_eq_iff hp.ne']
      ring

theorem fresh_prob (hu : 0 ≤ μ) (k : ℕ) (z : Assignment n) (B : Finset (Fin n)) :
    Prob (weight (fresh (k := k) μ z B)) :=
  cloud_prob (fresh_nn hu z B) (hasSum_fintype _).summable

/-- Integrate over the unexamined occurrences, keeping the accumulated formula A. -/
@[expose] def remaining (μ : ℝ) (z : Assignment n) (B : Finset (Fin n))
    (A : Multiset (RandomClause n k)) (f : Multiset (RandomClause n k) → ℝ) :=
  avg (weight (fresh μ z B)) fun x ↦ f (A + bag x.2)

theorem remaining_unit (hu : 0 ≤ μ) (z : Assignment n) (B : Finset (Fin n))
    (A : Multiset (RandomClause n k)) {f : Multiset (RandomClause n k) → ℝ} (hf : Pay f) :
    remaining μ z B A f ∈ Set.Icc (0 : ℝ) 1 :=
  (fresh_prob hu k z B).unit fun _ ↦ hf _

end

end

end Papers.arxiv_2611_05981.Neighborhood
