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

public import Papers.arxiv_2611_05981.CoreTests
import Mathlib.Tactic.Ring

/-!
# The product bound for a fixed largest set
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}

/-- Joint restriction to a given core, a given largest set and
mandatory meetings by the rows in L. -/
@[expose] def Pattern (U H A T L : Finset (Fin n)) (r : Fin n → Row n) :=
  Cell (actual n) U H r ∧ basin U H A r = T ∧ ∀ i ∈ L, Meets U T i (r i)

theorem pattern_test (hh : H ⊆ U) (ht : T = A ∪ B) (he : Pattern U H A T L r) :
    MaximalAt (actual n) U r ∧ ∀ i ∈ U, test U H T (H \ A) B L i (r i) := by
  obtain ⟨hg, hs, hl⟩ := he
  obtain ⟨hm, hc⟩ := (cell hh).mp hg
  refine ⟨hm, fun i hi ↦ ⟨hc i hi, fun hj ↦ (basin_status hs hj).trans ?_, hl i⟩⟩
  simp [ht, (mem_sdiff.mp hj).2]

theorem pattern_le (h : Meetings p U d) (hh : H ⊆ U) (ha : A ⊆ U) (hb : B ⊆ H \ A)
    (hl : L ⊆ U \ H) (ht : T = A ∪ B) :
    let u := meetProb (U.card - 1) d T.card
    (draw p).pr (Pattern U H A T L) ≤ (draw p).pr (Cell (actual n) U H) *
      ((u ^ B.card * (1 - u) ^ ((H \ A) \ B).card) * (u ^ 2) ^ L.card) := by
  let J := H \ A
  let u := meetProb (U.card - 1) d T.card
  have hj : J ⊆ H := sdiff_subset
  have hu : T ⊆ U := ht ▸ union_subset ha (hb.trans (hj.trans hh))
  have hb' (i) (hi : i ∈ J) (hi' : i ∈ T) : i ∈ B :=
    (mem_union.mp (ht ▸ hi')).resolve_left (mem_sdiff.mp hi).2
  refine le_trans ((draw p).mono (fun r he ↦ pattern_test hh ht he)) ?_
  rw [factor p (outside (actual n) U) (test U H T J B L) (Subset.refl U), cell_pr _ _ hh]
  rw [← fee_prod (hj.trans hh) hb (hl.trans sdiff_subset) u, mul_assoc, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ ((draw p).nonneg _)
  exact prod_le_prod₀ (fun _ _ ↦ Dist.nonneg _ _) (fun i hi ↦ test_le h hu hj hb' hl hi)

/-- Exponential generating function of the Bernoulli weights. -/
theorem subset_moment (J : Finset (Fin n)) (u z : ℝ) :
    ∑ B ∈ J.powerset, (u ^ B.card * (1 - u) ^ (J \ B).card) * exp (z * B.card) =
      (u * exp z + (1 - u)) ^ J.card := by
  have he := prod_add (fun _ : Fin n ↦ u * exp z) (fun _ ↦ 1 - u) J
  simp only [prod_const] at he
  rw [he]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [mul_pow, mul_comm z, exp_nat_mul]
  ring

end

end

end Papers.arxiv_2611_05981.CoreLaw
