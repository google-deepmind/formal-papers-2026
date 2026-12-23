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

public import Papers.arxiv_2611_05981.PlantHits

/-!
# The probability of missing a large subset of variables
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}

open PoissonSupport

theorem no_hit {C : Type} [Fintype C] (p : CoreLaw.Dist C) (P : C → Prop) (m : ℕ) :
    (draw (fun _ : Fin m ↦ p)).pr (fun a ↦ ∀ i, ¬P (a i)) ≤ exp (-(m * p.pr P)) := by
  classical
  let f (c : C) := hit (fun c ↦ ¬P c) c
  have he (d : Fin m → C) : hit (fun a : Fin m → C ↦ ∀ i, ¬P (a i)) d = ∏ i, f (d i) := by
    rw [hit]
    split
    · next h => exact (prod_eq_one fun i _ ↦ ite_eq_left (h i)).symm
    · next h =>
        obtain ⟨i, hi⟩ := not_forall.mp h
        symm
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hh : ∑ c, p.wt c * f c = 1 - p.pr P := by
    rw [show (∑ c, p.wt c * f c) = p.pr (fun c ↦ ¬P c) from (pr_eq p _).symm,
      eq_sub_iff_add_eq, add_comm, CoreLaw.Dist.pr, CoreLaw.Dist.pr]
    simp only [sum_filter, ← sum_add_distrib]
    refine (sum_congr rfl fun c _ ↦ ?_).trans p.total
    by_cases h : P c <;> simp [h]
  have hf : 0 ≤ 1 - p.pr P := sub_nonneg.mpr (p.le_one P)
  rw [pr_eq]
  simp only [he, draw, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin m ↦ fun c ↦ p.wt c * f c)]
  simp only [hh, prod_const, card_fin]
  rw [← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ hf (by linarith only [add_one_le_exp (-p.pr P)]) _

/-- No occurrence in the formula witnesses a hit in B. -/
@[expose] def avoids (x : Assignment n) (A B : Finset (Fin n))
    (d : FormulaDraw n k m) := ∀ i, ¬covers x A B (d i)

theorem avoids_le (hk : Large k) (hn : k ≤ n) (x : Assignment n)
    (ha : radius k n ≤ A.card) (hb : B ⊆ A) (m : ℕ) (hk' : 0 < k) :
    (law hk' hn x m).pr (avoids x A B) ≤ exp (-(B.card * (Witness.rate n k m / 2))) :=
  (no_hit (single hk' hn x) (covers x A B) m).trans
    (exp_le_exp.mpr (neg_le_neg (covers_pr hk hn x ha hb m hk')))

/-- The variables of A forced by clauses that also contain two other members of A. -/
@[expose] def reached (x : Assignment n) (A : Finset (Fin n)) (d : FormulaDraw n k m) :=
  A.filter fun v ↦ ∃ i, Forces (drawClause (d i)) x v ∧ triple A (d i)

theorem uncovered (x : Assignment n) (A : Finset (Fin n)) (d : FormulaDraw n k m) :
    avoids x A (A \ reached x A d) d := by
  intro i he
  obtain ⟨⟨v, hv, hf⟩, ht⟩ := he
  obtain ⟨hv', hn⟩ := mem_sdiff.mp hv
  exact hn (mem_filter.mpr ⟨hv', i, hf, ht⟩)

theorem missed_size (hk : Large k) (hn : k ≤ n) (ha : radius k n ≤ A.card)
    (hd : ((reached x A d).card : ℝ) < expectedUnforced k n) :
    3 * (A.card : ℝ) / 4 ≤ (↑(A \ reached x A d).card : ℝ) := by
  have hs : reached x A d ⊆ A := filter_subset _ _
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  linarith only [hd, four_means hk hn, ha]

theorem fixed_set (hk : Large k) (hn : k ≤ n) (x : Assignment n) (hk' : 0 < k)
    (ha : radius k n ≤ A.card) :
    (law hk' hn x (prefixCount k n)).pr
        (fun d ↦ ((reached x A d).card : ℝ) < expectedUnforced k n) ≤
      2 ^ A.card * exp (-(3 * Witness.prefixRate k n * A.card / 8)) := by
  let D := A.powerset.filter fun B ↦ 3 * (A.card : ℝ) / 4 ≤ (B.card : ℝ)
  have hc : D.card ≤ 2 ^ A.card := (card_filter_le _ _).trans_eq (card_powerset _)
  have ht := Witness.prefix_pos hk hn
  refine ((law hk' hn x (prefixCount k n)).cover D (avoids x A)
    (fun d hd ↦ ⟨A \ reached x A d,
      mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, missed_size hk hn ha hd⟩,
      uncovered x A d⟩)).trans ?_
  have he (B : Finset (Fin n)) (hb : B ∈ D) :
      (law hk' hn x (prefixCount k n)).pr (avoids x A B) ≤
        exp (-(3 * Witness.prefixRate k n * A.card / 8)) := by
    obtain ⟨hs, hh⟩ := mem_filter.mp hb
    refine (avoids_le hk hn x ha (mem_powerset.mp hs) _ hk').trans (exp_le_exp.mpr ?_)
    unfold Witness.prefixRate at ht ⊢
    linarith only [mul_le_mul_of_nonneg_right hh ht.le]
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (exp_pos _).le

end

end

end Papers.arxiv_2611_05981.Planted
