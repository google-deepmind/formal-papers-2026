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

public import Papers.arxiv_2611_05981.WitnessIdle
public import Papers.arxiv_2611_05981.WitnessDomination

/-!
# A three-part majorant for weighted planted clauses
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}

/-- Marked occurrences have unit weight. The other occurrences get a scalar
weight paying for violations and exceptional incidences. -/
@[expose] def factor (x : Assignment n) (W S L : Finset (Fin n)) (T τ : ℝ)
    (c : RandomClause n k) :=
  if (∃ i, externally x W c i) ∨ (∃ j, link x W S L c j) then 1
  else idle x W S L T τ c

theorem factor_nonneg (x : Assignment n) (W S L : Finset (Fin n)) (T : ℝ)
    (ht : 0 ≤ τ) (c : RandomClause n k) : 0 ≤ factor x W S L T τ c :=
  ite_nonneg zero_le_one (idle_nonneg _ _ _ _ _ ht _)

theorem factor_le (x : Assignment n) (hs : S ⊆ W) (T : ℝ) (ht : 0 ≤ τ)
    (c : RandomClause n k) {g : Record W S L → ℝ} (hg : Probe g) :
    factor x W S L T τ c * g (record x W S L c) ≤
      idle x W S L T τ c * g 0 +
        ((∑ i, if externally x W c i then g (tick i, 0) else 0) +
          ∑ j, if link x W S L c j then g (0, endpoints j) else 0) := by
  have hi := mul_nonneg (idle_nonneg x W S L T ht c) (hg.nonneg 0)
  have he (i : ↥(Wᶜ)) (_ : i ∈ univ) :
      0 ≤ if externally x W c i then g (tick i, 0) else 0 := ite_nonneg (hg.nonneg _) le_rfl
  have hl (j : ↥S × ↥L) (_ : j ∈ univ) :
      0 ≤ if link x W S L c j then g (0, endpoints j) else 0 := ite_nonneg (hg.nonneg _) le_rfl
  unfold factor
  split
  · next hm =>
      rw [one_mul]
      apply le_add_of_nonneg_of_le hi
      rcases hm with ⟨i, hx⟩ | ⟨j, hx⟩
      · rw [record_external hs hx]
        apply le_add_of_le_of_nonneg _ (sum_nonneg hl)
        simpa only [ite_eq_left hx] using single_le_sum he (mem_univ i)
      · rw [record_edge hs hx]
        apply le_add_of_nonneg_of_le (sum_nonneg he)
        simpa only [ite_eq_left hx] using single_le_sum hl (mem_univ j)
  · next hn =>
      rw [record_zero (not_or.mp hn).1 (not_or.mp hn).2]
      exact le_add_of_nonneg_right (add_nonneg (sum_nonneg he) (sum_nonneg hl))

theorem majorant (hk : 2 ≤ k) (h : k ≤ n) (m : ℕ) (x : Assignment n)
    (hs : S ⊆ W) (hl : L ⊆ W) (T : ℝ) (ht : 0 ≤ τ)
    (g : Record W S L → ℝ) (hg : Probe g) :
    ∑ c : RandomClause n k, intensity m x c * factor x W S L T τ c * g (record x W S L c) ≤
      idleMass k m x W S L T τ * g 0 +
        ((∑ i : ↥(Wᶜ), rate n k m * g (tick i, 0)) +
          ∑ j : ↥S × ↥L, entryRate k m W * g (0, endpoints j)) := by
  refine le_trans (sum_le_sum (fun c _ ↦ (mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (factor_le x hs T ht c hg) (intensity_nonneg m x c)))) ?_
  simp only [mul_add, sum_add_distrib, ← mul_assoc]
  rw [← sum_mul]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_le_sum fun i _ ↦ le_of_eq ?_
    simp only [externally, ← sum_filter, ← sum_mul, forcing (by omega : 0 < k) h]
  · simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_le_sum fun i _ ↦ ?_
    simp only [link, ← sum_filter, ← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (edge_sum x m hk (hs i.1.property) (hl i.2.property)) (hg.nonneg _)

theorem rate_nonneg (hk : 0 < k) (h : k ≤ n) (m : ℕ) : 0 ≤ rate n k m := by
  rw [← unit_rate hk h]
  exact mul_nonneg (Nat.cast_nonneg _) (unit_nonneg ..)

theorem entryRate_nonneg (k m : ℕ) (W : Finset (Fin n)) : 0 ≤ entryRate k m W :=
  mul_nonneg (Nat.cast_nonneg _) (unit_nonneg ..)

theorem three_parts (hk : 2 ≤ k) (h : k ≤ n) (m : ℕ) (x : Assignment n)
    (hs : S ⊆ W) (hl : L ⊆ W) (T : ℝ) (ht : 0 ≤ τ) (hx : 0 ≤ ξ) (hy : ξ ≤ 1) :
    series (fun c : RandomClause n k ↦ intensity m x c * factor x W S L T τ c)
        (record x W S L) (pair (penalty 0) (charge ξ)) 0 ≤
      exp (idleMass k m x W S L T τ) *
        ((exp (rate n k m) - 1) ^ (n - W.card) * matrix (↥S) (↥L) (entryRate k m W) ξ) := by
  have hr := rate_nonneg (by omega : 0 < k) h m
  have hp := entryRate_nonneg k m W
  refine le_trans (three_pools (y := tick) (v := endpoints)
    (fun c ↦ mul_nonneg (intensity_nonneg m x c) (factor_nonneg x W S L T ht c))
    (idleMass_nonneg k m x W S L T ht) (fun _ ↦ hr) (fun _ ↦ hp)
    (penalty_probe le_rfl zero_le_one) (charge_probe hx hy)
    (majorant hk h m x hs hl T ht)) (le_of_eq ?_)
  rw [alphabet hr le_rfl zero_le_one, series_matrix hp hx hy, add_zero,
    Fintype.card_coe, card_compl, Fintype.card_fin]

end

end

end Papers.arxiv_2611_05981.Witness
