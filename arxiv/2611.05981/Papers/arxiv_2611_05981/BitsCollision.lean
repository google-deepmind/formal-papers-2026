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

public import Papers.arxiv_2611_05981.BitsSymmetry

/-!
# The cost in probability of ties between random bit strings
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

noncomputable section

open Finset

variable {n k m t r : ℕ}

/-- Probability of a subset of a finite uniform sample space. -/
@[expose] def freq {A : Type} [Fintype A] (S : Finset A) :=
  (S.card : ℝ) / Fintype.card A

theorem freq_nonneg {A : Type} [Fintype A] (S : Finset A) : 0 ≤ freq S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem freq_le_one {A : Type} [Fintype A] (S : Finset A) : freq S ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ S)) (Nat.cast_nonneg _)

theorem freq_prod {A B : Type} [Fintype A] [Fintype B] (S : Finset A) (T : Finset B) :
    freq (S ×ˢ T) = freq S * freq T := by
  rw [freq, freq, freq, card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm]

theorem freq_pi {A : Type} [Fintype A] (S : Finset A) (d : ℕ) :
    freq (Fintype.piFinset fun _ : Fin d ↦ S) = freq S ^ d := by
  simp only [freq, Fintype.card_piFinset, prod_const, card_fin, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, div_pow]

theorem freq_univ (A : Type) [Fintype A] [Nonempty A] :
    freq (univ : Finset A) = 1 := by
  rw [freq, card_univ, div_self (Nat.cast_pos.mpr Fintype.card_pos).ne']

/-- A collision at two distinct given indices leaves one entire key
free. Restore an arbitrary key at the first index to certify this count. -/
theorem pair_count (i j : Fin n) (r : ℕ) :
    #{q : Keys n r | i ≠ j ∧ q i = q j} * 2 ^ r ≤ Fintype.card (Keys n r) := by
  let S := univ.filter fun q : Keys n r ↦ i ≠ j ∧ q i = q j
  let f (p : Keys n r × (Fin r → Bool)) := Function.update p.1 i p.2
  have hi : Set.InjOn f ↑(S ×ˢ (univ : Finset (Fin r → Bool))) := by
    rintro ⟨q, a⟩ hq ⟨p, b⟩ hp he
    obtain ⟨hne, heq⟩ := (mem_filter.mp (mem_product.mp hq).1).2
    have hep := (mem_filter.mp (mem_product.mp hp).1).2.2
    have h (l) (hl : l ≠ i) : q l = p l := by simpa [f, hl] using congrFun he l
    refine Prod.ext (funext fun l ↦ ?_) ?_
    · by_cases hl : l = i
      · subst l
        exact heq.trans ((h j hne.symm).trans hep.symm)
      · exact h l hl
    · simpa [f] using congrFun he i
  have hh := card_le_card_of_injOn f (s := S ×ˢ univ) (t := univ)
    (fun _ _ ↦ mem_univ _) hi
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_univ] at hh
  exact hh

theorem ties_count (n r : ℕ) :
    ((distinct n r)ᶜ).card * 2 ^ r ≤ n ^ 2 * Fintype.card (Keys n r) := by
  let S (p : Fin n × Fin n) :=
    univ.filter fun q : Keys n r ↦ p.1 ≠ p.2 ∧ q p.1 = q p.2
  have h : (distinct n r)ᶜ ⊆ univ.biUnion S := by
    intro q hq
    have hn := mt mem_distinct.mpr (mem_compl.mp hq)
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, he, hij⟩ := hn
    exact mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨mem_univ _, hij, he⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun p _ ↦ pair_count p.1 p.2 r)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

theorem distinct_freq (n r : ℕ) :
    1 - (n : ℝ) ^ 2 / 2 ^ r ≤ freq (distinct n r) := by
  have hp : 0 < (Fintype.card (Keys n r) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : (((distinct n r)ᶜ).card : ℝ) * 2 ^ r ≤ n ^ 2 * (Fintype.card (Keys n r) : ℝ) := by
    exact_mod_cast ties_count n r
  have hc : (((distinct n r)ᶜ).card : ℝ) + (distinct n r).card =
      Fintype.card (Keys n r) := by exact_mod_cast card_compl_add_card (distinct n r)
  rw [freq, le_div_iff₀ hp, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm]
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by rw [← hc, add_sub_cancel_right])) hh

end

end

end Papers.arxiv_2611_05981.FairBits
