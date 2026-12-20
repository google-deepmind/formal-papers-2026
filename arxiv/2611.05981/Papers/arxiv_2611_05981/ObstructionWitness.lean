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

public import Papers.arxiv_2611_05981.ObstructionRates

/-!
# Mass of a fixed set of labels and marked occurrences
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open Augmentation PoissonSupport

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

/-- A certificate with I tree edges and J extra forcing occurrences.
Only the endpoints of an edge have to lie in U. The parent is uniquely forced. -/
structure Witness (U : Finset (Fin n)) (I J : Finset (Fin m)) (d : FormulaDraw n k m)
    (x : Assignment n) : Prop where
  avoids : Avoids k (drawFormula d) x
  sep : Disjoint I J
  extra : ∀ i ∈ J, supported U x (drawClause (d i))
  edge : ∀ i ∈ I, obstructed k (drawFormula d) x (drawClause (d i)) ∧
    ∃ u ∈ U, ∃ w ∈ U, Forces (drawClause (d i)) x u ∧ w ≠ u ∧ w ∈ (drawClause (d i)).vars

theorem Witness.forced (h : Witness U I J d x) (i) (hi : i ∈ I ∪ J) :
    supported U x (drawClause (d i)) := by
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨u, hu, _, _, hf, _⟩ := (h.edge i hi).2
    exact ⟨u, hu, hf⟩
  · exact h.extra i hi

theorem Witness.new_forced {a : FormulaDraw n k m} (h : Witness U I J (replace (I ∪ J) d a) x)
    (i) (hi : i ∈ I ∪ J) : supported U x (drawClause (a i)) := by
  simpa only [replace_in hi] using h.forced i hi

theorem Witness.new_marked {a : FormulaDraw n k m} (h : Witness U I J (replace (I ∪ J) d a) x)
    {A : Finset (Fin n)} (hd : Disjoint A U)
    (ha : ∀ u ∈ A, small k (drawFormula (replace (I ∪ J) d a)) x u)
    (ht : 1024 * log k ^ 6 ≤ (k : ℝ) / 32) (i) (hi : i ∈ I) :
    marked U A x (a i) := by
  have he := h.edge i hi
  rw [replace_in (mem_union_left J hi)] at he
  obtain ⟨ho, u, hu, w, hw, hf, hne, hiw⟩ := he
  exact ⟨u, hu, w, hw, hf, hne, hiw,
    (hits_lt hd ha (h.new_forced i (mem_union_left J hi)) ho).trans_le ht⟩

/-- The clause test chosen by its index. -/
@[expose] def clauseTest (I : Finset (Fin m)) (P Q : RandomClause n k → Prop)
    (i : Fin m) (c : RandomClause n k) : Prop := if i ∈ I then P c else Q c

open scoped Classical in
theorem two_products (h : k ≤ n) (hs : Disjoint I J)
    (P Q : RandomClause n k → Prop) {p q : ℝ}
    (hp : ∑ c with P c, clauseWeight h c ≤ p)
    (hq : ∑ c with Q c, clauseWeight h c ≤ q) :
    ∏ i ∈ I ∪ J, ∑ c with clauseTest I P Q i c, clauseWeight h c ≤
      p ^ I.card * q ^ J.card := by
  rw [prod_union hs]
  have hn (i : Fin m) (_ : i ∈ J ∨ i ∈ I) :
      0 ≤ ∑ c with clauseTest I P Q i c, clauseWeight h c :=
    sum_nonneg fun _ _ ↦ (clauseWeight_pos h _).le
  have hI : ∏ i ∈ I, ∑ c with clauseTest I P Q i c, clauseWeight h c ≤
      p ^ I.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun i hi ↦ hn i (.inr hi)) fun i hi ↦ ?_
    simpa only [clauseTest, ite_eq_left hi] using hp
  have hJ : ∏ i ∈ J, ∑ c with clauseTest I P Q i c, clauseWeight h c ≤
      q ^ J.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun i hi ↦ hn i (.inl hi)) fun i hi ↦ ?_
    simpa only [clauseTest, ite_eq_right (disjoint_right.mp hs hi)] using hq
  exact mul_le_mul hI hJ (prod_nonneg fun i hi ↦ hn i (.inl hi))
    ((prod_nonneg fun i hi ↦ hn i (.inr hi)).trans hI)

open scoped Classical in
theorem witness_conditional (hk : 32 ≤ k) (hkn : k ≤ n) (ht : 1024 * log k ^ 6 ≤ (k : ℝ) / 32)
    (hs : (U.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊)))
    {b : FormulaDraw n k m} (hb : Witness U I J (replace (I ∪ J) d b) x) :
    ∑ a with Witness U I J (replace (I ∪ J) d a) x, drawMass hkn a ≤
      pairRate n k U.card ^ I.card * singleRate n k U.card ^ J.card := by
  obtain ⟨A, ha, hd, hr⟩ := common_roots hb.avoids hs
  let P := marked U A x (k := k)
  let Q (c : RandomClause n k) := supported U x (drawClause c)
  have he := two_products hkn hb.sep P Q (marked_prob hk hkn ha hd x)
    (supported_prob (le_trans (by decide : 2 ≤ 32) hk) hkn U x)
  refine le_trans (prob_le hkn (I ∪ J) (fun a ↦ Witness U I J (replace (I ∪ J) d a) x)
    (clauseTest I P Q) ?_) he
  intro a ha' i hi
  unfold clauseTest
  split
  · exact ha'.new_marked hd (hr a ha'.new_forced) ht i ‹i ∈ I›
  · exact ha'.new_forced i hi

theorem witness_mass (hk : 32 ≤ k) (hkn : k ≤ n) (ht : 1024 * log k ^ 6 ≤ (k : ℝ) / 32)
    (hs : (U.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊))) (I J : Finset (Fin m)) :
    mass hkn (Witness U I J) ≤ 2 ^ U.card *
      (pairRate n k U.card ^ I.card * singleRate n k U.card ^ J.card) := by
  refine mass_bound (P := Witness U I J) hkn (I ∪ J) U
    (mul_nonneg (pow_nonneg (pair_nonneg n k U.card) I.card)
      (pow_nonneg (single_nonneg n k U.card) J.card)) (fun _ _ h ↦ h.forced) ?_
  rintro d x ⟨b, hb⟩
  exact witness_conditional hk hkn ht hs hb

end

end

end Papers.arxiv_2611_05981.Obstruction
