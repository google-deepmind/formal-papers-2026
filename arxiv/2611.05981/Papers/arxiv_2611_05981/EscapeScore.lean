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

public import Papers.arxiv_2611_05981.EscapeActive
public import Papers.arxiv_2611_05981.EscapeScale
public import Papers.arxiv_2611_05981.EscapeRoot
public import Papers.arxiv_2611_05981.EscapeFlow
import Mathlib.Tactic.Positivity

/-!
# Bounded local root scores

The root observable in Section 4 only reads the truncated marked ball of
clauses with one or two true literals. We formalize this property by fixing
the marked ambient draw, then allowing any subset of its occurrences. This
permits a direct application of Lemma 2.7 to an insertion, even for duplicate
clauses.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ConnectEvents Connectivity Spread

variable {n k D L : ℕ}

/-- One score for each root at a given assignment. -/
abbrev Scores (n k : ℕ) :=
  Multiset (RandomClause n k) → Assignment n → Fin n → ℝ

/-- Total score on the retained formula. -/
@[expose] noncomputable def total (g : Scores n k) (z : Assignment n)
    (S : Multiset (RandomClause n k)) : ℝ := ∑ i, g (alive S z) z i

/-- Boundedness and dependence on the truncated marked ball of active clauses. -/
structure MarkedScore (L : ℕ) (g : Scores n k) : Prop where
  unit : ∀ S z i, g S z i ∈ Set.Icc (0 : ℝ) 1
  local_read : ∀ (m : ℕ) (d : FormulaDraw n k m) (z : Assignment n),
    ∃ f : Fin n → (Finset (Fin n) × Finset (Fin m)) → ℝ,
      (∀ i B, f i B ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ I : Finset (Fin m), ∀ i, g (alive (∑ j ∈ I, {d j}) z) z i =
        f i (truncatedBall (drawFormula d) (I.filter fun j ↦ active z (d j)) L (k ^ 4) i)

variable {g : Scores n k}

theorem MarkedScore.bounds (h : MarkedScore L g) (z : Assignment n)
    (S : Multiset (RandomClause n k)) : total g z S ∈ Set.Icc (0 : ℝ) n := by
  refine ⟨sum_nonneg fun i _ ↦ (h.unit _ _ i).1, ?_⟩
  simpa [total] using sum_le_sum (s := univ) fun i _ ↦ (h.unit (alive S z) z i).2

/-- The same representation gives insensitivity to inactive insertions and
a uniform insertion bound for all clauses. -/
theorem MarkedScore.insert (h : MarkedScore L g) (z : Assignment n)
    (S : Multiset (RandomClause n k)) (c : RandomClause n k) :
    (¬active z c → total g z ({c} + S) = total g z S) ∧
      |total g z ({c} + S) - total g z S| ≤ ((2 * k * ballBound k (k ^ 4) L : ℕ) : ℝ) := by
  let d : FormulaDraw n k (S.toList.length + 1) := Fin.cons c (indexed S)
  let J := (univ : Finset (Fin (S.toList.length + 1))).erase 0
  have hJ : ∑ j ∈ J, ({d j} : Multiset (RandomClause n k)) = S := by
    have he : ∑ j, ({d j} : Multiset (RandomClause n k)) = {d 0} + S := by
      rw [Fin.sum_univ_succ]
      simp only [d, Fin.cons_succ]
      rw [show (∑ j, ({indexed S j} : Multiset (RandomClause n k))) = S from bag_indexed S]
    rw [← add_sum_erase _ _ (mem_univ 0)] at he
    exact add_left_cancel he
  obtain ⟨f, hf, hread⟩ := h.local_read _ d z
  have hi (I : Finset (Fin (S.toList.length + 1))) :
      total g z (∑ j ∈ I, {d j}) =
        ∑ i, f i (truncatedBall (drawFormula d) (I.filter fun j ↦ active z (d j)) L (k ^ 4) i) :=
    sum_congr rfl fun i _ ↦ hread I i
  have hu := hi univ
  have hj := hi J
  rw [← add_sum_erase _ _ (mem_univ 0), hJ] at hu
  rw [hJ] at hj
  rw [show d 0 = c by simp [d]] at hu
  rw [hu, hj]
  have hw (j) : (drawFormula d j).vars.card ≤ k := (mem_powersetCard.mp (d j).1.property).2.le
  constructor
  · intro hc
    have he : (univ.filter fun j ↦ active z (d j)) = J.filter fun j ↦ active z (d j) := by
      ext j
      by_cases he : j = 0
      · subst j
        simp [d, hc]
      · simp [J, he]
    rw [he]
  · exact ballSensitivity_sum hw 0 (fun j hj ↦ by simp [J, hj]) L (k ^ 4) f hf

/-- The pointwise root comparison needed from Lemma 4.11(i) on tree roots. -/
@[expose] def Dominates (D : ℕ) (K : Kernels n k) (g : Scores n k) : Prop :=
  ∀ S z i, LocallyTreeStructured (drawFormula (indexed S)) (kept S z) (2 * k + 4) D i →
    g (alive S z) z i ≤
      ∑ y, if z i ≠ y i then K (alive S z) i z y / (hammingDist z y : ℝ) else 0

open scoped Classical in
/-- A large score on the roots passing the tree test ensures high total flow. -/
theorem Dominates.mem_good {K : Kernels n k} (h : Dominates D K g) (hu : LocalUpdates D K)
    {η : ℝ} (S : Multiset (RandomClause n k)) (z : Assignment n)
    (hs : 2 * η * n ≤ ∑ i ∈ univ.filter (LocallyTreeStructured (drawFormula (indexed S))
      (kept S z) (2 * k + 4) D), g (alive S z) z i) :
    z ∈ good η K (alive S z) := by
  refine mem_filter.mpr ⟨mem_univ _, hs.trans ?_⟩
  unfold localWeight
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i hi ↦ h S z i (mem_filter.mp hi).2) ?_
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro i _ _
  exact sum_nonneg fun y _ ↦ ite_nonneg (div_nonneg (hu.nonneg _ _ _ _) (by positivity)) le_rfl

end

end Papers.arxiv_2611_05981.Escape
