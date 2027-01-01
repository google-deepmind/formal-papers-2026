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

public import Papers.arxiv_2611_05981.ExplorePartition
public import Papers.arxiv_2611_05981.RowWitness

/-!
# Revealing a fresh forcing row before continuing with its children
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

variable {n k m b j J r : ℕ} {hkn : k ≤ n} {z : Assignment n} {v : Fin n}
  {B W : Finset (Fin n)} {A E : RowEvent n k} {δ ε : ℝ} {T : Trial}
  {p : Option ℕ → ℝ}

/-- The exact row of a variable, with the order of clauses forgotten. -/
@[expose] def rowIs (z : Assignment n) (v : Fin n) (d : Fin j → RowClause k z v) :
    RowEvent n k := fun S ↦
  S.filter (fun c ↦ Forces (drawClause c) z v) = bag (fun i ↦ (d i).val)

theorem past_row (ha : Past z B A) (v : Fin n) (d : Fin j → RowClause k z v) :
    Past z (insert v B) (fun S ↦ A S ∧ rowIs z v d S) := by
  intro u hu S c hf
  rw [mem_insert, not_or] at hu
  obtain ⟨hne, hb⟩ := hu
  have hh : ¬Forces (drawClause c) z v :=
    fun h ↦ hne (singleton_injective (hf.symm.trans h))
  apply and_congr (ha u hb S c hf)
  simp [rowIs, hh]

/-- After the offspring count has been fixed, the remaining trial runs
the child procedure once for each clause. The witness uses only fresh labels. -/
@[expose] def Descend (hkn : k ≤ n) (m : ℕ) (z : Assignment n) (v : Fin n)
    (B W : Finset (Fin n)) (r : ℕ) (T : Trial) (b : ℕ) (δ : ℝ)
    (d : Fin j → RowClause k z v) : Prop :=
  ∃ (R : Witness n k) (c : ℕ) (η : ℝ), c ≤ b ∧ η ≤ δ ∧
    Simulates hkn m z (insert v B) W (required T j) R c η ∧
    ∀ x U S, v ∉ U → rowIs z v d S → R x U S →
      rootW r z v (x.map Nat.succ) (insert v U) S

theorem price_after (hv : v ∉ B ∪ W) (ha : Past z B A)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hc : Continues hkn m z B W A E (rootW r z v) (b + 1) p)
    (d : Fin j → RowClause k z v) (hs : Descend hkn m z v B W r T b δ d) :
    let D := fun S ↦ A S ∧ rowIs z v d S
    risk hkn m D * max 0 (testMean (required T j) (fun x ↦ p (x.map Nat.succ)) - δ) ≤
      risk hkn m (fun S ↦ D S ∧ E S) := by
  obtain ⟨R, c, η, hcb, hη, ht, hw⟩ := hs
  intro D
  rw [mul_max_of_nonneg _ _ (row_risk_nonneg _ _ _), mul_zero]
  refine max_le (row_risk_nonneg _ _ _) (le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hη _) (row_risk_nonneg _ _ _))
    (ht D E _ (past_row ha v d) (fun x ↦ hp _) ?_))
  intro x U G hu hd hG hx
  refine hc (x.map Nat.succ) (insert v U) G ?_ ?_ ?_ ?_
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ (hu.trans hcb))
  · exact disjoint_insert_left.mpr ⟨hv, Disjoint.mono_right
      (union_subset_union_left (subset_insert _ _)) hd⟩
  · simpa only [union_insert, insert_union] using hG
  · intro S hg
    obtain ⟨⟨hA, hr⟩, h⟩ := hx S hg
    have hn : v ∉ U := fun hm ↦ disjoint_left.mp hd hm
      (mem_union_left _ (mem_insert_self _ _))
    exact ⟨hA, hw x U S hn hr h⟩

private theorem required_failure (j : ℕ) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    testMean (required (trivialTrial none) (j + 1)) p = p none := by
  have h := trivial_failure 0
  rw [required, test_pair h (h.required j) _ hp, test_trivial]
  have hs := (h.required j).total.mul_right (p none)
  rw [one_mul] at hs
  exact hs.tsum_eq

/-- At the boundary the exploration still samples the number of forcing
clauses. Precisely zero clauses yields a successful leaf. -/
theorem descend_zero (hd : 0 ≤ δ) (d : Fin j → RowClause k z v) :
    Descend hkn m z v B W 0 (trivialTrial none) 0 δ d := by
  let R : Witness n k := fun x _ _ ↦ (j = 0 ∧ x = some 0) ∨ x = none
  refine ⟨R, 0, δ, le_rfl, le_rfl, ?_, fun _ _ _ _ h hh ↦ rootW_zero d h hh⟩
  intro A E p ha hp hc
  have go (x) (hx : (j = 0 ∧ x = some 0) ∨ x = none) :=
    hc x ∅ A (by simp) (by simp) (by simpa using ha) (fun _ h ↦ ⟨h, hx⟩)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (row_risk_nonneg _ _ _)) ?_
  · exact hd
  cases j with
  | zero =>
    rw [required, test_trivial]
    exact go _ (.inl ⟨rfl, rfl⟩)
  | succ j =>
    rw [required_failure j hp]
    exact go _ (.inr rfl)

end

end

end Papers.arxiv_2611_05981.LocalRepair
