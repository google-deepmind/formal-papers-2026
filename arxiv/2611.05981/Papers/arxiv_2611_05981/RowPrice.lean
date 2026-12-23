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

public import Papers.arxiv_2611_05981.RowLabelsBound
public import Papers.arxiv_2611_05981.ExplorePartition
public import Papers.arxiv_2611_05981.RowSplit

/-!
# Charging an exposed Poisson row to its multiset of labels
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k j : ℕ} {z : Assignment n} {v : Fin n} {B : Finset (Fin n)}

open ForwardForcing

/-- Aggregate conditional payoff bounds over clean rows of fixed size.
Distinct orderings with the same row bag are charged together, so
the events being added are disjoint. -/
theorem row_price (hk : 2 ≤ k) (hkn : k ≤ n) (m : ℕ) (z : Assignment n) (v : Fin n)
    (B : Finset (Fin n)) (A E : RowEvent n k)
    (hA : ∀ S c, Forces (drawClause c) z v → (A ({c} + S) ↔ A S))
    (j : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ d : Fin j → RowClause k z v, RowClean z v B d →
      let D := fun S : Multiset (RandomClause n k) ↦ A S ∧
        S.filter (fun c ↦ Forces (drawClause c) z v) = bag (fun i ↦ (d i).val)
      risk hkn m D * q ≤ risk hkn m (fun S ↦ D S ∧ E S)) :
    risk hkn m A * countMass (forcingMean n k m) j *
      (((univ.filter (RowClean z v B (k := k) (j := j))).card : ℝ) /
        (Fintype.card (RowClause k z v) : ℝ) ^ j) * q ≤
      risk hkn m (fun S ↦ (A S ∧ E S) ∧
        (S.filter (fun c ↦ Forces (drawClause c) z v)).card = j) := by
  classical
  let P := fun c : RandomClause n k ↦ Forces (drawClause c) z v
  let G := univ.filter (RowClean z v B (k := k) (j := j))
  let pack := fun d : Fin j → RowClause k z v ↦ bag (fun i ↦ (d i).val)
  let I := G.image pack
  let D := fun C S ↦ A S ∧ S.filter P = C
  let F := fun C S ↦ D C S ∧ E S
  have hd := risk_partition hkn m I D (fun _ _ _ _ _ hx hy ↦ hx.2.symm.trans hy.2)
  have hf := risk_partition hkn m I F (fun _ _ _ _ _ hx hy ↦ hx.1.2.symm.trans hy.1.2)
  rw [rowMean_eq hk hkn m z v]
  refine (mul_le_mul_of_nonneg_right
    (row_split hkn m P A hA (rowClause_pos hk hkn z v) j G) hq).trans ?_
  calc
    _ ≤ (∑ C ∈ I, risk hkn m (D C)) * q := by
      rw [hd]
      refine mul_le_mul_of_nonneg_right (risk_mono ?_) hq
      rintro S ⟨ha, d, hd', he⟩
      exact ⟨pack d, mem_image_of_mem pack hd', ha, he⟩
    _ ≤ ∑ C ∈ I, risk hkn m (F C) := by
      rw [sum_mul]
      refine sum_le_sum ?_
      intro C hC
      obtain ⟨d, hd', rfl⟩ := mem_image.mp hC
      exact h d (mem_filter.mp hd').2
    _ ≤ _ := by
      rw [hf]
      apply risk_mono
      rintro S ⟨C, hC, ⟨ha, he⟩, hs⟩
      obtain ⟨d, _, rfl⟩ := mem_image.mp hC
      exact ⟨⟨ha, hs⟩, by rw [he]; simp [pack, bag, Multiset.card_sum]⟩

end

end Papers.arxiv_2611_05981.LocalRepair
