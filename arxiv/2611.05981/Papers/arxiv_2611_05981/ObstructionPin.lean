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

public import Papers.arxiv_2611_05981.ObstructionReplace

/-!
# Pinning assignments on the parents of marked clauses
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

/-- Solutions of the draw after deleting all marked clauses. -/
@[expose] def pool (d : FormulaDraw n k m) (K : Finset (Fin m)) :=
  solutions (drawFormula d) Kᶜ

/-- Values fixed on the variables containing the forced literals. -/
@[expose] def restrict (U : Finset (Fin n)) (x : Assignment n) : ↥U → Bool :=
  fun v ↦ x v

/-- The solutions agreeing with a prescribed pinning. -/
@[expose] def block (A : Finset (Assignment n)) (U : Finset (Fin n)) (p : ↥U → Bool) :=
  A.filter fun x ↦ restrict U x = p

/-- One unit of mass for every realized pinning, shared uniformly inside it. -/
@[expose] def share (A : Finset (Assignment n)) (U : Finset (Fin n)) (x : Assignment n) : ℝ :=
  if x ∈ A then ((block A U (restrict U x)).card : ℝ)⁻¹ else 0

theorem share_nonneg (A : Finset (Assignment n)) (U : Finset (Fin n)) (x : Assignment n) :
    0 ≤ share A U x := by
  unfold share
  split <;> positivity

theorem share_sum (A : Finset (Assignment n)) (U : Finset (Fin n)) :
    ∑ x, share A U x ≤ 2 ^ U.card := by
  have he : ∑ x, share A U x = ∑ x ∈ A, share A U x := by
    exact (sum_subset (subset_univ A) (fun x _ hx ↦ ite_eq_right hx)).symm
  rw [he, ← sum_fiberwise A (restrict U)]
  calc
    _ ≤ ∑ _p : ↥U → Bool, (1 : ℝ) := by
      refine sum_le_sum fun p _ ↦ ?_
      change ∑ x ∈ block A U p, share A U x ≤ 1
      have hx (x) (hx : x ∈ block A U p) :
          share A U x = ((block A U p).card : ℝ)⁻¹ := by
        obtain ⟨ha, hp⟩ := mem_filter.mp hx
        rw [share, ite_eq_left ha, hp]
      rw [sum_congr rfl hx, sum_const, nsmul_eq_mul]
      by_cases h : (block A U p).card = 0
      · simp [h]
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h)]
    _ = _ := by simp

/-- Every replaced clause has its only true literal in U. -/
@[expose] def supported (U : Finset (Fin n)) (x : Assignment n) (c : Clause n) : Prop :=
  ∃ v ∈ U, Forces c x v

theorem pool_of_replace {a : FormulaDraw n k m} (hx : x ∈ drawSolutions (replace K d a)) :
    x ∈ pool d K := by
  refine mem_solutions.mpr fun i hi ↦ ?_
  have h := mem_solutions.mp hx i (mem_univ _)
  simpa only [drawFormula, replace_out (mem_compl.mp hi)] using h

theorem block_sub {a : FormulaDraw n k m}
    (hf : ∀ j ∈ K, supported U x (drawClause (a j))) :
    block (pool d K) U (restrict U x) ⊆ drawSolutions (replace K d a) := by
  intro y hy
  obtain ⟨ha, hxy⟩ := mem_filter.mp hy
  refine mem_solutions.mpr fun j _ ↦ ?_
  by_cases hj : j ∈ K
  · obtain ⟨v, hv, ht⟩ := hf j hj
    have he : y v = x v := congrFun hxy ⟨v, hv⟩
    have hu := mem_sat.mp (show v ∈ sat (drawClause (a j)) x from
      ht.symm ▸ mem_singleton_self _)
    rw [drawFormula, replace_in hj]
    exact ⟨v, mem_sat.mpr ⟨hu.1, he.trans hu.2⟩⟩
  · rw [drawFormula, replace_out hj]
    exact mem_solutions.mp ha j (mem_compl.mpr hj)

theorem uniform_le {a : FormulaDraw n k m}
    (hf : ∀ j ∈ K, supported U x (drawClause (a j))) :
    uniform (replace K d a) x ≤ share (pool d K) U x := by
  by_cases hx : x ∈ drawSolutions (replace K d a)
  · have ha := pool_of_replace hx
    have hp := card_pos.mpr (show (block (pool d K) U (restrict U x)).Nonempty from
      ⟨x, mem_filter.mpr ⟨ha, rfl⟩⟩)
    rw [uniform, ite_eq_left hx, share, ite_eq_left ha]
    exact inv_anti₀ (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (card_le_card (block_sub hf)))
  · rw [uniform, ite_eq_right hx]
    exact share_nonneg ..

end

end

end Papers.arxiv_2611_05981.Obstruction
