module

/-
Adapted from §4 of Sanjit Singh Mehat, “A proper Euler magic matrix of order 6”,
arXiv:2608.15318v1, https://arxiv.org/abs/2608.15318v1 (copyright 2026 the author).
The paper is licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
without warranties as described at https://creativecommons.org/licenses/by/4.0/legalcode.
This AI-assisted Lean translation proves the exhaustive permutation check for both
published witnesses. Released under Apache 2.0 as described in the project LICENSE.
-/

public import Papers.arxiv_2608_15318.Witnesses
import all Papers.arxiv_2608_15318.Witnesses
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-!
# Exact good-permutation sets for the two order-six witnesses

This extends the two membership statements in `Witnesses` to the exhaustive claim
in §4 of S. S. Mehat, *A proper Euler magic matrix of order 6*, arXiv:2608.15318v1.
-/

public section

namespace Papers.arxiv_2608_15318

private def squaredSum (M : Matrix (Fin 6) (Fin 6) ℤ) (cols : List (Fin 6)) : ℤ :=
  match cols with
  | [a, b, c, d, e, f] =>
    M 0 a ^ 2 + (M 1 b ^ 2 + (M 2 c ^ 2 + (M 3 d ^ 2 + (M 4 e ^ 2 + M 5 f ^ 2))))
  | _ => 0

private def goodPermutationsAreDiagonals (M : Matrix (Fin 6) (Fin 6) ℤ) (γ : ℤ) : Bool :=
  ((List.finRange 6).permutations'.filter (fun cols => squaredSum M cols = γ)).all
    (fun cols => cols == List.finRange 6 || cols == (List.finRange 6).reverse)

private theorem eq_one_or_rev_of_check {M : Matrix (Fin 6) (Fin 6) ℤ} {γ : ℤ}
    (checked : goodPermutationsAreDiagonals M γ = true) {σ : Equiv.Perm (Fin 6)}
    (h : IsGoodPerm M γ σ) : σ = 1 ∨ σ = Fin.revPerm := by
  have hmem : List.ofFn σ ∈ (List.finRange 6).permutations' := by
    rw [List.mem_permutations', List.ofFn_eq_map]
    exact σ.map_finRange_perm
  have hsum : squaredSum M (List.ofFn σ) = γ := by
    rw [isGoodPerm_def] at h
    simpa [Fin.sum_univ_succ, List.ofFn_succ, squaredSum] using h
  have hcols := List.all_eq_true.mp checked (List.ofFn σ)
    (List.mem_filter.mpr ⟨hmem, decide_eq_true hsum⟩)
  simp only [Bool.or_eq_true, beq_iff_eq] at hcols
  change List.ofFn σ = List.ofFn (⇑(1 : Equiv.Perm (Fin 6))) ∨
    List.ofFn σ = List.ofFn (⇑(Fin.revPerm : Equiv.Perm (Fin 6))) at hcols
  exact hcols.imp (fun e => Equiv.ext (congrFun (List.ofFn_injective e)))
    (fun e => Equiv.ext (congrFun (List.ofFn_injective e)))

private theorem witnessM_checked : goodPermutationsAreDiagonals witnessM 18500 = true := by
  decide +kernel

private theorem witnessM'_checked : goodPermutationsAreDiagonals witnessM' 43290 = true := by
  decide +kernel

/-- The identity and reversal exhaust the good permutations of the first witness (§4). -/
theorem witnessM_goodPerm_iff (σ : Equiv.Perm (Fin 6)) :
    IsGoodPerm witnessM 18500 σ ↔ σ = 1 ∨ σ = Fin.revPerm := by
  refine ⟨eq_one_or_rev_of_check witnessM_checked, ?_⟩
  rintro (rfl | rfl)
  · exact witnessM_goodPerms.1
  · exact witnessM_goodPerms.2

/-- The identity and reversal exhaust the good permutations of the second witness (§4). -/
theorem witnessM'_goodPerm_iff (σ : Equiv.Perm (Fin 6)) :
    IsGoodPerm witnessM' 43290 σ ↔ σ = 1 ∨ σ = Fin.revPerm := by
  refine ⟨eq_one_or_rev_of_check witnessM'_checked, ?_⟩
  rintro (rfl | rfl)
  · exact witnessM'_goodPerms.1
  · exact witnessM'_goodPerms.2

end Papers.arxiv_2608_15318
