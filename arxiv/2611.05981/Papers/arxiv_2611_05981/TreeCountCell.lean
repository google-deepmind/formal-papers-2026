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

public import Papers.arxiv_2611_05981.TreeCountTranscript

/-!
# The planted marginal in the actual uniform resampling class
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {fs : List (Rule n)}

theorem cell_support :
    cell F I R fs x = supportAt F I x univ (run x fs R) := by
  ext z
  simp only [mem_cell, mem_supportAt, Satisfies, subset_univ, mem_univ, true_implies]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ eq_comm

theorem heat_flip (hx : Satisfies F I x) (R : Finset (Fin n)) (fs : List (Rule n)) (o : Fin n) :
    (∑ y, if x o ≠ y o then heat F I R fs x y else 0) =
      probAt F I x univ (run x fs R) o (!x o) := by
  rw [probAt_eq hx, ← cell_support, ← sum_filter]
  simp only [heat, hx, true_and, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  suffices ((univ.filter fun y : Assignment n ↦ x o ≠ y o).filter
      fun y ↦ y ∈ cell F I R fs x) = (cell F I R fs x).filter (fun y ↦ y o = (!x o)) by
    rw [this]
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [and_comm]
  exact and_congr_right fun _ ↦ by cases x o <;> cases y o <;> simp

theorem root_support (hx : Satisfies F I x) (hR : (near F I o L)ᶜ ⊆ R)
    (z : Assignment n) :
    z ∈ supportAt F I x univ R ↔
      z ∈ supportAt F I x (near F I o (L + 1)) R ∧
        ∀ i ∈ (univ : Finset (Fin n)), i ∉ near F I o (L + 1) → z i = x i := by
  simp only [mem_supportAt, subset_univ, true_implies, mem_univ]
  constructor
  · rintro ⟨hs, hp⟩
    exact ⟨⟨fun j hj _ ↦ hs j hj, fun i _ ↦ hp i⟩, fun i hi ↦
      hp i (hR (mem_compl.mpr (fun h ↦ hi (near_mono (Nat.le_succ _) h))))⟩
  · rintro ⟨⟨hs, hp⟩, ho⟩
    have he (i) (hi : i ∈ R) : z i = x i := by
      by_cases h : i ∈ near F I o (L + 1)
      · exact hp i h hi
      exact ho i h
    refine ⟨?_, he⟩
    intro j hj
    by_cases hh : (F j).vars ⊆ R
    · obtain ⟨u, hu⟩ := hx j hj
      obtain ⟨hu, hg⟩ := mem_sat.mp hu
      exact ⟨u, mem_sat.mpr ⟨hu, (he u (hh hu)).trans hg⟩⟩
    obtain ⟨u, hu, hu'⟩ := not_subset.mp hh
    have hn : u ∈ near F I o L := by_contra fun h ↦ hu' (hR (mem_compl.mpr h))
    exact hs j hj (fun _ hw ↦ near_step hn hj hu hw)

theorem heat_flip_root (hx : Satisfies F I x) (o : Fin n) (k L : ℕ) (b : Assignment n) :
    (∑ y, if x o ≠ y o then heat F I (initial F I o L b) (rules F I o k L) x y else 0) =
      probAt F I x (near F I o (L + 1)) (revealed F I o k L x b) o (!x o) := by
  rw [heat_flip hx]
  exact probAt_of_support hx hx (root_support hx (exterior_revealed _ _ _ _ _ _ _))
    (root_mem_ball _ _ _) _

end

end

end Papers.arxiv_2611_05981.Reveal
