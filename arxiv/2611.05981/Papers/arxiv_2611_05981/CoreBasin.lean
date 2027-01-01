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

public import Papers.arxiv_2611_05981.CoreRow

/-!
# A common bound for backward reachability and directed cycles
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}

/-- Every surviving partner set of this row meets T. -/
@[expose] def Meets (U T : Finset (Fin n)) (v : Fin n) (y : Row n) :=
  y.degree ((U.erase v) \ T) = 0

theorem Meets.mono {y : Row n} (h : Meets U S v y) (hs : S ⊆ T) : Meets U T v y := by
  unfold Meets at *
  have hg := y.mono (sdiff_subset_sdiff (Subset.refl (U.erase v)) hs)
  rw [h] at hg
  omega

/-- The flippability test directly in terms of partner profiles. -/
@[expose] def Flips (U : Finset (Fin n)) (r : Fin n → Row n) (S : Finset (Fin n)) :=
  S ⊆ U ∧ ∀ v ∈ S, Meets U S v (r v)

/-- The test on single rows only, allowing all of A unconditionally. -/
@[expose] def Admissible (U H A : Finset (Fin n)) (r : Fin n → Row n) (T : Finset (Fin n)) :=
  ∀ v ∈ T, v ∈ A ∨ v ∈ H ∧ Meets U T v (r v)

open scoped Classical in
/-- The largest admissible set. Unlike the least fixed point, it also
includes directed cycles and vertices with paths to them. -/
@[expose] def basin (U H A : Finset (Fin n)) (r : Fin n → Row n) :=
  univ.filter fun v ↦ ∃ T, Admissible U H A r T ∧ v ∈ T

theorem mem_basin : v ∈ basin U H A r ↔ ∃ T, Admissible U H A r T ∧ v ∈ T := by
  simp [basin]

theorem Admissible.sub (h : Admissible U H A r T) : T ⊆ basin U H A r :=
  fun _ hv ↦ mem_basin.mpr ⟨T, h, hv⟩

theorem basin_fixed : v ∈ basin U H A r ↔ v ∈ A ∨ v ∈ H ∧ Meets U (basin U H A r) v (r v) := by
  have ht : Admissible U H A r (basin U H A r) := by
    intro i hi
    obtain ⟨T, h, hu⟩ := mem_basin.mp hi
    exact (h i hu).imp_right fun hh ↦ ⟨hh.1, hh.2.mono h.sub⟩
  refine ⟨ht v, fun h ↦ mem_basin.mpr
    ⟨insert v (basin U H A r), ?_, mem_insert_self _ _⟩⟩
  intro i hi
  have hx : i ∈ A ∨ i ∈ H ∧ Meets U (basin U H A r) i (r i) := by
    rcases mem_insert.mp hi with rfl | hj
    · exact h
    · exact ht i hj
  exact hx.imp_right fun hh ↦ ⟨hh.1, hh.2.mono (subset_insert _ _)⟩

theorem start_sub (U H A : Finset (Fin n)) (r : Fin n → Row n) : A ⊆ basin U H A r :=
  fun _ hi ↦ basin_fixed.mpr (Or.inl hi)

theorem basin_sub (ha : A ⊆ U) (hh : H ⊆ U) : basin U H A r ⊆ U :=
  fun _ hi ↦ (basin_fixed.mp hi).elim (fun h ↦ ha h) fun h ↦ hh h.1

theorem basin_extra (U H A : Finset (Fin n)) (r : Fin n → Row n) :
    basin U H A r \ A ⊆ H \ A := by
  intro i hi
  obtain ⟨ht, hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨((basin_fixed.mp ht).resolve_left hn).1, hn⟩

theorem Flips.in_basin (h : Flips U r S) (ha : S \ H ⊆ A) : S ⊆ basin U H A r := by
  apply Admissible.sub
  intro i hi
  by_cases hh : i ∈ H
  · exact .inr ⟨hh, h.2 i hi⟩
  · exact .inl (ha (mem_sdiff.mpr ⟨hi, hh⟩))

/-- A possible value of the largest set gives one row test for each
single vertex outside A, including a negative test outside the set. -/
theorem basin_status (he : basin U H A r = T) (hv : v ∈ H \ A) :
    Meets U T v (r v) ↔ v ∈ T \ A := by
  rw [← he, mem_sdiff, basin_fixed]
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hv
  simp [hi, hn]

end

end

end Papers.arxiv_2611_05981.CoreLaw
