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

public import Papers.arxiv_2611_05981.CoreSwap

/-!
# A recursion for the maximum supported set
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

/-- A row observation gives the forcing degree, truncated at two,
as a monotone function of the set under consideration. -/
structure Rule (n : ℕ) (A : Type) where
  /-- The three possibilities are zero, one and at least two. -/
  count : Finset (Fin n) → Fin n → A → Fin 3
  /-- Adding available partners can only increase the count. -/
  mono : ∀ {U V}, U ⊆ V → ∀ i a, count U i a ≤ count V i a

variable {n : ℕ} {A : Type} {U V B : Finset (Fin n)} {v : Fin n}
  {D E : Rule n A} {r t : Fin n → A}

/-- With B pinned, every other member must have a surviving clause. -/
@[expose] def Alive (D : Rule n A) (r : Fin n → A) (B U : Finset (Fin n)) :=
  ∀ i ∈ U \ B, 0 < D.count U i (r i)

open scoped Classical in
/-- Largest supported set when vertices of B are exempt from the test. -/
@[expose] def pinned (D : Rule n A) (r : Fin n → A) (B : Finset (Fin n)) :=
  univ.filter fun i ↦ ∃ U, Alive D r B U ∧ i ∈ U

theorem mem_pinned : v ∈ pinned D r B ↔ ∃ U, Alive D r B U ∧ v ∈ U := by
  simp [pinned]

theorem Alive.sub (h : Alive D r B U) : U ⊆ pinned D r B :=
  fun _ hi ↦ mem_pinned.mpr ⟨U, h, hi⟩

theorem pin_sub (D : Rule n A) (r : Fin n → A) (B : Finset (Fin n)) :
    B ⊆ pinned D r B := Alive.sub (by simp [Alive])

theorem pin_alive (D : Rule n A) (r : Fin n → A) (B : Finset (Fin n)) :
    Alive D r B (pinned D r B) := by
  intro i hi
  obtain ⟨hv, hn⟩ := mem_sdiff.mp hi
  obtain ⟨U, ha, hu⟩ := mem_pinned.mp hv
  exact (ha i (mem_sdiff.mpr ⟨hu, hn⟩)).trans_le (D.mono ha.sub i _)

/-- No additional set can support itself using U as a base.
This depends only on rows outside U. -/
@[expose] def MaximalAt (D : Rule n A) (U : Finset (Fin n)) (r : Fin n → A) :=
  ∀ V, Alive D r U V → V ⊆ U

theorem outside (D : Rule n A) (U : Finset (Fin n)) : Outside U (MaximalAt D U) := by
  intro r t he
  have h (V) : Alive D r U V ↔ Alive D t U V := by
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    rw [he i (mem_sdiff.mp hi).2]
  simp only [MaximalAt, h]

theorem pinned_eq (hb : B ⊆ U) :
    pinned D r B = U ↔ MaximalAt D U r ∧ Alive D r B U := by
  constructor
  · rintro rfl
    refine ⟨fun V h ↦ ?_, pin_alive _ _ _⟩
    have ha : Alive D r B (pinned D r B ∪ V) := by
      intro i hi
      obtain ⟨hu, hn⟩ := mem_sdiff.mp hi
      by_cases hp : i ∈ pinned D r B
      · exact (pin_alive D r B i (mem_sdiff.mpr ⟨hp, hn⟩)).trans_le
          (D.mono subset_union_left i _)
      · exact (h i (mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_left hp, hp⟩)).trans_le
          (D.mono subset_union_right i _)
    exact subset_union_right.trans ha.sub
  · rintro ⟨h, ha⟩
    refine Subset.antisymm (h _ ?_) ha.sub
    intro i hi
    exact pin_alive D r B i (sdiff_subset_sdiff (Subset.refl _) hb hi)

variable [Fintype A]

/-- Probability of no extension when the entire set is pinned. -/
@[expose] def barrier (p : Fin n → Dist A) (D : Rule n A) (U : Finset (Fin n)) :=
  (draw p).pr (MaximalAt D U)

theorem prob_pinned (p : Fin n → Dist A) (D : Rule n A) (hb : B ⊆ U) :
    (draw p).pr (fun r ↦ pinned D r B = U) =
      barrier p D U * ∏ i ∈ U \ B, (p i).pr (fun a ↦ 0 < D.count U i a) := by
  rw [(draw p).congr (fun _ ↦ pinned_eq hb)]
  exact factor p (outside D U) (fun i a ↦ 0 < D.count U i a) sdiff_subset

end

end

end Papers.arxiv_2611_05981.CoreLaw
