/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.Support

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Intersections of labelled sides

Fixing any nonempty collection of coordinates gives a face. Each
additional constraint removes the vertex obtained by flipping just
that coordinate, so the dimension drops strictly.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry.CubeFrame

open ConvexPolytope

variable {n k : ℕ} (P : ConvexPolytope n) (B : CubeFrame n k)

/-- Intersect the sides through the given label for each coordinate in the index set. -/
def fixed (s t : Label k) : Set (E n) :=
  {y | y ∈ P.toSet ∧ ∀ i ∈ t, y ∈ B.side i (bit s i)}

variable {P B}

theorem IsBoundary.in_fixed (h : B.IsBoundary P) (s t : Label k) :
    B.x s ∈ B.fixed P s t := by
  exact ⟨h.in_polytope s, fun i _ => (h.label_mem_side _ _ _).mpr rfl⟩

theorem IsBoundary.fixed_face (h : B.IsBoundary P) (s t : Label k) :
    P.IsFace (B.fixed P s t) := by
  induction t using Finset.induction_on with
  | empty =>
    have he : B.fixed P s ∅ = P.toSet := by ext y; simp [fixed]
    rw [he]
    exact toSet_isFace P
  | @insert i t hi ih =>
    have he : B.fixed P s (insert i t) = B.side i (bit s i) ∩ B.fixed P s t := by
      ext y
      simp only [fixed, Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_inter_iff]
      tauto
    rw [he]
    exact isFace_inter P (h.face _ _) ih
      ⟨B.x s, (h.label_mem_side _ _ _).mpr rfl, h.in_fixed s t⟩

theorem IsBoundary.strict_fixed (h : B.IsBoundary P) (s t : Label k) (i : Fin k)
    (hi : i ∉ t) : B.fixed P s (insert i t) ⊂ B.fixed P s t := by
  refine ⟨fun _ hy => ⟨hy.1, fun l hl => hy.2 l (Finset.mem_insert_of_mem hl)⟩, ?_⟩
  intro hn
  have hm : B.x (toggle s i) ∈ B.fixed P s t := by
    refine ⟨h.in_polytope _, ?_⟩
    intro l hl
    exact (h.label_mem_side _ _ _).mpr (bit_other _ (fun he => hi (he ▸ hl)))
  have hb := (hn hm).2 i (Finset.mem_insert_self _ _)
  rw [h.label_mem_side, bit_toggle] at hb
  simp at hb

theorem IsBoundary.fixed_upper (h : B.IsBoundary P) (s t : Label k) (ht : t.Nonempty) :
    faceDim (B.fixed P s t) + t.card ≤ k := by
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ht).elim
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | hn
    · have he : B.fixed P s (insert i ∅) = B.side i (bit s i) := by
        ext y
        exact ⟨fun hy => hy.2 i (Finset.mem_insert_self _ _),
          fun hy => ⟨face_subset_toSet P (h.face _ _) hy, by simpa using hy⟩⟩
      rw [he, h.dim, Finset.card_insert_of_notMem hi, Finset.card_empty]
      have := i.isLt
      omega
    · have hlt := faceDim_lt_of_ssubset P (h.fixed_face s _) (h.fixed_face s _)
        (h.strict_fixed s t i hi)
      rw [Finset.card_insert_of_notMem hi]
      have := ih hn
      omega

theorem IsBoundary.square_constant (h : B.IsBoundary P) (hk : 3 ≤ k)
    (s : Label k) {i j : Fin k} (hij : i ≠ j) (f : E n →L[ℝ] ℝ)
    (hi : f (B.x (toggle s i)) = f (B.x s)) (hj : f (B.x (toggle s j)) = f (B.x s)) :
    f (B.x (toggle (toggle s i) j)) = f (B.x s) := by
  let t := (Finset.univ.erase i).erase j
  have ht : t.card + 2 = k := by
    have hu := Finset.card_erase_add_one (Finset.mem_univ i)
    have hv := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩ :
        j ∈ (Finset.univ : Finset (Fin k)).erase i)
    rw [Finset.card_univ, Fintype.card_fin] at hu
    unfold t
    omega
  have hdim := h.fixed_upper s t (Finset.card_pos.mp (by omega))
  let S := B.fixed P s t
  let g : Fin 2 → Fin k := ![i, j]
  have hgi : Function.Injective g := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp [g, hij, hij.symm] at he ⊢
  obtain ⟨A, _, _⟩ := h.axes h.in_polytope s
  have hm (r : Fin 2) : B.x (toggle s (g r)) ∈ S := by
    refine ⟨h.in_polytope _, ?_⟩
    intro l hl
    have ht' := Finset.mem_erase.mp hl
    apply (h.label_mem_side _ _ _).mpr
    apply bit_other
    fin_cases r
    · exact (Finset.mem_erase.mp ht'.2).1
    · exact ht'.1
  let C : AxisData S (B.x s) (fun r : Fin 2 => B.x (toggle s (g r))) :=
    ⟨h.in_fixed s t, hm, fun r => A.form (g r), fun r => A.pos (g r),
      fun r l hrl => A.off _ _ (hgi.ne hrl)⟩
  have hd : faceDim S = 2 := le_antisymm (by unfold S; omega) C.dim_lower
  have htop : B.x (toggle (toggle s i) j) ∈ S := by
    refine ⟨h.in_polytope _, ?_⟩
    intro l hl
    have ht' := Finset.mem_erase.mp hl
    rw [h.label_mem_side, bit_other _ ht'.1, bit_other _ (Finset.mem_erase.mp ht'.2).1]
  have he := C.evaluate hd htop f
  have hf (r : Fin 2) : f (B.x (toggle s (g r))) = f (B.x s) := by
    fin_cases r
    · exact hi
    · exact hj
  simp only [hf, sub_self, mul_zero, Finset.sum_const_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem IsBoundary.constant_on_labels (h : B.IsBoundary P) (hk : 3 ≤ k)
    (f : E n →L[ℝ] ℝ) (hf : ∀ i, f (B.x {i}) = f (B.x ∅)) (s : Label k) :
    f (B.x s) = f (B.x ∅) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hsmall : s.card ≤ 1
    · rcases (show s.card = 0 ∨ s.card = 1 by omega) with hz | ho
      · rw [Finset.card_eq_zero.mp hz]
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ho
        exact hf i
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    let t := (s.erase i).erase j
    have ht := ih t (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
      (Finset.erase_ssubset hi))
    have hj' : toggle t j = s.erase i := by
      unfold t toggle
      rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase
        (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)]
    have hi' : toggle t i = s.erase j := by
      unfold t toggle
      rw [Finset.erase_right_comm, ite_eq_right (Finset.notMem_erase _ _),
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, hi⟩)]
    have he : toggle (toggle t i) j = s := by
      rw [hi', toggle, ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase hj]
    have h₁ := h.square_constant hk t hij f
      (by rw [hi', ht, ih _ (Finset.erase_ssubset hj)])
      (by rw [hj', ht, ih _ (Finset.erase_ssubset hi)])
    rwa [he, ht] at h₁

end PolytopeGeometry.CubeFrame

end
end Papers.arxiv_2612_40165
