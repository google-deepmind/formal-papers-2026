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

public import Papers.arxiv_2611_05981.PruneSupport

/-!
# Projecting a sequence of disjoint reveal operations onto one block
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- Two histories have revealed the same set of coordinates inside U. -/
@[expose] def Pins (U R P : Finset (Fin n)) : Prop := ∀ i ∈ U, i ∈ R ↔ i ∈ P

theorem Pins.refl (U R : Finset (Fin n)) : Pins U R R := fun _ _ ↦ Iff.rfl

theorem Pins.trans {Q : Finset (Fin n)} (h : Pins U R P) (h' : Pins U P Q) : Pins U R Q :=
  fun i hi ↦ (h i hi).trans (h' i hi)

theorem Pins.symm (h : Pins U R P) : Pins U P R := fun i hi ↦ (h i hi).symm

theorem Pins.restrict (h : Pins U R P) (hv : V ⊆ U) : Pins V R P := fun i hi ↦ h i (hv hi)

theorem Pins.diff (h : Pins U R P) : U \ R = U \ P := by
  ext i
  rw [mem_sdiff, mem_sdiff]
  exact and_congr_right (fun hi ↦ not_congr (h i hi))

/-- The block can only expose variables in U, and its decisions read only
the revealed portion of U. -/
structure Acts (x : Assignment n) (U : Finset (Fin n)) (fs : List (Rule n)) : Prop where
  stays : ∀ R, run x fs R ⊆ R ∪ U
  reads : ∀ {R P}, Pins U R P → Pins U (run x fs R) (run x fs P)

variable {fs gs : List (Rule n)}

theorem run_append (x : Assignment n) (fs gs : List (Rule n)) (R : Finset (Fin n)) :
    run x (fs ++ gs) R = run x gs (run x fs R) := by
  induction fs generalizing R with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem Acts.nil (x : Assignment n) (U : Finset (Fin n)) : Acts x U [] :=
  ⟨fun _ ↦ subset_union_left, fun h ↦ h⟩

theorem acts_single {f : Rule n} (hs : ∀ R, f R (fun i ↦ x i) ⊆ U)
    (he : ∀ R P, Pins U R P → f R (fun i ↦ x i) = f P (fun i ↦ x i)) : Acts x U [f] := by
  constructor
  · exact fun R ↦ union_subset subset_union_left ((hs R).trans subset_union_right)
  · intro R P h i hi
    simp only [run, mem_union, h i hi, he R P h]

theorem Acts.append (h : Acts x U fs) (h' : Acts x U gs) : Acts x U (fs ++ gs) := by
  constructor
  · intro R
    rw [run_append]
    exact (h'.stays _).trans (union_subset (h.stays _) subset_union_right)
  · intro R P hh
    rw [run_append, run_append]
    exact h'.reads (h.reads hh)

theorem Acts.outside (h : Acts x U fs) (hi : u ∉ U) :
    u ∈ run x fs R ↔ u ∈ R :=
  ⟨fun hu ↦ (mem_union.mp (h.stays R hu)).resolve_right hi, fun hu ↦ subset_run x fs R hu⟩

theorem Acts.enlarge (h : Acts x U fs) (hu : U ⊆ V) : Acts x V fs := by
  refine ⟨fun R ↦ (h.stays R).trans (union_subset subset_union_left
    (hu.trans subset_union_right)), ?_⟩
  intro R P he i hi
  by_cases hh : i ∈ U
  · exact h.reads (he.restrict hu) i hh
  · rw [h.outside hh, h.outside hh]
    exact he i hi

variable {α : Type*} {f : α → List (Rule n)} {S : α → Finset (Fin n)}

theorem acts_flat {as : List α} (hs : ∀ a ∈ as, Acts x U (f a)) :
    Acts x U (as.flatMap f) := by
  induction as with
  | nil => exact Acts.nil _ _
  | cons a as ih =>
    rw [List.flatMap_cons]
    exact (hs a (by simp)).append (ih fun b hb ↦ hs b (by simp [hb]))

private theorem skip_flat {as : List α} (hs : ∀ a ∈ as, Acts x (S a) (f a))
    (hd : ∀ a ∈ as, Disjoint U (S a)) : Pins U (run x (as.flatMap f) R) R := by
  induction as generalizing R with
  | nil => exact Pins.refl _ _
  | cons a as ih =>
    rw [List.flatMap_cons, run_append]
    refine (ih (fun b hb ↦ hs b (by simp [hb])) (fun b hb ↦ hd b (by simp [hb]))).trans ?_
    exact fun i hi ↦ (hs a (by simp)).outside (disjoint_left.mp (hd a (by simp)) hi)

/-- Each block sees its own original local history irrespective of the
order of the other, disjoint blocks. -/
theorem project_flat {as : List α} {a : α} (hn : as.Nodup)
    (hs : ∀ b ∈ as, Acts x (S b) (f b))
    (hd : ∀ b ∈ as, a ≠ b → Disjoint (S a) (S b)) (ha : a ∈ as) :
    Pins (S a) (run x (as.flatMap f) R) (run x (f a) R) := by
  induction as generalizing R with
  | nil => simp at ha
  | cons b as ih =>
    rw [List.flatMap_cons, run_append]
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hn
    have hs' := fun c (hc : c ∈ as) ↦ hs c (List.mem_cons_of_mem _ hc)
    have hd' := fun c (hc : c ∈ as) ↦ hd c (List.mem_cons_of_mem _ hc)
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact skip_flat hs' (fun c hc ↦ hd' c hc fun h ↦ hb (h ▸ hc))
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha')
      refine (ih hn hs' hd' ha').trans ((hs a ha).reads ?_)
      exact fun i hi ↦ (hs b (by simp)).outside (disjoint_left.mp (hd b (by simp) hne) hi)

end

end

end Papers.arxiv_2611_05981.Reveal
