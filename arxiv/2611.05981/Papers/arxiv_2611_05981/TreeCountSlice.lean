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

public import Papers.arxiv_2611_05981.TreeCountCover

/-!
# Fixing the parent spin while adding its clauses one at a time
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

open BooleanFunction

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {c : Bool}

/-- All child supports have been imposed, and K lists the parent clauses
imposed so far. The parent's own bit is fixed to c. -/
structure Fits (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (t r : ℕ)
    (v : Fin n) (x : Assignment n) (R : Finset (Fin n)) (K : Finset (Fin m))
    (c : Bool) (y : Assignment n) : Prop where
  bit : y v = c
  part : ∀ j ∈ branches F I o r v, ∀ u ∈ (F j).vars.erase v,
    y ∈ supportAt F I x (below F I o t (r + 1) u) R
  sat : Satisfies F K y

open scoped Classical in
/-- The slice of assignments satisfying a partial list of parent clauses. -/
@[expose] def slice (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (t r : ℕ)
    (v : Fin n) (x : Assignment n) (R : Finset (Fin n)) (K : Finset (Fin m)) (c : Bool) :=
  univ.filter (Fits F I o t r v x R K c)

theorem mem_slice :
    y ∈ slice F I o t r v x R K c ↔ Fits F I o t r v x R K c y := by
  simp [slice]

theorem slice_insert :
    slice F I o t r v x R (insert j K) c =
      (slice F I o t r v x R K c).filter fun y ↦ (sat (F j) y).Nonempty := by
  ext z
  rw [mem_filter, mem_slice, mem_slice]
  constructor
  · intro h
    exact ⟨⟨h.bit, h.part, fun a ha ↦ h.sat _ (mem_insert_of_mem ha)⟩,
      h.sat _ (mem_insert_self ..)⟩
  · rintro ⟨h, he⟩
    refine ⟨h.bit, h.part, ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact he
    · exact h.sat a ha

theorem slice_full (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hR : Inside F I o H R)
    (hp : v ∉ R) (c : Bool) :
    slice F I o t r v x R (branches F I o r v) c =
      (supportAt F I x (below F I o (t + 1) r v) R).filter fun y ↦ y v = c := by
  ext z
  rw [mem_slice, mem_filter, mem_supportAt]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, h.bit⟩
    · intro j hj hh
      rcases cover_clause ha ht hv hR hj hh with hr | hb | ⟨a, ha', u, hu, hsub⟩
      · obtain ⟨w, hw⟩ := hx j hj
        obtain ⟨hwj, he⟩ := mem_sat.mp hw
        rcases mem_below_step.mp (hh hwj) with rfl | ⟨a, ha', u, hu, hw'⟩
        · exact (hp (hr hwj)).elim
        have hg := (mem_supportAt.mp (h.part a ha' u hu)).2 w hw' (hr hwj)
        exact ⟨w, mem_sat.mpr ⟨hwj, hg.trans he⟩⟩
      · exact h.sat _ hb
      · exact (mem_supportAt.mp (h.part a ha' u hu)).1 j hj hsub
    · intro w hw hr
      rcases mem_below_step.mp hw with rfl | ⟨a, ha', u, hu, hw'⟩
      · exact (hp hr).elim
      exact (mem_supportAt.mp (h.part a ha' u hu)).2 w hw' hr
  · rintro ⟨⟨hc, he⟩, hz⟩
    refine ⟨hz, ?_, fun j hj ↦ hc j (branch_mem hj).1 (branch_inside hj)⟩
    intro j hj u hu
    refine mem_supportAt.mpr ⟨fun a ha hs ↦ hc a ha (hs.trans (child_inside hj hu)), ?_⟩
    exact fun i hi ↦ he i (child_inside hj hu hi)

theorem slice_flip (hv : v ∈ layer F I o r)
    (hy : y ∈ slice F I o t r v x R ∅ c) :
    flipCoord v y ∈ slice F I o t r v x R ∅ (!c) := by
  have h := mem_slice.mp hy
  refine mem_slice.mpr ⟨by rw [flipCoord_same, h.bit], ?_, by simp [Satisfies]⟩
  intro j hj u hu
  refine supportAt_local (h.part j hj u hu) ?_
  intro i hi
  apply flipCoord_of_ne
  rintro rfl
  exact children_deeper (t := t) hv hj (mem_biUnion.mpr ⟨u, hu, hi⟩) (layer_near hv)

theorem slice_empty (hv : v ∈ layer F I o r) (c : Bool) :
    (slice F I o t r v x R ∅ c).card = (slice F I o t r v x R ∅ (!c)).card := by
  refine card_bij' (fun y _ ↦ flipCoord v y) (fun y _ ↦ flipCoord v y)
    (fun _ ↦ slice_flip hv) ?_ (fun _ _ ↦ flipCoord_flipCoord ..)
    (fun _ _ ↦ flipCoord_flipCoord ..)
  exact fun _ he ↦ by simpa using slice_flip hv he

end

end

end Papers.arxiv_2611_05981.Reveal
