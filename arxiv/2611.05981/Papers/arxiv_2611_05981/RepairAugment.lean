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

public import Papers.arxiv_2611_05981.RepairAugmentPath

/-!
# The two augmentations of Algorithm 3

A pair matching is encoded by assigning the lower of each pair to the first
copy and the higher to the second. Both new copies are matched successively,
in that order, by first shortest alternating paths. Hall's condition for the
enlarged family suffices for both searches.
-/

namespace Papers.arxiv_2611_05981.PairMatching

public section

open Finset RepairAugment

variable {n m : ℕ} {F : Formula n m} {J : Finset (Fin m)}

/-- The order of the left vertices uses the clause index before the copy bit. -/
abbrev Copy (m : ℕ) := Fin m ×ₗ Bool

/-- Left vertices for the current matched occurrences. -/
@[expose] def copies (J : Finset (Fin m)) : Finset (Copy m) :=
  univ.filter fun a ↦ (ofLex a).1 ∈ J

@[simp] theorem mem_copies {a : Copy m} : a ∈ copies J ↔ (ofLex a).1 ∈ J := by
  simp [copies]

/-- Both copies have the original clause scope. -/
@[expose] def neighbors (F : Formula n m) (a : Copy m) := (F (ofLex a).1).vars

theorem copies_insert (J : Finset (Fin m)) (j : Fin m) :
    copies (insert j J) = insert (toLex (j, true)) (insert (toLex (j, false)) (copies J)) := by
  ext a
  obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective a
  cases b <;> simp [mem_copies]

private def select (d : Fin n) (s : Finset (Fin n)) (b : Bool) : Fin n :=
  if h : s.Nonempty then if b then s.max' h else s.min' h else d

private theorem select_pair (d : Fin n) (s : Finset (Fin n)) (hs : s.card = 2) :
    select d s false ≠ select d s true ∧ s = {select d s false, select d s true} := by
  have h : ∃ u v, u < v ∧ s = {u, v} := by
    obtain ⟨u, v, huv, he⟩ := card_eq_two.mp hs
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, he⟩
    · exact ⟨v, u, h, he.trans (pair_comm _ _)⟩
  obtain ⟨u, v, huv, rfl⟩ := h
  simp [select, min'_insert _ _ (singleton_nonempty _), max'_insert _ _ (singleton_nonempty _),
    min_eq_left huv.le, max_eq_right huv.le, huv.ne]

/-- A choice of one representative per matched copy. The default is used
only outside the family of matched copies. -/
def point (M : PairMatching F J) (d : Fin n) (a : Copy m) :=
  select d (M.pairs (ofLex a).1) (ofLex a).2

private theorem point_mem (M : PairMatching F J) (d : Fin n) {a : Copy m}
    (ha : a ∈ copies J) : M.point d a ∈ M.pairs (ofLex a).1 := by
  have hp := (select_pair d _ (M.size _ (mem_copies.mp ha))).2
  rw [hp]
  unfold point
  cases (ofLex a).2 <;> simp

private theorem point_valid (M : PairMatching F J) (d : Fin n) :
    Valid (neighbors F) (copies J) (M.point d) := by
  refine ⟨?_, fun a ha ↦ M.within _ (mem_copies.mp ha) (M.point_mem d ha)⟩
  intro a ha b hb he
  have h := M.unique _ (mem_copies.mp ha) _ (mem_copies.mp hb) _
    (M.point_mem d ha) (he.symm ▸ M.point_mem d hb)
  have hd := (select_pair d _ (M.size _ (mem_copies.mp hb))).1
  apply ofLex.injective
  refine Prod.ext h ?_
  unfold point at he
  rw [h] at he
  cases h₁ : (ofLex a).2 <;> cases h₂ : (ofLex b).2 <;>
    simp only [h₁, h₂] at he <;> first | rfl | exact (hd he).elim | exact (hd he.symm).elim

theorem image_point (M : PairMatching F J) (d : Fin n) :
    (copies J).image (M.point d) = M.variables := by
  ext v
  rw [mem_image, PairMatching.variables, mem_biUnion]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, mem_copies.mp ha, M.point_mem d ha⟩
  · rintro ⟨j, hj, hv⟩
    rw [(select_pair d _ (M.size j hj)).2, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨toLex (j, false), mem_copies.mpr hj, rfl⟩
    · exact ⟨toLex (j, true), mem_copies.mpr hj, rfl⟩

private def fromPoint (g : Copy m → Fin n) (hg : Valid (neighbors F) (copies J) g) :
    PairMatching F J where
  pairs j := univ.image fun b ↦ g (toLex (j, b))
  within := by
    intro j hj v hv
    obtain ⟨b, _, rfl⟩ := mem_image.mp hv
    exact hg.2 _ (mem_copies.mpr hj)
  size := by
    intro j hj
    rw [card_image_of_injective]
    · simp
    · intro a b he
      have h := hg.1 (x₁ := toLex (j, a)) (x₂ := toLex (j, b))
        (mem_copies.mpr hj) (mem_copies.mpr hj) he
      exact congrArg Prod.snd (toLex.injective h)
  unique := by
    intro i hi j hj v hvi hvj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hvi
    obtain ⟨b, _, he⟩ := mem_image.mp hvj
    have h := hg.1 (x₁ := toLex (i, a)) (x₂ := toLex (j, b))
      (mem_copies.mpr hi) (mem_copies.mpr hj) he.symm
    exact congrArg Prod.fst (toLex.injective h)

private theorem fromPoint_vars (g : Copy m → Fin n) (hg : Valid (neighbors F) (copies J) g) :
    (fromPoint g hg).variables = (copies J).image g := by
  ext v
  rw [PairMatching.variables, mem_biUnion, mem_image]
  constructor
  · rintro ⟨j, hj, hv⟩
    obtain ⟨b, _, rfl⟩ := mem_image.mp hv
    exact ⟨toLex (j, b), mem_copies.mpr hj, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, mem_copies.mp ha, mem_image.mpr ⟨(ofLex a).2, mem_univ _, rfl⟩⟩

private theorem copies_hall (M : PairMatching F J) (d : Fin n) :
    ∀ R ⊆ copies J, R.card ≤ (R.biUnion (neighbors F)).card := by
  intro R hr
  have h := M.point_valid d
  exact card_le_card_of_injOn (M.point d)
    (fun a ha ↦ mem_biUnion.mpr ⟨a, ha, h.2 a (hr ha)⟩) (h.1.mono hr)

private theorem augmented {I : Finset (Copy m)} {f g : Copy m → Fin n}
    {x : Copy m} (hx : x ∉ I) (hf : Valid (neighbors F) I f)
    (he : RepairAugment.augment (neighbors F) I f x = some g) :
    Valid (neighbors F) (insert x I) g ∧ I.image f ⊆ (insert x I).image g := by
  unfold RepairAugment.augment at he
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hg, v, _, hd⟩ := (firstPath_spec hp).1.exchange_valid hx hf
  exact ⟨hg, by rw [hd]; exact subset_insert _ _⟩

private def twice (M : PairMatching F J) (j : Fin m) :
    Option (Copy m → Fin n) := do
  if h : 0 < n then
    let g ← RepairAugment.augment (neighbors F) (copies J) (M.point ⟨0, h⟩) (toLex (j, false))
    RepairAugment.augment (neighbors F) (insert (toLex (j, false)) (copies J)) g (toLex (j, true))
  else none

private theorem twice_valid (M : PairMatching F J) (j : Fin m) (hj : j ∉ J)
    {g : Copy m → Fin n} (he : M.twice j = some g) :
    Valid (neighbors F) (copies (insert j J)) g ∧
      M.variables ⊆ (copies (insert j J)).image g := by
  unfold twice at he
  split at he
  next hn =>
    obtain ⟨h, ha, hb⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, hs⟩ := augmented (by simp [hj]) (M.point_valid _) ha
    obtain ⟨hv', hs'⟩ := augmented (by simp [hj]) hv hb
    rw [copies_insert]
    rw [image_point] at hs
    exact ⟨hv', hs.trans hs'⟩
  next => contradiction

private theorem twice_success (M : PairMatching F J) (j : Fin m) (hj : j ∉ J)
    (he : Nonempty (PairMatching F (insert j J))) : ∃ g, M.twice j = some g := by
  obtain ⟨N⟩ := he
  have hn : 0 < n := by
    obtain ⟨v, _⟩ := card_pos.mp (show 0 < (N.pairs j).card by
      rw [N.size _ (mem_insert_self _ _)]; decide)
    exact Nat.zero_lt_of_lt v.isLt
  have hh := N.copies_hall ⟨0, hn⟩
  rw [copies_insert] at hh
  obtain ⟨f, hf, hv, _⟩ := augment_success (x := toLex (j, false)) (by simp [hj])
    (M.point_valid ⟨0, hn⟩) (fun R hr ↦ hh R (hr.trans (subset_insert _ _)))
  obtain ⟨g, hg, _⟩ := augment_success (by simp [hj]) hv hh
  refine ⟨g, ?_⟩
  rw [twice, dite_eq_left hn, hf]
  exact hg

private def lookupRow (rows : List (Finset (Fin n))) (h : rows.length = m)
    (i : Fin m) : Finset (Fin n) :=
  rows.get (i.cast h.symm)

private theorem lookupRow_eq (f : Fin m → Finset (Fin n)) :
    lookupRow (List.ofFn f) (List.length_ofFn) = f := by
  funext i
  simp [lookupRow]

/-- Store all rows once before using this matching in a later augmentation.
This avoids unfolding a chain of earlier exchanges during every lookup. -/
@[noinline] def snapshot (M : PairMatching F J) : PairMatching F J :=
  let rows := List.ofFn M.pairs
  { pairs := lookupRow rows List.length_ofFn
    within := by rw [lookupRow_eq]; exact M.within
    size := by rw [lookupRow_eq]; exact M.size
    unique := by rw [lookupRow_eq]; exact M.unique }

theorem snapshot_eq (M : PairMatching F J) : M.snapshot = M := by
  unfold snapshot
  dsimp only
  congr 1
  exact lookupRow_eq _

/-- Algorithm 3's pair augmentation. On an unassigned clause it runs the
two alternating path searches, returning failure if either has no path. -/
def augment (M : PairMatching F J) (j : Fin m) : Option (PairMatching F (insert j J)) :=
  if hj : j ∉ J then
    match he : M.twice j with
    | none => none
    | some g => some (fromPoint g (M.twice_valid j hj he).1).snapshot
  else none

/-- Every previously matched variable stays matched. -/
theorem augment_subset (M : PairMatching F J) (j : Fin m)
    {N : PairMatching F (insert j J)} (h : M.augment j = some N) :
    M.variables ⊆ N.variables := by
  unfold augment at h
  split at h
  next hj =>
    split at h
    · contradiction
    next g he =>
      obtain rfl := Option.some.inj h
      rw [snapshot_eq, fromPoint_vars]
      exact (M.twice_valid j hj he).2
  next => contradiction

/-- If the enlarged family has a pair matching, both shortest-path searches
succeed, independently of the initial pair matching. -/
theorem augment_success (M : PairMatching F J) (j : Fin m) (hj : j ∉ J)
    (he : Nonempty (PairMatching F (insert j J))) :
    ∃ N, M.augment j = some N := by
  obtain ⟨g, hg⟩ := M.twice_success j hj he
  rw [augment, dite_eq_left hj]
  split
  · simp_all
  · exact ⟨_, rfl⟩

/-- A matching extension preserving all occupied variables is always possible
when Hall's condition gives existence for the enlarged family. -/
theorem extend (M : PairMatching F J) (j : Fin m) (hj : j ∉ J)
    (he : Nonempty (PairMatching F (insert j J))) :
    ∃ N : PairMatching F (insert j J), M.variables ⊆ N.variables := by
  obtain ⟨N, hN⟩ := M.augment_success j hj he
  exact ⟨N, M.augment_subset j hN⟩

/-- Data read by a single matched-copy query. -/
theorem point_eq (M : PairMatching F J) (d : Fin n) (a : Copy m) :
    M.point d a =
      let s := M.pairs (ofLex a).1
      if h : s.Nonempty then if (ofLex a).2 then s.max' h else s.min' h else d := by
  unfold point select
  rfl

/-- After erasing the proofs in the matching, the output table is obtained by
two successive path searches followed by one scan over the copy bits. -/
theorem augment_pairs (M : PairMatching F J) (j : Fin m) :
    (M.augment j).map PairMatching.pairs =
      if j ∉ J then
        (if h : 0 < n then
            (RepairAugment.augment (neighbors F) (copies J) (M.point ⟨0, h⟩)
              (toLex (j, false))).bind fun g ↦
              RepairAugment.augment (neighbors F) (insert (toLex (j, false)) (copies J)) g
                (toLex (j, true))
          else none).map fun g i ↦ univ.image fun b ↦ g (toLex (i, b))
      else none := by
  change (M.augment j).map PairMatching.pairs =
    if j ∉ J then (M.twice j).map (fun g i ↦ univ.image fun b ↦ g (toLex (i, b))) else none
  unfold augment
  split
  · split
    · next he => rw [he]; rfl
    · next g he =>
      rw [snapshot_eq]
      conv_rhs => rw [he]
      rfl
  · rfl

end

end Papers.arxiv_2611_05981.PairMatching
