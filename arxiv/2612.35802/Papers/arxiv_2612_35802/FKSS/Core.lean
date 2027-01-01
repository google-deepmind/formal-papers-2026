/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Lean adaptation of the author's companion formalization for the Formal Papers module system.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Papers.arxiv_2612_35802.Lower

@[expose] public section

/-! Oriented matching edges and augmentations for FKSS, Theorem 1.1. -/

namespace Papers.arxiv_2612_35802.FKSS
open Classical
noncomputable section
variable {n : Nat}

/-- An ordered pair of host vertices used to orient a matching edge. -/
abbrev Pair (n : Nat) := Fin n × Fin n
/-- A binary relation on the host vertices. -/
abbrev Rel (n : Nat) := Fin n → Fin n → Prop

/-- Select one endpoint of an oriented pair by a Boolean flag. -/
def tip (i : Pair n) (b : Bool) := if b then i.1 else i.2
/-- List the two endpoints in order. -/
def ends (i : Pair n) := [i.1, i.2]
/-- Concatenate the endpoint lists of all pairs, retaining repetitions. -/
def supp (M : List (Pair n)) := M.flatMap ends
/-- The vertex occurs in none of the pairs. -/
def free (M : List (Pair n)) (u : Fin n) := u ∉ supp M
/-- Color of the unordered host edge corresponding to a pair, extended by zero on loops. -/
def shade (c : Coloring n) (i : Pair n) :=
  ((edgeBetween i.1 i.2).map c).headD 0
/-- Pairwise distinct endpoints and pairwise distinct edge colors. -/
def proper (c : Coloring n) (M : List (Pair n)) :=
  (supp M).Nodup ∧ (M.map (shade c)).Nodup

variable {M S T : List (Pair n)} {i j : Pair n} {x y : Fin n} {c : Coloring n}

@[scoped simp] theorem memSupp : x ∈ supp M ↔ ∃ i ∈ M, ∃ b, x = tip i b := by
  simp [supp, ends, tip, or_comm]

theorem flatLength (M : List (Pair n)) : (supp M).length = 2*M.length := by
  induction M with
  | nil => rfl
  | cons i M ih => simp [supp, ends] at ih ⊢; omega

theorem atTip (hi : i ∈ M) (b : Bool) : tip i b ∈ supp M :=
  memSupp.mpr ⟨i, hi, b, rfl⟩

theorem uniqueTip (hd : (supp M).Nodup) (hi : i ∈ M) (hj : j ∈ M)
    {a b : Bool} (he : tip i a = tip j b) : i = j ∧ a = b := by
  induction M with
  | nil => simp at hi
  | cons e M ih =>
    have h : (ends e ++ supp M).Nodup := hd
    obtain ⟨hne, hn, hsep⟩ := List.nodup_append.mp h
    have ht (a : Bool) : tip e a ∈ ends e := by cases a <;> simp [tip, ends]
    rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hj with rfl | hj'
    · cases a <;> cases b <;> simp [tip, ends] at he hne ⊢ <;> grind
    · exact False.elim (hsep _ (ht a) _ (atTip hj' b) he)
    · exact False.elim (hsep _ (ht b) _ (atTip hi' a) he.symm)
    · exact ih hn hi' hj'

theorem uniquePairs (hd : (supp M).Nodup) : M.Nodup := by
  induction M with
  | nil => simp
  | cons i M ih =>
    obtain ⟨_, hn, hs⟩ := List.nodup_append.mp (show (ends i ++ supp M).Nodup from hd)
    exact List.nodup_cons.mpr ⟨fun h => hs _ (by simp [ends, tip]) _ (atTip h true) rfl, ih hn⟩

theorem colorOf {e : Edge n} (he : e ∈ edgeBetween x y) : shade c (x,y) = c e := by
  unfold shade
  simp only
  unfold edgeBetween at *
  split at he
  · rename_i h
    simp [h] at he ⊢
    rw [← he]
  split at he
  · rename_i h h'
    simp [h, h'] at he ⊢
    rw [← he]
  simp at he

theorem flipColor (c : Coloring n) (x y : Fin n) : shade c (x,y) = shade c (y,x) := by
  unfold shade edgeBetween
  simp only
  repeat' split
  all_goals first | rfl | omega

theorem copyEquiv {k : Nat} : HasRainbowCopy c (matching k) ↔
    ∃ M, M.length = k ∧ proper c M := by
  have aux (L : List (Pair n)) (hL : (supp L).Nodup) :
      ((L.map ends).flatMap pathEdges).map c = L.map (shade c) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have h := List.nodup_append.mp (show (ends a ++ supp L).Nodup from hL)
      have hne : a.1 ≠ a.2 := by simpa [ends] using h.1
      obtain ⟨e, he⟩ := pairExists hne
      simp [ends, pathEdges, he, shade] at *
      exact ih h.2.1
  have flat (L : List (Pair n)) : (L.map ends).flatten = supp L := by
    simp [supp, List.flatMap_def]
  constructor
  · rintro ⟨ps, ⟨hs, hv⟩, hc⟩
    have decomp : ∃ L : List (Pair n), L.map ends = ps := by
      clear hv hc
      induction k generalizing ps with
      | zero =>
        simp [matching] at hs
        exact ⟨[], by simp [hs]⟩
      | succ k ih =>
        rw [matching, List.replicate_succ] at hs
        obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_cons_iff.mp hs
        obtain ⟨L, rfl⟩ := ih q hq
        exact ⟨(p[0]'(by omega),p[1]'(by omega)) :: L, by
          rw [List.map_cons]; exact congrArg (· :: _) (List.eq_getElem_of_length_eq_two p hp).symm⟩
    obtain ⟨L, rfl⟩ := decomp
    rw [flat] at hv
    rw [aux _ hv] at hc
    exact ⟨L, by simpa [matching] using congrArg List.length hs, hv, hc⟩
  · rintro ⟨L, rfl, hv, hc⟩
    refine ⟨L.map ends, ⟨?_, (flat L).symm ▸ hv⟩, by rwa [aux _ hv]⟩
    simp [List.map_map, Function.comp_def, ends, matching, List.map_const']

theorem subSupp (h : S.Sublist M) : (supp S).Sublist (supp M) := by
  induction h with
  | slnil => exact .refl _
  | cons e _ ih => exact List.sublist_append_of_sublist_right ih
  | cons_cons e _ ih => exact ih.append_left (ends e)

-- Delete the old edges named in S, then insert one more edge than was deleted.
theorem noAugment (hm : proper c M) (ha : avoids c (matching (M.length+1)))
    (S T : List (Pair n)) (hS : S ⊆ M) (hl : T.length = S.length + 1)
    (ht : proper c T)
    (hv : ∀ x ∈ supp T, free M x ∨ x ∈ supp S)
    (hc : ∀ e ∈ T, shade c e ∉ M.map (shade c) ∨ shade c e ∈ S.map (shade c)) : False := by
  let A := M.filter fun e => decide (e ∉ S)
  have hs : ∀ e ∈ A, e ∈ M ∧ e ∉ S := by simp [A]
  have hsub : A.Sublist M := List.filter_sublist
  have ht' : proper c (T ++ A) := by
    unfold proper supp
    rw [List.flatMap_append, List.map_append]
    constructor
    · refine List.nodup_append.mpr ⟨ht.1, hm.1.sublist (subSupp hsub), ?_⟩
      rintro x hx _ hy rfl
      obtain ⟨e, he, b, rfl⟩ := memSupp.mp hy
      rcases hv _ hx with h | h
      · exact h (atTip (hs _ he).1 b)
      obtain ⟨f, hf, a, heq⟩ := memSupp.mp h
      exact (hs e he).2 ((uniqueTip hm.1 (hs _ he).1 (hS hf) heq).1.symm ▸ hf)
    · refine List.nodup_append.mpr ⟨ht.2, hm.2.sublist (hsub.map _), ?_⟩
      rintro _ hx _ hy rfl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨f, hf, heq⟩ := List.mem_map.mp hy
      rcases hc e he with h | h
      · exact h (List.mem_map.mpr ⟨_, (hs f hf).1, heq⟩)
      · obtain ⟨j, hj, he⟩ := List.mem_map.mp h
        exact (hs f hf).2 ((injectList hm.2 (hs _ hf).1 (hS hj) (heq.trans he.symm)).symm ▸ hj)
  have hlen : M.length + 1 ≤ (T ++ A).length := by
    have hh := lenSubset (uniquePairs hm.1) (r := S ++ A) (by
      intro e he
      by_cases h : e ∈ S <;> simp [A, he, h])
    rw [List.length_append] at hh ⊢
    omega
  let L := (T ++ A).take (M.length + 1)
  have h : L.Sublist (T ++ A) := List.take_sublist _ _
  apply ha
  exact copyEquiv.mpr ⟨L, by simp only [L, List.length_take, Nat.min_eq_left hlen],
    ht'.1.sublist (subSupp h), ht'.2.sublist (h.map _)⟩

/-- Remove x and y from U and make both endpoints of i available instead. -/
def shifted (U : VSet n) (i : Pair n) (x y z : Fin n) :=
  (U z ∧ z ≠ x ∧ z ≠ y) ∨ ∃ b, z = tip i b

/-- No collection S of matching edges can be replaced with one more disjoint
edge using only G on the vertices of S and the available vertices U. -/
structure NoAugment (M : List (Pair n)) (U : VSet n) (G : Rel n) : Prop where
  nd : (supp M).Nodup
  sep : ∀ i ∈ M, ∀ b, ¬ U (tip i b)
  stop : ∀ (S T : List (Pair n)), S ⊆ M → T.length = S.length+1 → (supp T).Nodup →
    (∀ z ∈ supp T, U z ∨ z ∈ supp S) → (∀ e ∈ T, G e.1 e.2) → False

/-- An edge inside U repeats the color of a pair i of M. Replacing i by this
edge makes both ends of i available. The same obstruction holds after this move. -/
structure MatchingData (M : List (Pair n)) (U : VSet n) (G : Rel n) (c : Coloring n) : Prop where
  lock : NoAugment M U G
  sym : ∀ x y, G x y → G y x
  owner : ∀ x y, U x → U y → x ≠ y → ∃ i ∈ M, shade c i = shade c (x,y)
  move : ∀ i ∈ M, ∀ x y, U x → U y → x ≠ y → shade c i = shade c (x,y) →
    NoAugment (M.erase i) (shifted U i x y) G

/-- Keep one representative of each color outside M. -/
def extra (R : Graph n) (c : Coloring n) (M : List (Pair n)) : Rel n :=
  fun x y => adj R x y ∧ shade c (x,y) ∉ M.map (shade c)

theorem matchingData {R : Graph n} (hr : rainbow c R) (hm : proper c M)
    (ha : avoids c (matching (M.length+1))) : MatchingData M (free M) (extra R c M) c := by
  let G := extra R c M
  have fresh (e : Pair n) (he : G e.1 e.2) : shade c e ∉ M.map (shade c) := he.2
  have clean (T : List (Pair n)) (ht : (supp T).Nodup) (hg : ∀ e ∈ T, G e.1 e.2) :
      (T.map (shade c)).Nodup := by
    apply mappedDistinct (uniquePairs ht)
    intro i hi j hj hij
    obtain ⟨e, he, hre⟩ := (hg _ hi).1
    obtain ⟨f, hf, hrf⟩ := (hg _ hj).1
    have hef := repInject hr hre hrf ((colorOf he).symm.trans (hij.trans (colorOf hf)))
    have htip : tip i true = tip j true ∨ tip i true = tip j false := by
      have := (pairEnds hf).2.2 i.1 (hef ▸ (pairEnds he).1)
      simpa [tip] using this
    rcases htip with h | h <;> exact (uniqueTip ht hi hj h).1
  have sep (i) (hi : i ∈ M) (a) : ¬ free M (tip i a) := fun h => h (atTip hi a)
  constructor
  · refine ⟨hm.1, sep, ?_⟩
    intro S T hs hl ht hv hg
    exact noAugment hm ha S T hs hl ⟨ht, clean T ht hg⟩ hv (fun e he => .inl (fresh e (hg e he)))
  · intro x y h
    obtain ⟨e, he, hR⟩ := h.1
    have hh : edgeBetween x y = edgeBetween y x := by
      unfold edgeBetween
      repeat' split
      all_goals first | rfl | omega
    exact ⟨⟨e, hh ▸ he, hR⟩, by rw [flipColor]; exact h.2⟩
  · intro x y hx hy hxy
    apply List.mem_map.mp
    apply Classical.byContradiction
    intro h
    exact ha (copyEquiv.mpr ⟨(x,y) :: M, rfl, by
      change ([x,y] ++ supp M).Nodup
      simp [hxy, show x ∉ supp M from hx, show y ∉ supp M from hy, hm.1],
      List.nodup_cons.mpr ⟨h, hm.2⟩⟩)
  · intro i hi x y hx hy hxy he
    have sub : M.erase i ⊆ M := List.erase_subset
    have ne : i ∉ M.erase i := (uniquePairs hm.1).not_mem_erase
    have dis (w) (hw : w ∈ supp (M.erase i)) : w ≠ x ∧ w ≠ y := by
      have hw' := (subSupp (List.erase_sublist (a := i) (l := M))).subset hw
      exact ⟨fun h => hx (h ▸ hw'), fun h => hy (h ▸ hw')⟩
    refine ⟨hm.1.sublist (subSupp List.erase_sublist), ?_, ?_⟩
    · rintro j hj b (h|⟨a, h⟩)
      · exact sep _ (sub hj) b h.1
      · exact ne ((uniqueTip hm.1 (sub hj) hi h).1 ▸ hj)
    intro S T hs hl ht hv hg
    refine noAugment hm ha (i :: S) ((x,y) :: T) (by simp [List.cons_subset, hi, hs.trans sub])
      (by simp [hl]) ⟨?_, ?_⟩ ?_ ?_
    · have hn (w) (hw : w ∈ supp T) : w ≠ x ∧ w ≠ y := by
        rcases hv w hw with (h | ⟨b,rfl⟩) | h
        · exact h.2
        · exact ⟨fun h => hx (h ▸ atTip hi b), fun h => hy (h ▸ atTip hi b)⟩
        · obtain ⟨j, hj, b, rfl⟩ := memSupp.mp h
          exact dis _ (atTip (hs hj) b)
      change ([x,y] ++ supp T).Nodup
      simp [ht, hxy, show x ∉ supp T from fun h => (hn _ h).1 rfl,
        show y ∉ supp T from fun h => (hn _ h).2 rfl]
    · refine List.nodup_cons.mpr ⟨?_, clean T ht hg⟩
      intro h
      obtain ⟨e, hh, he'⟩ := List.mem_map.mp h
      exact fresh e (hg e hh) (List.mem_map.mpr ⟨i, hi, he.trans he'.symm⟩)
    · intro w hw
      change w ∈ x :: y :: supp T at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl hx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl hy
      rcases hv w hw with (h | ⟨b,rfl⟩) | h
      · exact .inl h.1
      · exact .inr (atTip (by simp) b)
      · exact .inr (List.mem_append_right (ends i) h)
    · intro e hh
      rcases List.mem_cons.mp hh with rfl|he'
      · exact .inr (List.mem_map.mpr ⟨i, by simp, he⟩)
      exact .inl (fresh e (hg e he'))

end
end Papers.arxiv_2612_35802.FKSS
