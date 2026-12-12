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

public import Papers.arxiv_2611_05981.Repair
public import Mathlib.Data.Finset.Option
import Mathlib.Data.List.Lex

/-!
# Single-copy augmenting paths for Algorithm 3

A path records the pairs (variable, clause copy) used after alternating the
edges. The specification erases each matched copy when visited. The executable
search stores one shortest suffix per copy per depth, discarding the old
table after the update. A shortest suffix cannot revisit its starting copy.
-/

namespace Papers.arxiv_2611_05981.RepairAugment

public section

open Finset

variable {A B : Type*} [LinearOrder A] [LinearOrder B]

/-- An alternating path from a hole in a matching to a free variable.
The path lists the new edges in order, with the right endpoint first. -/
inductive Path (E : A → Finset B) (f : A → B) (U : Finset B) :
    Finset A → A → List (B ×ₗ A) → Prop
  | last {I : Finset A} {x : A} {v : B} (he : v ∈ E x) (hv : v ∉ U) :
      Path E f U I x [toLex (v, x)]
  | step {I : Finset A} {x a : A} {p : List (B ×ₗ A)}
      (ha : a ∈ I) (he : f a ∈ E x) (hp : Path E f U (I.erase a) a p) :
      Path E f U I x (toLex (f a, x) :: p)

/-- Exchange the matched and unmatched edges along a path. -/
@[expose] def exchange (f : A → B) : List (B ×ₗ A) → A → B
  | [] => f
  | e :: p => Function.update (exchange f p) (ofLex e).2 (ofLex e).1

/-- The assignment is an injection on the current set of copies and uses
only incident edges. -/
@[expose] def Valid (E : A → Finset B) (I : Finset A) (f : A → B) : Prop :=
  Set.InjOn f I ∧ ∀ x ∈ I, f x ∈ E x

variable {E : A → Finset B} {f : A → B} {U : Finset B}
  {I : Finset A} {x a : A} {p : List (B ×ₗ A)}

omit [LinearOrder B] in
private theorem Path.weaken {J : Finset A} (h : Path E f U I x p)
    (hij : I ⊆ J) : Path E f U J x p := by
  induction h generalizing J with
  | last he hv => exact .last he hv
  | step ha he _ ih => exact .step (hij ha) he (ih (erase_subset_erase _ hij))

omit [LinearOrder B] in
private theorem Path.erase (hp : Path E f U I x p) (b : A) :
    Path E f U (I.erase b) x p ∨
      ∃ q, Path E f U (I.erase b) b q ∧ q.length < p.length := by
  induction hp with
  | last he hv => exact .inl (.last he hv)
  | @step I x a p ha he hp ih =>
    by_cases hab : a = b
    · subst b
      exact .inr ⟨p, hp, by simp⟩
    rw [erase_right_comm] at ih
    rcases ih with hq | ⟨q, hq, hlt⟩
    · exact .inl (.step (mem_erase.mpr ⟨hab, ha⟩) he hq)
    · exact .inr ⟨_, hq.weaken (erase_subset _ _), hlt.trans (by simp)⟩

/-- Hall's condition on the augmented family guarantees an alternating path. -/
theorem path_exists (hx : x ∉ I)
    (hh : ∀ R ⊆ insert x I, R.card ≤ (R.biUnion E).card) (f : A → B) :
    ∃ p, Path E f (I.image f) I x p := by
  classical
  by_contra h
  let R := (insert x I).filter fun y ↦ ¬∃ p, Path E f (I.image f) I y p
  have hxr : x ∈ R := mem_filter.mpr ⟨mem_insert_self _ _, h⟩
  have hr : R.biUnion E ⊆ (R.erase x).image f := by
    intro v hv
    obtain ⟨y, hy, he⟩ := mem_biUnion.mp hv
    have hn := (mem_filter.mp hy).2
    by_cases hu : v ∈ I.image f
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
      refine mem_image.mpr ⟨a, mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hx,
        mem_filter.mpr ⟨mem_insert_of_mem ha, ?_⟩⟩, rfl⟩
      rintro ⟨p, hp⟩
      rcases hp.erase a with hq | ⟨q, hq, _⟩ <;> exact hn ⟨_, .step ha he hq⟩
    · exact (hn ⟨_, .last he hu⟩).elim
  exact (not_lt.mpr ((hh R (filter_subset _ _)).trans
    ((card_le_card hr).trans card_image_le))) (card_erase_lt_of_mem hxr)

private theorem exchange_insert {g : A → B} {v : B} (hx : x ∉ I)
    (he : v ∈ E x) (hg : ∀ a ∈ I, g a ∈ E a) :
    (∀ a ∈ insert x I, Function.update g x v a ∈ E a) ∧
      (insert x I).image (Function.update g x v) = insert v (I.image g) := by
  have h (a) (ha : a ∈ I) : Function.update g x v a = g a :=
    Function.update_of_ne (ne_of_mem_of_not_mem ha hx) _ _
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simpa using he
    · exact (h a ha).symm ▸ hg a ha
  · rw [image_insert, Function.update_self, image_congr (show Set.EqOn _ g I from
      fun a ha ↦ h a ha)]

private theorem Path.exchange_aux (hp : Path E f U I x p) (hx : x ∉ I)
    (hf : ∀ a ∈ I, f a ∈ E a) :
    (∀ a ∈ insert x I, exchange f p a ∈ E a) ∧
      ∃ v ∉ U, (insert x I).image (exchange f p) = insert v (I.image f) := by
  induction hp with
  | @last I x v he hv =>
    obtain ⟨ha, hi⟩ := exchange_insert hx he hf
    exact ⟨ha, v, hv, hi⟩
  | @step I x a p ha he _ ih =>
    obtain ⟨ha', v, hv, hv'⟩ := ih (notMem_erase a I) (fun b hb ↦ hf b (mem_of_mem_erase hb))
    rw [insert_erase ha] at ha' hv'
    obtain ⟨hc, hi⟩ := exchange_insert hx he ha'
    refine ⟨hc, v, hv, hi.trans ?_⟩
    rw [hv', insert_comm, ← image_insert, insert_erase ha]

/-- The exchange yields a matching of all previously matched copies and the new
copy. It keeps every previously occupied variable and adds exactly one. -/
theorem Path.exchange_valid (hp : Path E f (I.image f) I x p) (hx : x ∉ I) (hv : Valid E I f) :
    Valid E (insert x I) (exchange f p) ∧
      ∃ v ∉ I.image f, (insert x I).image (exchange f p) = insert v (I.image f) := by
  obtain ⟨ha, v, hnv, he⟩ := hp.exchange_aux hx hv.2
  refine ⟨⟨card_image_iff.mp ?_, ha⟩, v, hnv, he⟩
  rw [he, card_insert_of_notMem hnv, card_image_of_injOn hv.1, card_insert_of_notMem hx]

/-- Enumerate simple alternating paths with at most `r` new edges. This
reference implementation specifies the choices independently of a BFS. -/
@[expose] def paths (E : A → Finset B) (f : A → B) (U : Finset B) :
    ℕ → Finset A → A → Finset (List (B ×ₗ A))
  | 0, _, _ => ∅
  | r + 1, I, x =>
    ((E x \ U).image fun v ↦ [toLex (v, x)]) ∪
      (I.filter fun a ↦ f a ∈ E x).biUnion fun a ↦
        (paths E f U r (I.erase a) a).image fun q ↦ toLex (f a, x) :: q

theorem path_of_mem {r : ℕ} (h : p ∈ paths E f U r I x) : Path E f U I x p := by
  induction r generalizing I x p with
  | zero => simp [paths] at h
  | succ r ih =>
    rw [paths] at h
    rcases mem_union.mp h with h | h
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      exact .last (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
    · obtain ⟨a, ha, hm⟩ := mem_biUnion.mp h
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
      exact .step (mem_filter.mp ha).1 (mem_filter.mp ha).2 (ih hq)

theorem Path.mem_paths (hp : Path E f U I x p) {r : ℕ} (hr : I.card < r) :
    p ∈ paths E f U r I x := by
  induction hp generalizing r with
  | last he hv =>
    obtain _ | r := r
    · omega
    rw [paths]
    exact mem_union_left _ (mem_image.mpr ⟨_, mem_sdiff.mpr ⟨he, hv⟩, rfl⟩)
  | @step I x a p ha he _ ih =>
    obtain _ | r := r
    · omega
    rw [paths]
    exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, he⟩,
      mem_image.mpr ⟨p, ih ((card_erase_lt_of_mem ha).trans_le (by omega)), rfl⟩⟩)

/-- Length first, then the lexicographic order of the new edges. -/
@[expose] def pathKey (p : List (B ×ₗ A)) : ℕ ×ₗ List (B ×ₗ A) := toLex (p.length, p)

omit [LinearOrder B] in
theorem Path.length_le (hp : Path E f U I x p) : p.length ≤ I.card + 1 := by
  induction hp with
  | last => simp
  | step ha _ _ ih =>
    have := card_erase_lt_of_mem ha
    rw [List.length_cons]
    omega

private theorem pathKey_cons {q : List (B ×ₗ A)} (e : B ×ₗ A)
    (h : pathKey p ≤ pathKey q) : pathKey (e :: p) ≤ pathKey (e :: q) := by
  simp only [pathKey, Prod.Lex.toLex_le_toLex, List.length_cons, Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff] at *
  exact h.imp_right fun h ↦ ⟨h.1, List.cons_le_cons e h.2⟩

/-- Select the least key from a finite set of candidates. -/
@[expose] def selectPath (C : Finset (List (B ×ₗ A))) : Option (List (B ×ₗ A)) :=
  let S := C.image pathKey
  if h : S.Nonempty then some (ofLex (S.min' h)).2 else none

private theorem selectPath_spec {C : Finset (List (B ×ₗ A))} (h : selectPath C = some p) :
    p ∈ C ∧ ∀ q ∈ C, pathKey p ≤ pathKey q := by
  unfold selectPath at h
  dsimp only at h
  split at h
  next hs =>
    obtain ⟨q, hq, he⟩ := mem_image.mp (min'_mem _ hs)
    rw [← he] at h
    have hp : q = p := Option.some.inj h
    subst p
    refine ⟨hq, fun a ha ↦ ?_⟩
    rw [he]
    exact min'_le _ _ (mem_image.mpr ⟨_, ha, rfl⟩)
  next => contradiction

private theorem selectPath_exists {C : Finset (List (B ×ₗ A))} (h : p ∈ C) :
    ∃ q, selectPath C = some q := by
  unfold selectPath
  dsimp only
  rw [dite_eq_left ⟨_, mem_image.mpr ⟨_, h, rfl⟩⟩]
  exact ⟨_, rfl⟩

/-- A free neighbor gives a one-edge path. Every other candidate prepends
one edge to the stored suffix of the corresponding matched copy. -/
@[expose] def candidates (E : A → Finset B) (f : A → B) (U : Finset B)
    (T : Finset (A × List (B ×ₗ A))) (x : A) : Finset (List (B ×ₗ A)) :=
  ((E x \ U).image fun v ↦ [toLex (v, x)]) ∪
    (T.filter fun t ↦ f t.1 ∈ E x).image fun t ↦ toLex (f t.1, x) :: t.2

/-- Materialize one entry for each matched copy having a suffix of length at most
the new bound. The same previous table is used by all the new entries. -/
@[expose, noinline] def nextTable (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B)
    (T : Finset (A × List (B ×ₗ A))) : Finset (A × List (B ×ₗ A)) :=
  I.biUnion fun a ↦
    (selectPath (candidates E f U T a)).toFinset.image fun q ↦ (a, q)

/-- Dynamic programming by length. At depth zero no path is available. -/
@[expose] def suffixTable (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B) :
    ℕ → Finset (A × List (B ×ₗ A))
  | 0 => ∅
  | r + 1 => nextTable E I f U (suffixTable E I f U r)

variable {T : Finset (A × List (B ×ₗ A))} {r : ℕ}

theorem mem_nextTable : (a, p) ∈ nextTable E I f U T ↔
    a ∈ I ∧ selectPath (candidates E f U T a) = some p := by
  simp [nextTable, Option.mem_def]

theorem suffixTable_card_le : (suffixTable E I f U r).card ≤ I.card := by
  cases r with
  | zero => simp [suffixTable]
  | succ r =>
    rw [suffixTable]
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a, p⟩ hp
      exact (mem_nextTable.mp hp).1
    · rintro ⟨a, p⟩ hp ⟨b, q⟩ hq (hab : a = b)
      subst b
      rw [Option.some.inj ((mem_nextTable.mp hp).2.symm.trans (mem_nextTable.mp hq).2)]

theorem candidates_card_le :
    (candidates E f U (suffixTable E I f U r) x).card ≤ (E x).card + I.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (card_le_card sdiff_subset)
  · exact card_image_le.trans ((card_filter_le _ _).trans suffixTable_card_le)

/-- Each stored path is simple, avoids its starting copy, and has length at most
the depth. Every other path within this depth has a stored competitor. -/
private def Optimal (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B)
    (r : ℕ) (T : Finset (A × List (B ×ₗ A))) : Prop :=
  (∀ ⦃a p⦄, (a, p) ∈ T → a ∈ I ∧ Path E f U (I.erase a) a p ∧ p.length ≤ r) ∧
  ∀ ⦃a p⦄, a ∈ I → Path E f U I a p → p.length ≤ r →
    ∃ q, (a, q) ∈ T ∧ pathKey q ≤ pathKey p

private theorem Optimal.candidate (ht : Optimal E I f U r T)
    (hp : p ∈ candidates E f U T x) : Path E f U I x p ∧ p.length ≤ r + 1 := by
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact ⟨.last (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2, by simp⟩
  · obtain ⟨⟨a, q⟩, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨ha, hq', hl⟩ := ht.1 (mem_filter.mp hq).1
    exact ⟨.step ha (mem_filter.mp hq).2 hq', Nat.succ_le_succ hl⟩

private theorem Optimal.competitor (ht : Optimal E I f U r T)
    (hp : Path E f U I x p) (hl : p.length ≤ r + 1) :
    ∃ q ∈ candidates E f U T x, pathKey q ≤ pathKey p := by
  cases hp with
  | last he hv =>
    exact ⟨_, mem_union_left _ (mem_image.mpr ⟨_, mem_sdiff.mpr ⟨he, hv⟩, rfl⟩), le_rfl⟩
  | @step _ x a p ha he hp =>
    obtain ⟨q, hq, hle⟩ :=
      ht.2 ha (hp.weaken (erase_subset _ _)) (Nat.le_of_succ_le_succ hl)
    exact ⟨_, mem_union_right _ (mem_image.mpr ⟨(a, q), mem_filter.mpr ⟨hq, he⟩, rfl⟩),
      pathKey_cons _ hle⟩

private theorem Optimal.select (ht : Optimal E I f U r T)
    (h : selectPath (candidates E f U T x) = some p) :
    Path E f U I x p ∧ p.length ≤ r + 1 ∧
      ∀ q, Path E f U I x q → q.length ≤ r + 1 → pathKey p ≤ pathKey q := by
  obtain ⟨hp, hm⟩ := selectPath_spec h
  obtain ⟨hp', hl⟩ := ht.candidate hp
  refine ⟨hp', hl, fun q hq hlen ↦ ?_⟩
  obtain ⟨u, hu, hle⟩ := ht.competitor hq hlen
  exact (hm u hu).trans hle

private theorem suffixTable_optimal : Optimal E I f U r (suffixTable E I f U r) := by
  induction r with
  | zero =>
    constructor
    · intro a p hp
      simp [suffixTable] at hp
    · intro a p _ hp hl
      cases hp <;> simp at hl
  | succ r ih =>
    rw [suffixTable]
    constructor
    · intro a p hp
      obtain ⟨ha, hsel⟩ := mem_nextTable.mp hp
      obtain ⟨hpath, hlen, hbest⟩ := ih.select hsel
      refine ⟨ha, ?_, hlen⟩
      -- A return to the starting copy would give a strictly shorter path.
      rcases hpath.erase a with h | ⟨q, hq, hlt⟩
      · exact h
      · have hle := hbest q (hq.weaken (erase_subset _ _)) (hlt.le.trans hlen)
        exact (not_lt_of_ge hle (Prod.Lex.lt_iff.mpr (.inl hlt))).elim
    · intro a p ha hp hl
      obtain ⟨q, hq, hle⟩ := ih.competitor hp hl
      obtain ⟨u, hu⟩ := selectPath_exists hq
      exact ⟨u, mem_nextTable.mpr ⟨ha, hu⟩, ((selectPath_spec hu).2 q hq).trans hle⟩

/-- Each table entry has at most one new edge per completed round. -/
theorem suffixTable_length_le (hp : (a, p) ∈ suffixTable E I f U r) : p.length ≤ r :=
  (suffixTable_optimal.1 hp).2.2

/-- Bound the number of neighbor and previous-table entries scanned in all
candidate constructions. There are `I.card` rows in each of `I.card` rounds
and one final scan from the unmatched copy. -/
theorem scan_bound {d : ℕ} (hE : ∀ a, (E a).card ≤ d) :
    (∑ r ∈ range I.card, ∑ a ∈ I, ((E a).card + (suffixTable E I f U r).card)) +
      ((E x).card + (suffixTable E I f U I.card).card) ≤
        (I.card ^ 2 + 1) * (d + I.card) := by
  rw [add_mul, one_mul]
  refine Nat.add_le_add ?_ (Nat.add_le_add (hE x) suffixTable_card_le)
  calc
    _ ≤ ∑ _ ∈ range I.card, ∑ _ ∈ I, (d + I.card) :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun a _ ↦ Nat.add_le_add (hE a) suffixTable_card_le
    _ = _ := by simp [pow_two, mul_assoc]

/-- The lexicographically first shortest augmenting path, if one exists.
There are at most `I.card` intermediate matched copies. After that many
table updates the final choice starts at the new copy. -/
@[expose] def firstPath (E : A → Finset B) (I : Finset A) (f : A → B) (x : A) :
    Option (List (B ×ₗ A)) :=
  let U := I.image f
  selectPath (candidates E f U (suffixTable E I f U I.card) x)

theorem firstPath_spec (h : firstPath E I f x = some p) :
    Path E f (I.image f) I x p ∧
      ∀ q, Path E f (I.image f) I x q → pathKey p ≤ pathKey q := by
  obtain ⟨hp, _, hm⟩ := suffixTable_optimal.select h
  exact ⟨hp, fun q hq ↦ hm q hq hq.length_le⟩

theorem Path.firstPath_exists (hp : Path E f (I.image f) I x p) :
    ∃ q, firstPath E I f x = some q := by
  obtain ⟨_, hq, _⟩ := suffixTable_optimal.competitor hp hp.length_le
  exact selectPath_exists hq

theorem firstPath_exists (hx : x ∉ I)
    (hh : ∀ R ⊆ insert x I, R.card ≤ (R.biUnion E).card) (f : A → B) :
    ∃ p, firstPath E I f x = some p := by
  obtain ⟨p, hp⟩ := path_exists hx hh f
  exact hp.firstPath_exists

/-- The dynamic program agrees exactly with exhaustive simple-path enumeration,
including failure and all lexicographic ties. -/
theorem firstPath_eq_enumeration :
    firstPath E I f x = selectPath (paths E f (I.image f) (I.card + 1) I x) := by
  cases he : firstPath E I f x with
  | none =>
    symm
    cases hs : selectPath (paths E f (I.image f) (I.card + 1) I x) with
    | none => rfl
    | some p =>
      obtain ⟨q, hq⟩ := (path_of_mem (selectPath_spec hs).1).firstPath_exists
      rw [he] at hq
      contradiction
  | some p =>
    obtain ⟨hp, hm⟩ := firstPath_spec he
    have hmem := hp.mem_paths (Nat.lt_succ_self _)
    obtain ⟨q, hq⟩ := selectPath_exists hmem
    obtain ⟨hq', hm'⟩ := selectPath_spec hq
    have hk := le_antisymm (hm q (path_of_mem hq')) (hm' p hmem)
    have hpq : p = q := congrArg (fun k ↦ (ofLex k).2) hk
    rw [hq, hpq]

/-- Insert one unmatched copy by switching along the selected path. -/
@[expose] def augment (E : A → Finset B) (I : Finset A) (f : A → B) (x : A) :
    Option (A → B) :=
  (firstPath E I f x).map (exchange f)

theorem augment_success (hx : x ∉ I) (hv : Valid E I f)
    (hh : ∀ R ⊆ insert x I, R.card ≤ (R.biUnion E).card) :
    ∃ g, augment E I f x = some g ∧ Valid E (insert x I) g ∧ I.image f ⊆ (insert x I).image g := by
  obtain ⟨p, hp⟩ := firstPath_exists hx hh f
  obtain ⟨hg, v, _, he⟩ := (firstPath_spec hp).1.exchange_valid hx hv
  exact ⟨_, by rw [augment, hp]; rfl, hg, by rw [he]; exact subset_insert _ _⟩

end

end Papers.arxiv_2611_05981.RepairAugment
