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

public import Papers.arxiv_2612_35802.Graph

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

/- Cardinality comparisons using lists. -/
theorem distinctErase {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
    exact ⟨by simp, distinctErase _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem lenSubset {α : Type} [DecidableEq α] {l r : List α} (hd : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hd
    have h := hs a (by simp)
    have h' := ih (r := r.erase a) hl fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun he => ha (he ▸ hx))).mpr (hs x (by simp [hx]))
    have : 0 < r.length := List.length_pos_of_mem h
    rw [List.length_erase, ite_eq_left h] at h'
    simp only [List.length_cons]
    omega

theorem lenAgree {α : Type} [DecidableEq α] {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (he : ∀ x, x ∈ l ↔ x ∈ r) : l.length = r.length :=
  Nat.le_antisymm (lenSubset hl fun x => (he x).mp) (lenSubset hr fun x => (he x).mpr)

theorem injectList {α β : Type} {l : List α} {f : α → β} (hd : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (he : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hd.1 (List.mem_map.mpr ⟨_, hy', he.symm⟩))
    · exact False.elim (hd.1 (List.mem_map.mpr ⟨_, hx', he⟩))
    · exact ih hd.2 hx' hy'

theorem mappedDistinct {α β : Type} {l : List α} {f : α → β} (hd : l.Nodup)
    (hi : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun hx hy hxy he => hxy (hi _ hx _ hy he)) hd)

theorem imageLower {α : Type} {l : List α} {f : α → Nat} (hd : l.Nodup)
    (hi : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    {r : List Nat} (hs : ∀ x ∈ l, f x ∈ r) : l.length ≤ r.length := by
  have h := lenSubset (mappedDistinct hd hi) (r := r) fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hs x hx
  simpa using h

theorem allEdges (e : Edge n) : e ∈ completeEdges n := by
  rcases e with ⟨⟨x,y⟩,h⟩
  exact List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_filterMap.mpr
    ⟨y, List.mem_finRange _, by simp [show x.val < y.val from h]⟩⟩

theorem distinctEdges (n : Nat) : (completeEdges n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_filterMap.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange n)
    intro y z h e he f hf
    split at he <;> simp_all only [Option.some.injEq, reduceCtorEq]
    split at hf <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst e f
    exact fun h' => h (congrArg (fun e : Edge n => e.val.2) h')
  · apply List.Pairwise.imp _ (List.nodup_finRange n)
    intro x y h e he f hf
    obtain ⟨_,_,he⟩ := List.mem_filterMap.mp he
    obtain ⟨_,_,hf⟩ := List.mem_filterMap.mp hf
    split at he <;> simp_all only [Option.some.injEq, reduceCtorEq]
    split at hf <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst e f
    exact fun h' => h (congrArg (fun e : Edge n => e.val.1) h')

variable {F : List Nat} {c : Coloring n} {G : Graph n}

@[scoped simp] theorem memEdges (e : Edge n) : e ∈ edges G ↔ G e := by
  simp [edges,allEdges]

theorem edgeListNodup (G : Graph n) : (edges G).Nodup :=
  List.Nodup.sublist List.filter_sublist (distinctEdges _)

@[scoped simp] theorem memColors (i : Nat) : i ∈ colors c G ↔ ∃ e, G e ∧ c e = i := by
  simp [colors]

theorem repInject (hr : rainbow c G) {e f : Edge n} (he : G e) (hf : G f)
    (h : c e = c f) : e = f :=
  injectList hr ((memEdges _).mpr he) ((memEdges _).mpr hf) h

theorem rainbowOf (h : ∀ e f, G e → G f → c e = c f → e = f) : rainbow c G :=
  mappedDistinct (edgeListNodup _) fun e he f hf => h e f ((memEdges _).mp he) ((memEdges _).mp hf)

theorem paletteSize (c : Coloring n) : (colors c (complete n)).length = UsesColors c := by
  have h : edges (complete n) = completeEdges n := by
    apply List.filter_eq_self.mpr
    exact fun _ _ => decide_eq_true trivial
  unfold colors
  rw [h]
  rfl

theorem completeLength (n : Nat) : (completeEdges n).length ≤ n*n := by
  unfold completeEdges
  generalize h : List.finRange n = l
  have hlen : l.length = n := by rw [← h,List.length_finRange]
  have aux (r : List (Fin n)) :
      (r.flatMap fun u => l.filterMap fun v =>
        if h : u.val < v.val then some (⟨(u,v), h⟩ : Edge n) else none).length ≤ r.length*n := by
    induction r with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq hlen))
  exact Nat.le_trans (aux l) (by simp [hlen])

theorem colorCap (c : Coloring n) : UsesColors c ≤ n*n := by
  have h := lenSubset (distinctErase ((completeEdges n).map c))
    (r := (completeEdges n).map c) fun _ => List.mem_eraseDups.mp
  rw [List.length_map] at h
  exact Nat.le_trans h (completeLength _)

theorem scanBound (P : Nat → Prop) (l : List Nat) (a q : Nat) :
    (l.foldl (fun r j => if P j then max r j else r) a ≤ q) ↔
    a ≤ q ∧ ∀ j ∈ l, P j → j ≤ q := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hx : P x <;> simp [hx, Nat.max_le] <;> grind

theorem arBound {F : List Nat} {q : Nat} :
    antiRamsey n F ≤ q ↔ ∀ d : Coloring n, avoids d F → UsesColors d ≤ q := by
  unfold antiRamsey
  rw [scanBound]
  constructor
  · intro h d hd
    exact h.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le (colorCap d))) ⟨d,rfl,hd⟩
  · intro h
    exact ⟨Nat.zero_le _,fun _ _ ⟨d,he,hf⟩ => he ▸ h d hf⟩

theorem arWitness {F : List Nat} (hd : avoids c F) : UsesColors c ≤ antiRamsey n F :=
  arBound.mp (Nat.le_refl _) c hd

theorem avoidMap {F : List Nat} (hd : avoids c F) (f : Nat → Nat) :
    avoids (f ∘ c) F := by
  rintro ⟨ps,hp,hr⟩
  apply hd
  refine ⟨ps,hp,?_⟩
  rw [← List.map_map] at hr
  exact List.Pairwise.imp (fun h he => h (congrArg f he)) (List.pairwise_map.mp hr)

theorem mergeColors (hc : avoids c F) {q : Nat} (hq : 1 ≤ q)
    (hu : q ≤ UsesColors c) :
    ∃ f : Nat → Nat, UsesColors (f ∘ c) = q ∧ avoids (f ∘ c) F := by
  let l := colors c (complete n)
  let t := l.take q
  have tl : t.length = q := by simp [t,l,paletteSize,Nat.min_eq_left hu]
  have hn : t.Nodup := List.Nodup.sublist (List.take_sublist _ _) (distinctErase _)
  let a := t[0]'(by omega)
  have ha : a ∈ t := List.getElem_mem _
  let f := fun x => if x ∈ t then x else a
  refine ⟨f, ?_, avoidMap hc f⟩
  rw [← paletteSize]
  apply Eq.trans _ tl
  apply lenAgree (distinctErase _) hn
  intro i
  change i ∈ colors (f ∘ c) (complete n) ↔ i ∈ t
  rw [memColors]
  constructor
  · rintro ⟨e,_,rfl⟩
    change f (c e) ∈ t
    unfold f
    split <;> assumption
  · intro hi
    have hi' : i ∈ l := (List.take_sublist q l).subset hi
    obtain ⟨e,hg,he⟩ := (memColors i).mp hi'
    exact ⟨e,hg,by simp [f,he,hi]⟩

theorem threshold (F : List Nat) (n q : Nat) :
    antiRamsey n F ≤ q ↔ ∀ c : Coloring n, UsesColors c = q+1 → HasRainbowCopy c F := by
  rw [arBound]
  constructor
  · intro h d he
    exact Classical.byContradiction fun hf => (Nat.not_succ_le_self q) (by have := h d hf; omega)
  · intro h d hd
    apply Nat.le_of_not_gt
    intro hu
    obtain ⟨f,hf,ha⟩ := mergeColors hd (q := q+1) (by omega) hu
    exact ha (h _ hf)

theorem extendRainbow (hc : rainbow c G) : ∃ R, rep c R ∧ subgraph G R := by
  have aux (l : List (Edge n)) :
      ∃ R, rainbow c R ∧ subgraph G R ∧ ∀ e ∈ l, ∃ f, R f ∧ c f = c e := by
    induction l with
    | nil => exact ⟨G,hc,fun _ h => h,by simp⟩
    | cons e l ih =>
      obtain ⟨R,hr,hs,ha⟩ := ih
      by_cases hx : ∃ f, R f ∧ c f = c e
      · exact ⟨R,hr,hs,fun f hf => by
          rcases List.mem_cons.mp hf with rfl|hf'
          · exact hx
          · exact ha _ hf'⟩
      · refine ⟨fun f => f = e ∨ R f, rainbowOf ?_,fun x h => Or.inr (hs _ h),?_⟩
        · intro x y hx' hy he
          rcases hx' with rfl|hx' <;> rcases hy with rfl|hy
          · rfl
          · exact False.elim (hx ⟨_,hy,he.symm⟩)
          · exact False.elim (hx ⟨_,hx',he⟩)
          · exact repInject hr hx' hy he
        · intro x h
          rcases List.mem_cons.mp h with rfl|h'
          · exact ⟨_,Or.inl rfl,rfl⟩
          obtain ⟨f,hf,he⟩ := ha x h'
          exact ⟨f,Or.inr hf,he⟩
  obtain ⟨R,hr,hs,ha⟩ := aux (completeEdges n)
  exact ⟨R,⟨hr,fun e => ha e (allEdges _)⟩,hs⟩

theorem repSize (hr : rep c G) : size G = UsesColors c := by
  unfold size
  rw [← List.length_map (f := c),← paletteSize]
  apply lenAgree hr.1 (distinctErase _)
  intro i
  simp only [List.mem_map,memEdges,List.mem_eraseDups]
  exact ⟨fun ⟨e,_,he⟩ => ⟨e,trivial,he⟩,fun ⟨e,_,he⟩ => he ▸ hr.2 e⟩

theorem exchange (hr : rep c G) (e : Edge n) : rep c (swapIn c G e) := by
  constructor
  · apply rainbowOf
    intro x y hx hy he
    rcases hx with rfl|⟨hx,hn⟩ <;> rcases hy with rfl|⟨hy,hm⟩
    · rfl
    · exact False.elim (hm he.symm)
    · exact False.elim (hn he)
    · exact repInject hr.1 hx hy he
  · intro x
    obtain ⟨f,hf,he⟩ := hr.2 x
    by_cases h : c f = c e
    · exact ⟨e,Or.inl rfl,h.symm.trans he⟩
    exact ⟨f,Or.inr ⟨hf,h⟩,he⟩

end
end Papers.arxiv_2612_35802
