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

public import Papers.arxiv_2612_35802.CycleSplit

@[expose] public section

/-! Restoring the low-loss vertices. A path with new colors cannot bridge
two old components, since one can extend its ends along Hamilton cycles. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k l i : Nat} {G H R : Graph n} {S U B C D : VSet n} {c : Coloring n}
    {L P Q : WalkList n} {x y a b : Fin n}

/-- Extend G by the edges of H whose colors are absent from the host on U. -/
def restore (c : Coloring n) (U : VSet n) (G H : Graph n) : Graph n :=
  fun e => G e ∨ (H e ∧ fresh c (endsIn U) (c e))

theorem pathLift (hp : pathOn G B P) (hg : subgraph G H) (hi : inside B S) : pathOn H S P :=
  ⟨hp.1,hp.2.1,fun _ h => hi _ (hp.2.2.1 _ h),fun _ h => hg _ (hp.2.2.2 _ h)⟩

theorem glueLinks (hl : linked R (P++[x])) (hr : linked R (x::Q)) (hd : (x::Q).Nodup) :
    linked R (P++x::Q) := by
  cases Q with
  | nil => exact hl
  | cons v Q =>
    have ha := indexAdj (i := 0) (x := x) (y := v) hr hd rfl rfl
    have hh := linkJoin hl (linkSplit (P := [x]) hr).2 (by simp) rfl ha
    simpa using hh

theorem glue (hp : pathOn R S (P++[x])) (hq : pathOn R S (x::Q))
    (hd : apart (verts P) (verts (x::Q))) : pathOn R S (P++x::Q) :=
  ⟨by simp,List.nodup_append.mpr ⟨(List.nodup_append.mp hp.2.1).1,hq.2.1,
    by rintro i hi j hj rfl;exact hd _ hi hj⟩,fun _ h => (List.mem_append.mp h).elim
    (fun hh => hp.2.2.1 _ (List.mem_append_left _ hh)) (hq.2.2.1 _),
    glueLinks hp.2.2.2 hq.2.2.2 hq.2.1⟩

theorem endsLink (hL : pathOn R S (x::(L++[y]))) (hp : pathOn R S (x::P))
    (hq : pathOn R S (y::Q)) (h1 : apart (verts (x::P)) (verts (y::Q)))
    (h2 : apart (verts (x::P)) (verts L)) (h3 : apart (verts (y::Q)) (verts L)) :
    pathOn R S (P.reverse ++ x::(L ++ y::Q)) := by
  have ht : pathOn R S (x::(L++y::Q)) := by
    apply glue (P := x::L) hL hq
    intro z hz hz'
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h1 _ (List.mem_cons_self) hz'
    exact h3 _ hz' hz
  apply glue (by simpa only [List.reverse_cons] using pathReverse hp) ht
  intro z hz hz'
  have hmem := List.mem_reverse.mp hz
  have hmem' := List.mem_cons_of_mem x hmem
  rcases List.mem_cons.mp hz' with rfl|hz'
  · exact (List.nodup_cons.mp hp.2.1).1 hmem
  exact (List.mem_append.mp hz').elim (h2 _ hmem') (h1 _ hmem')

theorem noBridge (h : Selective c U G k) (hs : safe c S k) (hi : inside U S)
    (hg : subgraph G R) (hr : rainbow c R)
    (hf : ∀ {a b}, B a → C b → fresh c R (col c a b))
    (hb : component G U B) (hc : component G U C) (hd : apart B C)
    (hx : B x) (hy : C y) (hL : pathOn R S (x::(L++[y])))
    (hn : L.length + 2 ≤ k) (ho : ∀ z ∈ L, ¬ U z) : False := by
  obtain ⟨hB,_,hB'⟩ := h.hamilton hb
  obtain ⟨hC,_,hC'⟩ := h.hamilton hc
  let r := min (card B) (k-L.length-1)
  obtain ⟨P,hp,hh,hl⟩ := pathOrder (l := r) hB' hx (by unfold r;omega) (by unfold r;omega)
  obtain ⟨Q,hq,hh',hl'⟩ := pathOrder (l := k-L.length-r) hC' hy (by unfold r;omega)
    (by unfold r;omega)
  obtain ⟨P,rfl⟩ := List.head?_eq_some_iff.mp hh
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hh'
  have hpath := endsLink hL
    (pathLift hp hg (fun _ h' => hi _ (hb.1 _ h')))
    (pathLift hq hg (fun _ h' => hi _ (hc.1 _ h')))
    (fun _ h' h'' => hd _ (hp.2.2.1 _ h') (hq.2.2.1 _ h''))
    (fun _ h' h'' => ho _ h'' (hb.1 _ (hp.2.2.1 _ h')))
    (fun _ h' h'' => ho _ h'' (hc.1 _ (hq.2.2.1 _ h')))
  have ha := List.getLast?_eq_some_getLast hp.1
  have hb' := List.getLast?_eq_some_getLast hq.1
  have hH : (P.reverse ++ x::(L ++ y::Q)).head? = (x::P).getLast? := by
    rw [List.head?_append,List.head?_reverse,List.getLast?_cons]
    cases P.getLast? <;> rfl
  have hT : (P.reverse ++ x::(L ++ y::Q)).getLast? = (y::Q).getLast? := by
    rw [List.getLast?_append,List.getLast?_cons_of_ne_nil (by simp),List.getLast?_append,hb'];rfl
  obtain ⟨e,he,hcol⟩ := collide hs hr hpath (hH.trans ha) (hT.trans hb')
    (by simp at hl hl' ⊢;omega) (by have := h.hk;omega)
  exact hf (hp.2.2.1 _ (List.mem_of_getLast? ha)) (hq.2.2.1 _ (List.mem_of_getLast? hb'))
    _ (hpath.2.2.2 _ he) hcol

theorem restoreSeparated (h : Selective c U G k) (hf : external c U G)
    (hs : safe c S k) (hi : inside U S) (hn : card (diffV S U)+2 ≤ k)
    (hr : rainbow c (restore c U G H)) (hb : component G U B)
    (hd : component (restore c U G H) S D) (hx : B x) (hx' : D x) :
    inside B D ∧ ∀ y, U y → D y → B y := by
  let R := restore c U G H
  have hg : subgraph G R := fun _ h' => .inl h'
  have hB := contain hd (connectedEnlarge hb.2.1 (fun _ h' _ => hg _ h'))
    (fun _ h' => hi _ (hb.1 _ h')) hx hx'
  let T : VSet n := fun v => ∃ a L, B a ∧ pathOn R S (a::L) ∧ (a::L).getLast? = some v ∧
    inside (verts L) (diffV S U)
  have hstep (u v) (ht : T u) (_ : D u) (hv : D v) (had : adj R u v) : T v := by
    have hvs := hd.1 _ hv
    by_cases h' : B v
    · exact ⟨v,[],h',pathSingleton _ hvs,rfl,by simp [inside,verts]⟩
    by_cases htv : T v
    · exact htv
    obtain ⟨a,L,ha,hp,hl,ho⟩ := ht
    have hvo : v ∉ a::L := by
      intro hh
      rcases List.mem_cons.mp hh with rfl|hh
      · contradiction
      obtain ⟨M,N,he⟩ := List.mem_iff_append.mp hh
      have hM := vinePrefix (P := a::(M++[v])) (Q := N) (by simpa [he] using hp) (by simp)
      refine htv ⟨a,M++[v],ha,hM,?_,?_⟩
      · rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_append];rfl
      intro i hi'
      apply ho; simp [verts,he] at hi' ⊢;grind
    have hp' := pathSnoc hp hl had hvs hvo
    by_cases hu : U v
    · obtain ⟨C,hc,hv'⟩ := componentAt G hu
      have hbc := separate hb hc hv' h'
      have hf' {a b} (h1 : B a) (h2 : C b) : fresh c R (col c a b) := by
        rintro e (he|he) heq
        · exact hf hb hc hbc h1 h2 _ he heq
        obtain ⟨f,hf'⟩ := getEdge (x := a) (y := b) (fun he => hbc _ h1 (he.symm ▸ h2))
        exact he.2 _ (edgeEnds hf' (hb.1 _ h1) (hc.1 _ h2)) ((eqCol c hf').trans heq.symm)
      have hle := cardMono ho
      rw [cardList (List.nodup_cons.mp hp.2.1).2] at hle
      exact (noBridge h hs hi hg hr hf' hb hc hbc ha hv' hp' (by omega) (fun _ h' => (ho _ h').2)).elim
    refine ⟨a,L++[v],ha,hp',(by rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_append];rfl),?_⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (ho _) (fun h' => (List.mem_singleton.mp h').symm ▸
      (show diffV S U v from ⟨hvs,hu⟩))
  have ht : T x := ⟨x,[],hx,pathSingleton _ (hd.1 _ hx'),rfl,by simp [inside,verts]⟩
  refine ⟨hB,?_⟩
  intro y hy hy'
  obtain ⟨a,L,ha,hp,hl,ho⟩ := propagate hd.2.1 hx' ht hstep _ hy'
  exact ((List.mem_cons.mp (List.mem_of_getLast? hl)).resolve_right fun h' =>
    (ho _ h').2 hy).symm ▸ ha

/-- A color on S absent from each side after splitting S along D. -/
def lost (c : Coloring n) (S D : VSet n) (i : Nat) :=
  i ∈ colors c (endsIn S) ∧ fresh c (endsIn D) i ∧ fresh c (endsIn (diffV S D)) i

theorem combinePalette (h : ∀ i j, lost c S D i → lost c S D j → i = j) :
    palette c S ≤ palette c D + palette c (diffV S D) + 1 := by
  have hv : ∃ i, ∀ j, lost c S D j → j = i := by
    by_cases he : ∃ i, lost c S D i
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,fun j hj => h j i hj hi⟩
    exact ⟨0,fun j hj => (he ⟨j,hj⟩).elim⟩
  obtain ⟨i,hi⟩ := hv
  have he := lenSubset (distinctErase ((edges (endsIn S)).map c))
    (r := colors c (endsIn D) ++ colors c (endsIn (diffV S D)) ++ [i]) (by
      intro j hj
      apply List.mem_append.mpr
      apply Classical.byContradiction
      intro hn
      have h' : ¬(j ∈ colors c (endsIn D) ++ colors c (endsIn (diffV S D))) :=
        fun h' => hn (.inl h')
      exact hn (.inr (List.mem_singleton.mpr (hi j ⟨hj,
        fun _ he hcol => h' (List.mem_append_left _ ((memColors _).mpr ⟨_,he,hcol⟩)),
        fun _ he hcol => h' (List.mem_append_right _ ((memColors _).mpr ⟨_,he,hcol⟩))⟩))))
  rw [List.length_append,List.length_append] at he
  exact he

theorem crossWitness (hu : i ∈ colors c (endsIn U)) (h1 : fresh c (endsIn B) i)
    (h2 : fresh c (endsIn (diffV U B)) i) : ∃ a b, B a ∧ U b ∧ ¬B b ∧ col c a b = i := by
  obtain ⟨e,he,he'⟩ := (memColors _).mp hu
  have hcol : col c e.val.1 e.val.2 = i :=
    (eqCol c (show e ∈ edgeBetween e.val.1 e.val.2 by simp [edgeBetween,e.property])).symm.trans he'
  by_cases hh : B e.val.1
  · exact ⟨_,_,hh,he.2,fun hb => h1 _ ⟨hh,hb⟩ he',hcol⟩
  have hb : B e.val.2 := Classical.byContradiction (fun hn =>
    h2 _ ⟨⟨he.1,hh⟩,⟨he.2,hn⟩⟩ he')
  exact ⟨_,_,hb,he.1,hh,(colSym _ _ _).trans hcol⟩

theorem lostOld (hH : sample c S H) (hd : component (restore c U G H) S D)
    (hi : lost c S D i) : i ∈ colors c (endsIn U) := by
  obtain ⟨e,he,he'⟩ := (memColors _).mp hi.1
  obtain ⟨f,hf,hf'⟩ := hH.2.2 _ he
  have hc := hf'.trans he'
  apply Classical.byContradiction
  intro hn
  have hr : restore c U G H f :=
    .inr ⟨hf,fun _ h' h'' => hn ((memColors _).mpr ⟨_,h',h''.trans hc⟩)⟩
  have hs := hH.2.1 _ hf
  by_cases h' : D f.val.1
  · exact hi.2.1 f ⟨h',hd.2.2 _ _ h' hs.2 (edgeAdj hr)⟩ hc
  exact hi.2.2 f ⟨⟨hs.1,h'⟩,hs.2,fun h'' => h' (hd.2.2 _ _ h'' hs.1 (adjSym (edgeAdj hr)))⟩ hc

theorem splitHigh (hk : 4 ≤ k) (hs : safe c S k) (hi : inside U S)
    (hu : high c U (k/2)) (hn : card (diffV S U)+2 ≤ k) (hl : k ≤ card U) :
    ∃ D, inside D S ∧ 0 < card D ∧ card D < card S ∧
      palette c S ≤ palette c D + palette c (diffV S D) + 1 := by
  obtain ⟨F,hF⟩ := getSample c U
  let G := marked c U F
  have hs' := safeMono hs hi
  have h : Selective c U G k := selective hk hs' hu hF
  have hf : external c U G := fun hb hc ha _ _ hx hy => crossFresh hk hs' hu hF hb hc ha hx hy
  obtain ⟨H,hH,hg⟩ := extendSample h.hr
    (S := S) (fun _ he => ⟨hi _ (h.hi _ he).1,hi _ (h.hi _ he).2⟩)
  have hr : rainbow c (restore c U G H) := rainbowSub hH.1
    (fun _ he => he.elim (hg _) And.left)
  obtain ⟨x,hx⟩ := cardPos (S := U) (by omega)
  obtain ⟨B,hb,hxB⟩ := componentAt G hx
  obtain ⟨D,hd,hxD⟩ := componentAt (restore c U G H) (hi _ hx)
  obtain ⟨h1,h2⟩ := restoreSeparated h hf hs hi hn hr hb hd hxB hxD
  have hlt : card D < card S := by
    have hlt := (h.hamilton hb).2.1
    have hv : ∃ v, U v ∧ ¬B v := Classical.byContradiction fun hh => by
      have := cardMono (S := U) (T := B) (fun v hv =>
        Classical.byContradiction fun hh' => hh ⟨v,hv,hh'⟩)
      omega
    obtain ⟨v,hv,hn⟩ := hv
    exact cardStrict hd.1 (hi _ hv) (fun hd' => hn (h2 _ hv hd'))
  refine ⟨D,hd.1,by have := removeOneCard hxD;omega,hlt,combinePalette ?_⟩
  have hcut {i} (he : lost c S D i) : ∃ a b, B a ∧ U b ∧ ¬B b ∧ col c a b = i :=
    crossWitness (lostOld hH hd he) (fun _ h' => he.2.1 _ ⟨h1 _ h'.1,h1 _ h'.2⟩)
      (fun _ h' => he.2.2 _ ⟨⟨hi _ h'.1.1,fun hh => h'.1.2 (h2 _ h'.1.1 hh)⟩,
        hi _ h'.2.1,fun hh => h'.2.2 (h2 _ h'.2.1 hh)⟩)
  intro i j he he'
  obtain ⟨a,b,ha,hb',hbn,rfl⟩ := hcut he
  obtain ⟨u,v,hu',hv,hvn,rfl⟩ := hcut he'
  have him : inside (diffV U B) (diffV S D) := fun _ h' =>
    ⟨hi _ h'.1,fun hh => h'.2 (h2 _ h'.1 hh)⟩
  exact h.unique hf hb ha hu' hb' hv hbn hvn (fun _ h' => he.2.2 _ ⟨him _ h'.1,him _ h'.2⟩)
    (fun _ h' => he'.2.2 _ ⟨him _ h'.1,him _ h'.2⟩)

end
end Papers.arxiv_2612_35802.CycleBound
