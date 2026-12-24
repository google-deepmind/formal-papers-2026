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

public import Papers.arxiv_2612_35802.Equality
public import Papers.arxiv_2612_35802.Joining

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A. The path assembled here is a single P₂ₘ. -/
variable {c : Coloring n} {G : Graph n} {P Q : WalkList n} {B : VSet n}

theorem inductionConnected (ht : pathTrial c m) (hn : pathStart m < n)
    (hd : everyMin c (m-1)) (hg : largestRepComponent c G B) :
    connected G (allV n) ∧ hasPath G (allV n) (2*m-1) := by
  have _ := hn
  have hl := largeComponent ht.1 ht.2.1 hd hg
  have hp := longestInComponent ht.1 (hd _ hg.1) hg.2.1 hl
  have he : B = allV n := by
    apply funext
    intro y
    apply propext
    refine ⟨hg.2.1.1 _,fun _ => ?_⟩
    exact Classical.byContradiction fun hy => ht.2.2.2 (joinOutside ht.1 hg (hd _ hg.1) hp hy)
  exact he ▸ (show connected G B ∧ hasPath G B (2*m-1) from ⟨hg.2.1.2.1,hp⟩)

/-- A longest path among paths in B that start at x. -/
def longestFrom (G : Graph n) (B : VSet n) (x : Fin n) (Q : WalkList n) :=
  pathOn G B Q ∧ Q.head? = some x ∧
    ∀ R, pathOn G B R → R.head? = some x → R.length ≤ Q.length

/-- A long path and a longest path in an outside component starting at a neighbor of the first
path. -/
structure AttachedPath (G : Graph n) (m : Nat) (P Q : WalkList n) (B : VSet n) : Prop where
  order : 3 ≤ m
  host : 2*m < n
  conn : connected G (allV n)
  deg : m-1 ≤ minDeg G
  long : longIn G P m
  noPath : ¬ hasPath G (allV n) (2*m)
  comp : component G (outside (verts P)) B
  start : ∃ x, longestFrom G B x Q ∧ ∃ y ∈ P, adj G x y

theorem prescribedPositions (hp : AttachedPath G m P Q B) :
    Q.length ≤ m-1 ∧ ∀ x, Q.getLast? = some x →
      ∀ v ∈ P, adj G x v ↔ alternate P Q.length v := by
  obtain ⟨hm,_,_,hd,⟨hP,hl⟩,hno,hc,x,⟨hq,hh,hmax⟩,y,hy,ha⟩ := hp
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hy
  have hq' := pathWiden hq hc.1
  have hv := positionBounds hm hP hl hq' (Or.inl hh) hi ha hno
  have hr : Q.length ≤ m-1 := by omega
  refine ⟨hr,?_⟩
  intro z hz v h
  have hs : ∀ w, w ∉ P → adj G z w → w ∈ Q := by
    intro w hw ha'
    apply Classical.byContradiction
    intro hn
    have hb := hc.2.2 _ _ (hq.2.2.1 z (List.mem_of_getLast? hz)) hw ha'
    have := hmax _ (pathSnoc hq hz ha' hb hn) (by simp [List.head?_append,hh])
    simp at this;omega
  have he := (neighborShape hm hP hl hq' (Or.inr hz) hr hd hno hs).2
  change neighbors G z v ↔ _
  rw [he]
  exact ⟨fun h' => h'.resolve_left (fun hw => hq'.2.2.1 v hw.1 h),Or.inr⟩

theorem attachedOrder (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    Q.length = m-1 := by
  have hm := hp.order
  have hl := hp.long.2
  obtain ⟨x,⟨hq,hx,_⟩,y,hy,ha⟩ := hp.start
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hy
  have hq' := pathWiden hq hp.comp.1
  obtain ⟨h1,h2⟩ := positionBounds hm hp.long.1 hl hq' (Or.inl hx) hi ha hp.noPath
  obtain ⟨hr,hend⟩ := prescribedPositions hp
  apply Classical.byContradiction
  intro hne
  have hex : ∃ j, Q.length ≤ j ∧ j + Q.length < P.length ∧ (j-Q.length)%2 = 0 ∧
      ((i < j ∧ j ≤ i+2) ∨ (j < i ∧ i ≤ j+2)) := by
    by_cases h : (i-Q.length)%2 = 1
    · exact ⟨i-1,by omega⟩
    by_cases h' : i+2 + Q.length < P.length
    · exact ⟨i+2,by omega⟩
    exact ⟨i-2,by omega⟩
  obtain ⟨j,hj,hj',hpar,hord⟩ := hex
  have hle : j < P.length := by omega
  have hb := List.getElem?_eq_getElem hle
  have hv := List.getLast?_eq_some_getLast hq.1
  have hadj := (hend _ hv _ (List.getElem_mem hle)).mpr
    ⟨j+1,⟨by omega,hb⟩,by omega,by omega,by omega⟩
  apply hp.noPath
  rcases hord with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact insertAcross hp.long.1 hq' hi hb ht hx hv ha hadj (by omega) (by omega)
  exact insertAcross hp.long.1 (pathReverse hq') hb hi ht
    (by rw [List.head?_reverse,hv]) (by rw [List.getLast?_reverse,hx]) hadj ha (by omega)
    (by rw [List.length_reverse];omega)

theorem attachedTerminal {x z b : Fin n} (hm : 3 ≤ m) (hp : longIn G P m)
    (hd : m-1 ≤ minDeg G) (hn : ¬ hasPath G (allV n) (2*m)) (hz : atPos P m z)
    (hq : pathOn G (outside (verts P)) Q) (hl : Q.length = m-1)
    (hx : Q.head? = some x) (ha : adj G x z) (hb : Q.getLast? = some b) :
    adj G b z ∧ (∀ v ∈ Q, v ≠ b → adj G b v) ∧
      ∀ v, v ∉ P → adj G b v → v ∈ Q := by
  have hstop : ∀ v, v ∉ P → adj G b v → v ∈ Q := by
    intro v hv h
    apply Classical.byContradiction
    intro hne
    have ht := pathSnoc hq hb h hv hne
    have he : (Q ++ [v]).head? = some x := by simp [List.head?_append,hx]
    have hh := (positionBounds hm hp.1 hp.2 ht (Or.inl he) hz.2 ha hn).1
    rw [List.length_append,List.length_singleton] at hh
    omega
  have hshape := (neighborShape hm hp.1 hp.2 hq (Or.inr hb) (by omega) hd hn hstop).2
  have hlen := hp.2
  change adj G b = _ at hshape
  refine ⟨?_,?_,hstop⟩
  · rw [hshape]
    exact Or.inr ⟨m,hz,by omega,by omega,by omega⟩
  intro v hv hne
  rw [hshape]
  exact Or.inl ⟨hv,hne⟩

theorem rotateSuffix {x b v : Fin n} {S : VSet n} (hq : pathOn G S Q)
    (hx : Q.head? = some x) (hb : Q.getLast? = some b)
    (ha : ∀ w ∈ Q, w ≠ b → adj G b w) (hv : v ∈ Q) (hne : v ≠ x) :
    ∃ T, pathOn G S T ∧ Q.Perm T ∧ T.head? = some x ∧ T.getLast? = some v := by
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hv
  have hu : U ≠ [] := by
    intro he
    subst U
    exact hne (Option.some.inj hx)
  have hp := List.Perm.append_left U (List.reverse_perm (v::V)).symm
  have hl := List.getLast?_eq_some_getLast hu
  have ht : (v::V).getLast? = some b := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (by simp : v::V ≠ [])] at hb
    rw [List.getLast?_eq_some_getLast (by simp : v::V ≠ [])]
    exact hb
  have hf : (U ++ (v::V).reverse).head? = some x := by
    rw [List.head?_append,List.head?_eq_some_head hu] at hx ⊢
    exact hx
  have hdis := List.nodup_append.mp hq.2.1
  have hlast := List.mem_of_getLast? hl
  have hne' := hdis.2.2 _ hlast _ (List.mem_of_getLast? ht)
  have hlink := ha _ (List.mem_append.mpr (Or.inl hlast)) hne'
  have hq' := linkSplit (G := G) (P := U) (Q := v::V) hq.2.2.2
  refine ⟨_,⟨by simp [hu],hp.nodup hq.2.1,fun _ h => hq.2.2.1 _ (hp.mem_iff.mpr h),?_⟩,
    hp,hf,by simp [List.getLast?_append,List.getLast?_reverse]⟩
  exact linkJoin hq'.1 (linkReverse hq'.2 hdis.2.1) hl
    (by rw [List.head?_reverse,ht]) (adjSym hlink)

theorem attachedClique {x z : Fin n} (hm : 3 ≤ m) (hp : longIn G P m)
    (hd : m-1 ≤ minDeg G) (hn : ¬ hasPath G (allV n) (2*m)) (hz : atPos P m z)
    (hq : pathOn G (outside (verts P)) Q) (hl : Q.length = m-1)
    (hx : Q.head? = some x) (ha : adj G x z) :
    clique G (fun v => v ∈ Q ∨ v = z) ∧
      ∀ w ∈ Q, ∀ v, v ∉ P → adj G w v → v ∈ Q := by
  have hb := List.getLast?_eq_some_getLast hq.1
  obtain ⟨hbz,hball,_⟩ := attachedTerminal hm hp hd hn hz hq hl hx ha hb
  have hall (w : Fin n) (hw : w ∈ Q) :
      adj G w z ∧ (∀ v ∈ Q, v ≠ w → adj G w v) ∧
        ∀ v, v ∉ P → adj G w v → v ∈ Q := by
    obtain ⟨T,hT,he,hx',hw'⟩ : ∃ T, pathOn G (outside (verts P)) T ∧ Q.Perm T ∧
        (∃ a, T.head? = some a ∧ adj G a z) ∧ T.getLast? = some w := by
      by_cases h : w = x
      · subst w
        exact ⟨_,pathReverse hq,(List.reverse_perm _).symm,
          ⟨_,by rw [List.head?_reverse,hb],hbz⟩,by rw [List.getLast?_reverse,hx]⟩
      obtain ⟨T,hT,he,hx',hw'⟩ := rotateSuffix hq hx hb hball hw h
      exact ⟨_,hT,he,⟨_,hx',ha⟩,hw'⟩
    obtain ⟨a,hh,haz⟩ := hx'
    obtain ⟨hwz,hwall,hstop⟩ := attachedTerminal hm hp hd hn hz hT
      (he.length_eq.symm.trans hl) hh haz hw'
    exact ⟨hwz,fun v hv => hwall _ (he.mem_iff.mp hv),
      fun v hv h => he.mem_iff.mpr (hstop v hv h)⟩
  refine ⟨?_,fun w hw => (hall w hw).2.2⟩
  intro e he
  have hne : e.val.1 ≠ e.val.2 := by have := e.property;omega
  suffices adj G e.val.1 e.val.2 from edgeOfAdj this e (by simp [onEdges,edgeBetween,e.property])
  rcases he with ⟨h|h,h'|h'⟩
  · exact (hall _ h).2.1 _ h' hne.symm
  · rw [h'];exact (hall _ h).1
  · rw [h];exact adjSym (hall _ h').1
  exact False.elim (hne (h.trans h'.symm))

theorem rotateOutside (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    Q.length = m-1 ∧ verts Q = B ∧
    ∃ v, atPos P m v ∧ clique G (fun x => B x ∨ x = v) := by
  have hl := attachedOrder hp hh
  have hl' := hp.long.2
  obtain ⟨x,⟨hq,hx,_⟩,z,hz,ha⟩ := hp.start
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hz
  have hq' := pathWiden hq hp.comp.1
  have hm := hp.order
  have := positionBounds hm hp.long.1 hl' hq' (Or.inl hx) hi ha hp.noPath
  have hz' : atPos P m z := ⟨by omega,by rw [show m-1 = i by omega,hi]⟩
  obtain ⟨hc,hstop⟩ := attachedClique hm hp.long hp.deg hp.noPath hz' hq' hl hx ha
  have hxm := List.mem_of_head? hx
  have hh' : inside B (verts Q) :=
    propagate hp.comp.2.1 (hq.2.2.1 _ hxm) hxm (fun i j hi _ hj => hstop _ hi _ (hp.comp.1 j hj))
  have he : verts Q = B := funext fun i => propext ⟨hq.2.2.1 i,hh' i⟩
  exact ⟨hl,he,z,hz',by rw [← he];exact hc⟩

theorem replaceHalves (hp : AttachedPath G m P Q B) (hh : 2 ≤ Q.length) :
    threeCliques G m := by
  obtain ⟨hl,hB,z,hz,hcl⟩ := rotateOutside hp hh
  have hm := hp.order
  have hq := hp.start.choose_spec.1.1
  have hq' := pathWiden hq hp.comp.1
  have hP := hp.long
  have hd := hp.deg
  have hn := hp.noPath
  obtain ⟨U,V,z',rfl,hu,hv⟩ := divideMiddle hP.2 hm
  have hmid (T W : WalkList n) (h : T.length = m-1) :
      atPos (T ++ z'::W) m z' :=
    ⟨by omega,by rw [← h,List.getElem?_append_right (by omega),Nat.sub_self];rfl⟩
  have heq := Option.some.inj (hz.2.symm.trans (hmid U V hu).2)
  subst z
  have hu' := List.nodup_append.mp hP.1.2.1
  have hv' := List.nodup_cons.mp hu'.2.1
  have huv (u : Fin n) (h : u ∈ U) : u ∉ z'::V :=
    fun h' => hu'.2.2 _ h _ h' rfl
  have hqu (u : Fin n) (h : u ∈ U) : u ∉ Q :=
    fun h' => hq'.2.2.1 _ h' (List.mem_append.mpr (Or.inl h))
  have hqv (v : Fin n) (h : v ∈ z'::V) : v ∉ Q :=
    fun h' => hq'.2.2.1 _ h' (List.mem_append.mpr (Or.inr h))
  have hzq := hqv z' (by simp)
  have hzu : z' ∉ U := fun h => huv _ h (by simp)
  have hqHead := List.head?_eq_some_head hq.1
  have hqLast := List.getLast?_eq_some_getLast hq.1
  have hQ (v : Fin n) (h : v ∈ Q) : adj G v z' := by
    obtain ⟨e,he⟩ := pairExists (x := v) (y := z') (fun heq => hzq (heq ▸ h))
    have hb := hq.2.2.1 _ h
    refine ⟨e,by simp [he],hcl _ ?_⟩
    have := pairVertices (e := e) (x := v) (y := z') (by simp [he])
    unfold endsIn
    grind
  obtain ⟨hU,hV⟩ := linkSplit (G := G) (P := U) (Q := z'::V) hP.1.2.2.2
  have hqq := pathWiden hq (T := allV n) (fun _ _ => trivial)
  have hQQ := pathPrepend hqq hqHead (adjSym (hQ _ (List.mem_of_head? hqHead))) trivial hzq
  have hUZ : linked G (U ++ [z']) := by
    have hP' := hP.1.2.2.2
    rw [show U ++ z'::V = (U ++ [z']) ++ V by simp] at hP'
    exact (linkSplit hP').1
  have hA : longIn G (Q ++ z'::V) m := by
    refine ⟨⟨by simp,List.nodup_append.mpr ⟨hq.2.1,hu'.2.1,?_⟩,fun _ _ => trivial,
      linkJoin hqq.2.2.2 hV hqLast rfl (hQ _ (List.mem_of_getLast? hqLast))⟩,?_⟩
    · rintro i hi j hj rfl;exact hqv _ hj hi
    rw [List.length_append,List.length_cons];omega
  have hA' : pathOn G (outside (verts (Q ++ z'::V))) U := by
    refine ⟨by intro h;simp [h] at hu;omega,hu'.1,?_,hU⟩
    intro v h h'
    exact (List.mem_append.mp h').elim (hqu _ h) (huv _ h)
  have hC : longIn G (U ++ z'::Q) m := by
    refine ⟨⟨by simp,List.nodup_append.mpr ⟨hu'.1,hQQ.2.1,?_⟩,fun _ _ => trivial,?_⟩,?_⟩
    · rintro i hi j hj rfl
      rcases List.mem_cons.mp hj with rfl|h
      · exact hzu hi
      exact hqu _ hi h
    · rw [show U ++ z'::Q = (U ++ [z']) ++ Q by simp]
      exact linkJoin hUZ hqq.2.2.2 (by simp) hqHead (adjSym (hQ _ (List.mem_of_head? hqHead)))
    rw [List.length_append,List.length_cons];omega
  have hC' : pathOn G (outside (verts (U ++ z'::Q))) V := by
    refine ⟨by intro h;simp [h] at hv;omega,hv'.2,?_,(linkSplit (P := [z']) hV).2⟩
    intro v h h'
    rcases List.mem_append.mp h' with h'|h'
    · exact huv _ h' (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp h' with rfl|h'
    · exact hv'.1 h
    exact hqv _ (List.mem_cons_of_mem _ h) h'
  have hlast := List.getLast?_eq_some_getLast hA'.1
  have hfirst := List.head?_eq_some_head hC'.1
  have hxz : adj G (U.getLast hA'.1) z' := by
    rw [List.getLast?_eq_getElem?] at hlast
    apply indexAdj hP.1.2.2.2 hP.1.2.1 (i := U.length-1)
    · rw [List.getElem?_append_left (by omega),hlast]
    rw [show U.length-1+1 = m-1 by omega];exact hz.2
  have hyz : adj G (V.head hC'.1) z' := by
    rw [List.head?_eq_getElem?] at hfirst
    apply adjSym
    exact indexAdj hV hu'.2.1 (i := 0) rfl hfirst
  have h1 := (attachedClique hm hA hd hn (hmid Q V hl) (pathReverse hA')
    (by rw [List.length_reverse,hu]) (by rw [List.head?_reverse,hlast]) hxz).1
  have h2 := (attachedClique hm hC hd hn (hmid U Q hu) hC' hv hfirst hyz).1
  refine ⟨z',verts U,verts V,verts Q,fun _ h h' => huv _ h (List.mem_cons_of_mem _ h'),
    hqu,fun _ h => hqv _ (List.mem_cons_of_mem _ h),?_⟩
  intro T ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨hzu,(cardList hu'.1).trans hu,by simpa only [verts,List.mem_reverse] using h1⟩
  · exact ⟨hv'.1,(cardList hv'.2).trans hv,h2⟩
  exact ⟨hzq,(cardList hq.2.1).trans hl,by rw [hB];exact hcl⟩

theorem wingsPath (hm : 3 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [2*m] := by
  exact threeWingPath hm hr hw

theorem prependOutside (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G) (hp : longIn G P m)
    (hs : ∀ x, x ∉ P → neighbors G x = alternate P 1) :
    HasRainbowCopy c [2*m] := by
  obtain ⟨e,he⟩ := outsidePair (S := verts P) (by
    rw [cardList hp.1.2.1,hp.2];omega)
  apply prependReserved hm hr hp he.1 he.2 (by have := e.property;omega)
  · intro z hz
    exact show neighbors G e.val.1 z from (hs _ he.1).symm ▸ hz
  intro z hz
  exact show neighbors G e.val.2 z from (hs _ he.2).symm ▸ hz

theorem pathFinish (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hg : connected G (allV n)) (hd : m-1 ≤ minDeg G) (hp : longIn G P m) :
    HasRainbowCopy c [2*m] := by
  by_cases h : hasPath G (allV n) (2*m)
  · exact repCopy hr (copyPath h)
  apply Classical.byContradiction
  intro hf
  apply hf
  apply prependOutside hm hn hr hp
  intro v hv
  obtain ⟨B,hb,hv'⟩ := componentAt G (S := outside (verts P)) (x := v) hv
  have he : ∃ x, B x ∧ ∃ y ∈ P, adj G x y := by
    apply Classical.byContradiction
    intro hne
    have hs : inside (allV n) B := by
      apply propagate hg (x := v) trivial hv'
      intro i j hi _ _ ha
      exact hb.2.2 _ _ hi (fun hj => hne ⟨i,hi,j,hj,ha⟩) ha
    have hl := hp.2
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := P) (by omega)
    exact hb.1 y (hs y trivial) hy
  obtain ⟨x,hx,hy⟩ := he
  obtain ⟨k,⟨Q,hq,hh,rfl⟩,hmax⟩ := attain
      (fun k => ∃ Q, pathOn G B Q ∧ Q.head? = some x ∧ Q.length = k) n
      ⟨_,[x],pathSingleton G hx,rfl,rfl⟩ (by
        rintro _ ⟨q,hq,_,rfl⟩;rw [← cardList hq.2.1];exact cardLe _)
  have ht : AttachedPath G m P Q B :=
    ⟨hm,hn,hg,hd,hp,h,hb,x,⟨hq,hh,fun r hr he => hmax _ ⟨r,hr,he,rfl⟩⟩,hy⟩
  by_cases hl : 2 ≤ Q.length
  · exact False.elim (hf (wingsPath hm hr (replaceHalves ht hl)))
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  have he' : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl;omega)
  subst t
  have hno (y : Fin n) (hy : B y) (ha : adj G x y) : False := by
    have hne := adjNe ha
    have := hmax 2 ⟨_,pathPrepend (pathSingleton G hy) rfl ha hx (by simp [hne]),rfl,rfl⟩
    simp at this
  have hall := propagate hb.2.1 hx (T := fun i => i = x) rfl
    (by rintro i j rfl _ hj ha;exact False.elim (hno j hj ha))
  have heq : v = x := hall v hv'
  subst v
  apply funext
  intro z
  apply propext
  by_cases hz : z ∈ P
  · exact (prescribedPositions ht).2 x rfl z hz
  have h1 : ¬ adj G x z := fun ha => hno z (hb.2.2 _ _ hx hz ha) ha
  have h2 : ¬ alternate P 1 z := by
    rintro ⟨i,⟨_,hi⟩,_⟩
    obtain ⟨hi',rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact hz (List.getElem_mem hi')
  exact iff_of_false h1 h2

theorem pathThreshold (hm : 3 ≤ m) :
    2*m ≤ pathStart m ∧ (pathStart m ≤ n → C m ≤ L m n+1) := by
  by_cases he : m = 3
  · subst m
    have hl : L 3 n = n := by simp [L,chooseTwo]
    rw [hl]
    change 6 ≤ 6 ∧ (6 ≤ n → 7 ≤ n+1)
    omega
  have h4 : 4 ≤ m := by omega
  have h := (baseGap h4).1
  simp only [pathStart,he,↓reduceIte]
  refine ⟨by omega,fun hn => ?_⟩
  have := (crossover h4 (n := n) (by omega)).mpr hn
  omega

theorem pathBase (hm : 3 ≤ m) (hn : 2*m ≤ n) (hb : n ≤ pathStart m) :
    antiRamsey n [2*m] ≤ max (C m) (L m n+1) := by
  by_cases he : m = 3
  · subst m
    change n ≤ 6 at hb
    have : n = 6 := by omega
    subst n;exact pathSix
  apply (threshold _ _ _).mpr
  intro c hq
  apply Classical.byContradiction
  intro hf
  have ht : initialTrial c m :=
    ⟨⟨hm,hn,by unfold pathColors;omega,hf⟩,hb⟩
  obtain ⟨heq,hn',_⟩ := onlyEquality ht (by omega)
  obtain ⟨G,hr,hg⟩ := pathConnected ht
  have hd := equalityMin heq hr hg
  have hc : component G (allV n) (allV n) := ⟨fun _ h => h,hg,fun _ _ _ h _ => h⟩
  obtain ⟨P,hp,hl⟩ := longestInComponent hm hd hc (by rw [cardAll];omega)
  exact hf (pathFinish hm hn' hr hg hd ⟨hp,hl⟩)

theorem pathStep (hm : 3 ≤ m) (hn : pathStart m < n)
    (ih : antiRamsey (n-1) [2*m] ≤ L m (n-1)+1) :
    antiRamsey n [2*m] ≤ L m n+1 := by
  have h := pathThreshold (n := n) hm
  have h' := h.2 (by omega)
  have hn' : 2*m < n := by omega
  apply (threshold _ _ _).mpr
  intro c hq
  apply Classical.byContradiction
  intro hf
  have ht : pathTrial c m := ⟨hm,by omega,by unfold pathColors;omega,hf⟩
  have hd : everyMin c (m-1) := by
    intro G hr
    have := linearStep hm hn'
    have := deletionMin hf G hr
    omega
  obtain ⟨G,B,hg⟩ := maximizeComponent (by omega) c
  obtain ⟨hc,P,hp,hl⟩ := inductionConnected ht hn hd hg
  exact hf (pathFinish hm hn' hg.1 hc (hd _ hg.1) ⟨hp,hl⟩)

-- Theorem A.1, Yuan 1 (even specialization). This is also (1.2), second line.
theorem yuanEvenPath (hm : 3 ≤ m) (hn : 2*m ≤ n) :
    antiRamsey n [2*m] = max (C m) (L m n+1) := by
  apply Nat.le_antisymm _ (pathLower hm hn)
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : k+1 ≤ pathStart m
    · exact pathBase hm hn h
    have ht := pathThreshold (n := k) hm
    have := ht.2 (by omega)
    have ih' := ih (by omega)
    exact Nat.le_trans (pathStep hm (by omega) (by simp;omega)) (Nat.le_max_right _ _)

end
end Papers.arxiv_2612_35802
