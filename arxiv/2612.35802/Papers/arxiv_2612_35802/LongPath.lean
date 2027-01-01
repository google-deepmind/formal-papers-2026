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

public import Papers.arxiv_2612_35802.Bounds
public import Papers.arxiv_2612_35802.Outside
public import Papers.arxiv_2612_35802.RimTools

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- §3.2. The maximizing representative and the outside-path alternatives.
   Some of these statements also serve §4.2 and Appendix A. -/
variable {a b : Nat} {c : Coloring n} {G : Graph n} {B : VSet n} {P Q : WalkList n}

/-- A connected component of largest order over all representatives. -/
def largestRepComponent (c : Coloring n) (G : Graph n) (B : VSet n) :=
  rep c G ∧ component G (allV n) B ∧
    ∀ R S, rep c R → component R (allV n) S → card S ≤ card B

theorem maximizeComponent (hn : 0 < n) (c : Coloring n) :
    ∃ G B, largestRepComponent c G B := by
  obtain ⟨G,hg⟩ := getRep c
  obtain ⟨B,hb,_⟩ := componentAt G (S := allV n) (x := ⟨0,hn⟩) trivial
  obtain ⟨a,⟨R,S,hr,hs,rfl⟩,hm⟩ := attain
    (fun k => ∃ R S, rep c R ∧ component R (allV n) S ∧ card S = k)
    n ⟨_,G,B,hg,hb,rfl⟩ (by rintro _ ⟨_,T,_,_,rfl⟩;exact cardLe T)
  exact ⟨R,S,hr,hs,fun H T hh ht => hm _ ⟨H,T,hh,ht,rfl⟩⟩

theorem noSmallBridge (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (hs : ∀ S, component G (allV n) S → card S ≤ 2*m-2) :
    ∀ e, ¬ bridge G e := by
  rintro f ⟨hg,hne⟩
  let H : Graph n := fun e => G e ∧ e ≠ f
  obtain ⟨B,hb,hx⟩ := componentAt G (S := allV n) (x := f.val.1) trivial
  obtain ⟨X,hX,h1⟩ := componentAt H (S := allV n) (x := f.val.1) trivial
  obtain ⟨Y,hY,h2⟩ := componentAt H (S := allV n) (x := f.val.2) trivial
  have side : ∀ S, component H (allV n) S → ∀ v, S v → B v → inside S B := by
    intro S hc v hv h
    apply propagate hc.2.1 hv h
    rintro i j hi _ _ ⟨e,he,heg,_⟩
    exact hb.2.2 i j hi trivial ⟨e,he,heg⟩
  have ha : apart X Y := by
    intro v hv hv'
    have hh := propagate hY.2.1 hv' hv (fun i j hi _ _ => hX.2.2 i j hi trivial)
    obtain ⟨p,h,l,r⟩ := hX.2.1.2 _ _ h1 (hh _ h2)
    exact hne ⟨p,pathWiden h hX.1,l,r⟩
  have h := disjointCard ha (side X hX _ h1 hx)
    (side Y hY _ h2 (hb.2.2 _ _ hx trivial (edgeAdj hg)))
  have := bridgeSide hm hd (Or.inl rfl) hX h1
  have := bridgeSide hm hd (Or.inr rfl) hY h2
  have := hs B hb
  omega

theorem largeComponent (hm : 3 ≤ m) (hn : 2*m ≤ n) (hd : everyMin c (m-1))
    (hmax : largestRepComponent c G B) : 2*m-1 ≤ card B := by
  apply Classical.byContradiction
  intro h
  obtain ⟨hr,hb,hmax⟩ := hmax
  have hn' := noSmallBridge hm (hd _ hr) (fun S hs => by have := hmax _ S hr hs;omega)
  obtain ⟨x,hx⟩ := hb.2.1.1
  obtain ⟨y,hy⟩ := cardPos (S := outside B) (by have := cardOutside B;omega)
  obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (fun eq => hy (eq ▸ hx))
  obtain ⟨S,hs,hi⟩ := componentAt (swapIn c G e) (S := allV n) (x := x) trivial
  have hsub := propagate hb.2.1 hx hi (fun _ _ hu _ _ => closedSwap hr hs hn' hu)
  have hj := hs.2.2 x y hi trivial ⟨e,by simp [he],Or.inl rfl⟩
  exact Nat.not_le_of_gt (cardStrict hsub hj hy) (hmax _ _ (exchange hr e) hs)

theorem longestInComponent (hm : 3 ≤ m) (hd : m-1 ≤ minDeg G)
    (hc : component G (allV n) B) (hs : 2*m-1 ≤ card B) :
    hasPath G B (2*m-1) := by
  obtain ⟨z,hz⟩ := hc.2.1.1
  obtain ⟨P,hp⟩ := getLongest G hz
  apply pathLengthDown hp.1 (by omega)
  apply Classical.byContradiction
  intro h
  have hl := List.head?_eq_some_head hp.1.1
  have hr := List.getLast?_eq_some_getLast hp.1.1
  have hh := minAt G (P.head hp.1.1)
  have hh' := minAt G (P.getLast hp.1.1)
  obtain ⟨Q,i,j,hq,he,h1,h2,ha⟩ := closeLongest hc hp hl hr (by omega)
  have := longestSpans hc.2.1 hq h1 h2 ha
  have := he.length_eq
  omega

-- Lemma 3.4, lem-min-deg-force-long-path
theorem forceLongPath (hm : 3 ≤ m) (hn : 2*m ≤ n) (hd : everyMin c (m-1)) :
    ∃ R, rep c R ∧ hasPath R (allV n) (2*m-1) := by
  obtain ⟨R,S,h⟩ := maximizeComponent (by omega) c
  obtain ⟨p,hp,hl⟩ := longestInComponent hm (hd _ h.1) h.2.1 (largeComponent hm hn hd h)
  exact ⟨R,h.1,p,pathWiden hp h.2.1.1,hl⟩

/-- A path on 2m − 1 vertices in G. -/
def longIn (G : Graph n) (P : WalkList n) (m : Nat) :=
  pathOn G (allV n) P ∧ P.length = 2*m-1
/-- A long path and a longest remaining path in a representative of a two-path counterexample. -/
def pairOutside (c : Coloring n) (G : Graph n) (P Q : WalkList n) (a b : Nat) :=
  2 ≤ a ∧ a ≤ b ∧ 2*(a+b) ≤ n ∧ rep c G ∧ a+b-1 ≤ minDeg G ∧
    avoids c (pair a b) ∧ longIn G P (a+b) ∧ longest G (outside (verts P)) Q

theorem outsideNoPath (hs : pairOutside c G P Q a b) :
    ¬ hasPath G (allV n) (2*(a+b)) := by
  obtain ⟨ha,hb,_,hr,_,hf,_⟩ := hs
  intro hp
  apply hf
  apply rainbowContain (F := [2*(a+b)]) _ (repCopy hr (copyPath hp))
  exact (sandwich (by simp [pair,allEven];omega) (m := a+b) (by simp [pair];omega)).2

-- The even positions are alternate P 1.
theorem outsidePositions (hs : pairOutside c G P Q a b) :
    1 ≤ Q.length ∧ Q.length < 2*a ∧ ∀ x, endpoint Q x →
      deg G x = a+b-1 ∧ neighbors G x = unionV (without (verts Q) x) (alternate P Q.length) := by
  have hno := outsideNoPath hs
  obtain ⟨ha,hb,_,hr,hd,hf,⟨hp,hl⟩,hq⟩ := hs
  have hpos : 1 ≤ Q.length := by
    have h := hq.1.1
    cases Q <;> first | contradiction | simp
  have hlt : Q.length < 2*a := by
    apply Classical.byContradiction
    intro he
    obtain ⟨R,hR,hRl⟩ := pathLengthDown hq.1 (k := 2*a) (by omega) (by omega)
    have hP : pathOn G (verts P) P := ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩
    obtain ⟨T,hT,hTl⟩ := pathLengthDown hP (k := 2*b) (by omega) (by omega)
    apply hf
    apply repCopy hr
    refine ⟨[R,T],⟨by simp [pair,hRl,hTl],?_⟩,?_⟩
    · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
      refine List.nodup_append.mpr ⟨hR.2.1,hT.2.1,?_⟩
      rintro i hi j hj rfl
      exact hR.2.2.1 _ hi (hT.2.2.1 _ hj)
    intro e he
    simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
    exact he.elim (hR.2.2.2 e) (hT.2.2.2 e)
  refine ⟨hpos,hlt,?_⟩
  intro x hx
  apply neighborShape (by omega) hp hl hq.1 hx (by omega) hd hno
  intro y hy ha'
  apply Classical.byContradiction
  intro hn
  rcases hx with h|h
  · have := hq.2 _ (pathPrepend hq.1 h (adjSym ha') hy hn)
    simp at this;omega
  have := hq.2 _ (pathSnoc hq.1 h ha' hy hn)
  simp at this;omega

theorem singletonComplete (hs : pairOutside c G P Q a b) (hr : Q.length = 1) :
    independent G (outside (verts P)) ∧
      ∀ x y, alternate P 1 x → ¬ alternate P 1 y → adj G x y := by
  have hno := outsideNoPath hs
  obtain ⟨ha,hb,_,_,hd,_,⟨hp,hl⟩,hq⟩ := hs
  have hi : independent G (outside (verts P)) := by
    intro e he hg
    have hn := adjNe (edgeAdj hg)
    have := hq.2 _ (pathPrepend (pathSingleton G he.2) rfl (edgeAdj hg) he.1 (by simp [hn]))
    rw [hr] at this
    contradiction
  have hout (v : Fin n) (hv : v ∉ P) : neighbors G v = alternate P 1 := by
    apply forcedAlternate (by omega) hp hl (Nat.le_trans hd (minAt _ _)) hv _ hno
    rintro w ⟨e,he,hg⟩
    apply Classical.byContradiction
    intro hw
    have := pairVertices he
    change w ∉ P at hw
    exact hi e (by unfold endsIn outside verts;grind) hg
  refine ⟨hi,?_⟩
  intro x y hx hy
  by_cases h : y ∈ P
  · obtain ⟨i,hi⟩ := List.getElem?_of_mem h
    have he : i%2 = 0 := by
      have hn : ¬i%2 = 1 := fun eq => hy (placeEven hl hi eq)
      omega
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (l := Q) (by omega)
    have hz' : z ∉ P := hq.1.2.2.1 _ hz
    let r := fun w => if w = y then z else w
    have hnew : pathOn G (allV n) (P.map r) :=
      replacePosition hp hl hz' hi he (fun v hv => show neighbors G z v from (hout z hz').symm ▸ hv)
    have hne : y ≠ z := fun eq => hz' (eq ▸ h)
    have hn : y ∉ P.map r := by
      intro hmem
      obtain ⟨w,_,hw⟩ := List.mem_map.mp hmem
      unfold r at hw;grind
    have hsub : inside (neighbors G y) (verts (P.map r)) := by
      intro w hw
      have hwp : w ∈ P := by
        apply Classical.byContradiction
        intro hn'
        apply hy
        rw [← hout w hn']
        exact adjSym hw
      exact List.mem_map.mpr ⟨w,hwp,by simp [r,(adjNe hw).symm]⟩
    have hh := forcedAlternate (m := a+b) (by omega) hnew (by simp [hl])
      (Nat.le_trans hd (minAt _ _)) hn hsub hno
    apply adjSym
    change neighbors G y x
    rw [hh]
    have hxy : x ≠ y := fun eq => hy (eq ▸ hx)
    obtain ⟨j,⟨hj,hx'⟩,h1,h2,h3⟩ := hx
    exact ⟨j,⟨hj,by simp [List.getElem?_map,hx',r,hxy]⟩,h1,by simpa using h2,h3⟩
  exact adjSym (show neighbors G y x from (hout _ h).symm ▸ hx)

theorem weaveCross {xs ys : WalkList n} {y : Fin n}
    (hl : xs.length = ys.length) (hd : (y :: (ys ++ xs)).Nodup)
    (hc : ∀ a ∈ xs, ∀ b ∈ y::ys, adj G a b) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.head? = some y ∧ (y :: (ys ++ xs)).Perm Q := by
  induction xs generalizing ys y with
  | nil =>
    have he : ys = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst ys
    exact ⟨_,pathSingleton G (S := allV n) (x := y) trivial,rfl,List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨z,ys,rfl⟩ := List.exists_cons_of_ne_nil (l := ys) (by intro he;simp [he] at hl)
    have hm : (y :: ((z :: ys) ++ x :: xs)).Perm (y :: x :: z :: (ys ++ xs)) :=
      List.Perm.cons _ List.perm_middle
    have ⟨hy,hd'⟩ := List.nodup_cons.mp (hm.nodup hd)
    have ⟨hx,ht⟩ := List.nodup_cons.mp hd'
    obtain ⟨Q,hq,hh,hperm⟩ := ih (by simpa using hl) ht (fun a ha b hb =>
      hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have ha := hc x (by simp) z (by simp)
    have hb := hc x (by simp) y (by simp)
    have hp := pathPrepend hq hh ha trivial (fun h => hx (hperm.mem_iff.mpr h))
    have he := List.Perm.cons x hperm
    exact ⟨_,pathPrepend hp rfl (adjSym hb) trivial (fun h => hy (he.mem_iff.mpr h)),
      rfl,hm.trans (List.Perm.cons _ he)⟩

-- Exchanging a host edge removes at most one crossing pair.
theorem crossConflict (hg : rep c G) (hs : 0 < card B)
    (hc : ∀ x y, B x → ¬ B y → adj G x y) (e : Edge n) :
    ∃ x z, B x ∧ ∀ a b, B a → ¬ B b → (a ≠ x ∨ b ≠ z) → adj (swapIn c G e) a b := by
  by_cases h : ∃ x z, B x ∧ ¬ B z ∧ ¬ adj (swapIn c G e) x z
  · obtain ⟨x,z,hx,hz,hno⟩ := h
    obtain ⟨f,hf,hfg⟩ := hc x z hx hz
    have hcol : c f = c e := Classical.byContradiction fun hn =>
      hno ⟨f,hf,Or.inr ⟨hfg,hn⟩⟩
    refine ⟨x,z,hx,?_⟩
    intro a b ha hb hne
    obtain ⟨g,hg',hgg⟩ := hc a b ha hb
    refine ⟨g,hg',Or.inr ⟨hgg,?_⟩⟩
    intro he
    have heq := repInject hg.1 hgg hfg (he.trans hcol.symm)
    subst g
    have := pairVertices hf
    have := pairVertices hg'
    grind
  obtain ⟨x,hx⟩ := cardPos hs
  exact ⟨x,x,hx,fun a b ha hb _ => Classical.byContradiction fun hn => h ⟨a,b,ha,hb,hn⟩⟩

-- Keep both outside neighbors of the first B vertex away from the conflict.
theorem orientCross {u v a b : Fin n} {ys : WalkList n} (z : Fin n)
    (hd : (u :: v :: a :: b :: ys).Nodup) (huv : adj G u v) :
    ∃ u' v' w ts, (u :: v :: a :: b :: ys).Perm (u' :: v' :: w :: ts) ∧
      adj G u' v' ∧ v' ≠ z ∧ w ≠ z := by
  have hv : ∃ u' v', (u :: v :: a :: b :: ys).Perm (u' :: v' :: a :: b :: ys) ∧
      adj G u' v' ∧ v' ≠ z := by
    by_cases h : v = z
    · exact ⟨v,u,List.Perm.swap _ _ _,adjSym huv,by have := adjNe huv;grind⟩
    exact ⟨u,v,List.Perm.refl _,huv,h⟩
  obtain ⟨u',v',hp,ha,hn⟩ := hv
  by_cases h : a = z
  · exact ⟨u',v',b,a::ys,hp.trans (.cons _ (.cons _ (.swap _ _ _))),ha,hn,by
      simp [List.nodup_cons] at hd;grind⟩
  exact ⟨u',v',a,b::ys,hp,ha,hn,h⟩

theorem completeCrossPath (hm : 4 ≤ m) (hn : 2*m ≤ n) (hg : rep c G)
    (hs : card B = m-1) (hc : ∀ x y, B x → ¬ B y → adj G x y) :
    HasRainbowCopy c [2*m] := by
  let Y := (vertices (outside B)).take (m+1)
  have hylen : Y.length = m+1 := by
    have h : (vertices (outside B)).length = card (outside B) := rfl
    have := cardOutside B
    unfold Y
    rw [List.length_take,h];omega
  have hy : ∀ v ∈ Y, ¬ B v := fun _ h => vertexMem.mp (List.mem_of_mem_take h)
  have hd : Y.Nodup := (distinctVertices _).sublist (List.take_sublist _ _)
  obtain ⟨u,v,a,b,ws,hw⟩ : ∃ u v a b ws, Y = u::v::a::b::ws := by
    have : 4 ≤ Y.length := by omega
    match Y with
    | [] | [_] | [_,_] | [_,_,_] => simp_all
    | u::v::a::b::ws => exact ⟨u,v,a,b,ws,rfl⟩
  rw [hw] at hd
  obtain ⟨e,he⟩ := pairExists (x := u) (y := v) (by simp [List.nodup_cons] at hd;grind)
  obtain ⟨x,z,hx,hcross⟩ := crossConflict hg (by omega : 0 < card B) hc e
  have huv : adj (swapIn c G e) u v := ⟨e,by simp [he],Or.inl rfl⟩
  obtain ⟨i,j,w,ys,hperm,hij,hj,hw'⟩ := orientCross z hd huv
  have ho : ∀ v ∈ i::j::w::ys, ¬ B v := by
    intro t ht
    rw [hw] at hy
    exact hy t (hperm.mem_iff.mpr ht)
  let xs := (vertices B).erase x
  have hxs : (vertices B).Perm (x::xs) := List.perm_cons_erase (vertexMem.mpr hx)
  have hbx : ∀ v ∈ x::xs, B v := fun _ hv => vertexMem.mp (hxs.mem_iff.mpr hv)
  have hxnd := hxs.nodup (distinctVertices B)
  have hnd : ((i::j::w::ys) ++ (x::xs)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hperm.nodup hd,hxnd,?_⟩
    rintro p hp q hq rfl
    exact ho p hp (hbx _ hq)
  have hp : ((i::j::w::ys) ++ (x::xs)).Perm (i::j::x::w::(ys ++ xs)) :=
    List.Perm.cons _ (List.Perm.cons _ (List.perm_middle (l₁ := w::ys)))
  obtain ⟨hi,hnd'⟩ := List.nodup_cons.mp (hp.nodup hnd)
  obtain ⟨hj',hnd''⟩ := List.nodup_cons.mp hnd'
  obtain ⟨hx',ht⟩ := List.nodup_cons.mp hnd''
  have hxlen : xs.length = m-2 := by
    have hh := hxs.length_eq
    change card B = xs.length+1 at hh
    omega
  have hyl : ys.length = m-2 := by
    rw [hw,hperm.length_eq] at hylen
    simp only [List.length_cons] at hylen
    omega
  have hall : ∀ p ∈ xs, ∀ q ∈ w::ys, adj (swapIn c G e) p q := by
    intro p hp q hq
    have hne : p ≠ x := fun eq => (List.nodup_cons.mp hxnd).1 (eq ▸ hp)
    exact hcross _ _ (hbx _ (List.mem_cons_of_mem _ hp))
      (ho _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))) (Or.inl hne)
  obtain ⟨Q,hq,hh,hp'⟩ := weaveCross (hxlen.trans hyl.symm) ht hall
  have hxw := hcross x w hx (ho _ (by simp)) (Or.inr hw')
  have hxj := hcross x j hx (ho _ (by simp)) (Or.inr hj)
  have h1 := pathPrepend hq hh hxw trivial (fun h => hx' (hp'.mem_iff.mpr h))
  have h2 := pathPrepend h1 rfl (adjSym hxj) trivial
    (fun h => hj' ((List.Perm.cons x hp').mem_iff.mpr h))
  have h3 := pathPrepend h2 rfl hij trivial
    (fun h => hi ((List.Perm.cons j (List.Perm.cons x hp')).mem_iff.mpr h))
  apply repCopy (exchange hg e)
  apply copyPath (S := allV n)
  refine ⟨_,h3,?_⟩
  rw [List.length_cons,List.length_cons,List.length_cons,← hp'.length_eq,
    List.length_cons,List.length_append]
  omega

-- Shared center and three disjoint wings.
/-- Three cliques of order m sharing one vertex and otherwise disjoint. -/
def threeCliques (G : Graph n) (m : Nat) :=
  ∃ (x : Fin n) (A B C' : VSet n), apart A B ∧ apart A C' ∧ apart B C' ∧
    ∀ T ∈ [A,B,C'], ¬ T x ∧ card T = m-1 ∧ clique G (fun y => T y ∨ y = x)

theorem insertOutside (hs : pairOutside c G P Q a b) (hr : 2 ≤ Q.length)
    (hg : 2 ≤ a+b-Q.length) : hasPath G (allV n) (2*(a+b)) := by
  have he := (outsidePositions hs).2.2
  have hq := hs.2.2.2.2.2.2.2.1
  obtain ⟨hp,hl⟩ := hs.2.2.2.2.2.2.1
  have hx := List.head?_eq_some_head hq.1
  have hy := List.getLast?_eq_some_getLast hq.1
  have hi : Q.length < P.length := by omega
  have hj : Q.length+2 < P.length := by omega
  have h1 := List.getElem?_eq_getElem hi
  have h2 := List.getElem?_eq_getElem hj
  apply insertAcross hp hq h1 h2 (by omega) hx hy _ _ (by omega) (by omega)
  · rw [show adj G (Q.head hq.1) = _ from (he _ (Or.inl hx)).2]
    exact Or.inr ⟨Q.length+1,⟨by omega,h1⟩,by omega,by omega,by omega⟩
  rw [show adj G (Q.getLast hq.1) = _ from (he _ (Or.inr hy)).2]
  exact Or.inr ⟨Q.length+2+1,⟨by omega,h2⟩,by omega,by omega,by omega⟩

theorem endpointClique {S : VSet n} {z : Fin n} (hp : pathOn G S P) (hl : 3 ≤ P.length)
    (ha : ∀ T, pathOn G S T → P.Perm T → ∀ x, T.head? = some x →
      adj G x z ∧ ∀ v ∈ T, v ≠ x → adj G x v) :
    clique G (fun v => v ∈ P ∨ v = z) := by
  have hh := List.head?_eq_some_head hp.1
  have ht := List.getLast?_eq_some_getLast hp.1
  have hne : P.getLast hp.1 ≠ P.head hp.1 := by
    intro he
    rw [List.head?_eq_getElem?] at hh
    rw [List.getLast?_eq_getElem?,he] at ht
    have := indexUnique hp.2.1 hh ht
    omega
  have hlast := (ha _ hp (.refl _) _ hh).2 _ (List.mem_of_getLast? ht) hne
  have hcycle : cycleOn G (allV n) P := by
    refine ⟨hl,hp.2.1,fun _ _ => trivial,?_⟩
    unfold cycleGraph
    rw [List.take_one,hh]
    exact linkJoin hp.2.2.2
      (show linked G [P.head hp.1] by simp [linked,subgraph,pathGraph,pathEdges,onEdges])
      ht rfl (adjSym hlast)
  have hall (x : Fin n) (hx : x ∈ P) : adj G x z ∧ ∀ v ∈ P, v ≠ x → adj G x v := by
    obtain ⟨T,hq,he,ht'⟩ := cycleStart hcycle hx
    have htS : pathOn G S T := ⟨hq.1,hq.2.1,
      fun v hv => hp.2.2.1 v (he.mem_iff.mpr hv),hq.2.2.2⟩
    obtain ⟨hxz,hh'⟩ := ha T htS he x ht'
    exact ⟨hxz,fun v hv => hh' v (he.mem_iff.mp hv)⟩
  intro e he
  have hne' : e.val.1 ≠ e.val.2 := by have := e.property;omega
  suffices adj G e.val.1 e.val.2 from edgeOfAdj this e (by simp [onEdges,edgeBetween,e.property])
  rcases he with ⟨h|h,h'|h'⟩
  · exact (hall _ h).2 _ h' hne'.symm
  · rw [h'];exact (hall _ h).1
  · rw [h];exact adjSym (hall _ h').1
  exact False.elim (hne' (h.trans h'.symm))

theorem wingClique {z : Fin n} (ha : 2 ≤ a) (hn : 2*(a+a) ≤ n) (hr : rep c G)
    (hd : a+a-1 ≤ minDeg G) (hf : avoids c (pair a a)) (hp : longIn G P (a+a))
    (hz : atPos P (a+a) z) (hq : pathOn G (outside (verts P)) Q) (hl : Q.length = a+a-1) :
    clique G (fun v => v ∈ Q ∨ v = z) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l := Q) (by omega)
  obtain ⟨R,hR⟩ := getLongest G (hq.2.2.1 x hx)
  have hs : pairOutside c G P R a a := ⟨ha,by omega,hn,hr,hd,hf,hp,hR⟩
  have hlen := (outsidePositions hs).2.1
  apply endpointClique hq (by omega)
  intro T ht he y hy
  have hT : longest G (outside (verts P)) T :=
    ⟨ht,fun W hw => by have := hR.2 _ hw;have := he.length_eq;omega⟩
  have hs' : pairOutside c G P T a a := ⟨ha,by omega,hn,hr,hd,hf,hp,hT⟩
  have h := ((outsidePositions hs').2.2 y (Or.inl hy)).2
  have hn' := hp.2
  have := he.length_eq
  change adj G y = _ at h
  rw [h]
  exact ⟨Or.inr ⟨a+a,hz,by omega,by omega,by omega⟩,fun v hv he => Or.inl ⟨hv,he⟩⟩

theorem balancedWings (hs : pairOutside c G P Q a b) (hr : 2 ≤ Q.length)
    (hg : a+b-Q.length < 2) :
    Q.length = a+b-1 ∧ a = b ∧ threeCliques G (a+b) := by
  have hlt := (outsidePositions hs).2.1
  have ha := hs.1
  have hb := hs.2.1
  have he : a = b := by omega
  subst b
  have hl : Q.length = a+a-1 := by omega
  have he' := (outsidePositions hs).2.2
  refine ⟨hl,rfl,?_⟩
  obtain ⟨_,_,hn,hR,hd,hf,hp,hq⟩ := hs
  obtain ⟨U,V,z,rfl,hu,hv⟩ := divideMiddle hp.2 (by omega)
  have hz (T W : WalkList n) (h : T.length = a+a-1) :
      atPos (T ++ z::W) (a+a) z :=
    ⟨by omega,by rw [← h,List.getElem?_append_right (by omega),Nat.sub_self];rfl⟩
  have hC := wingClique ha hn hR hd hf hp (hz U V hu) hq.1 hl
  have hu' := List.nodup_append.mp hp.1.2.1
  have hv' := List.nodup_cons.mp hu'.2.1
  have huv (u : Fin n) (h : u ∈ U) : u ∉ z::V :=
    fun h' => hu'.2.2 _ h _ h' rfl
  have hqu (u : Fin n) (h : u ∈ U) : u ∉ Q :=
    fun h' => hq.1.2.2.1 _ h' (List.mem_append.mpr (Or.inl h))
  have hqv (v : Fin n) (h : v ∈ z::V) : v ∉ Q :=
    fun h' => hq.1.2.2.1 _ h' (List.mem_append.mpr (Or.inr h))
  have hzq := hqv z (by simp)
  have hzu : z ∉ U := fun h => huv _ h (by simp)
  have hqHead := List.head?_eq_some_head hq.1.1
  have hqLast := List.getLast?_eq_some_getLast hq.1.1
  have hz' : alternate (U ++ z::V) Q.length z := by
    have := hp.2
    exact ⟨a+a,hz _ _ hu,by omega,by omega,by omega⟩
  have hQ (v : Fin n) (h : endpoint Q v) : adj G v z := by
    change neighbors G v z
    rw [(he' v h).2]
    exact Or.inr hz'
  obtain ⟨hU,hV⟩ := linkSplit (G := G) (P := U) (Q := z::V) hp.1.2.2.2
  have hQ' := pathWiden hq.1 (T := allV n) (fun _ _ => trivial)
  have hQQ := pathPrepend hQ' hqHead (adjSym (hQ _ (Or.inl hqHead))) trivial hzq
  have hUZ : linked G (U ++ [z]) := by
    have hP := hp.1.2.2.2
    rw [show U ++ z::V = (U ++ [z]) ++ V by simp] at hP
    exact (linkSplit hP).1
  have hA : longIn G (Q ++ z::V) (a+a) := by
    refine ⟨⟨by simp,List.nodup_append.mpr ⟨hq.1.2.1,hu'.2.1,?_⟩,fun _ _ => trivial,
      linkJoin hQ'.2.2.2 hV hqLast rfl (hQ _ (Or.inr hqLast))⟩,?_⟩
    · rintro i hi j hj rfl;exact hqv _ hj hi
    rw [List.length_append,List.length_cons];omega
  have hA' : pathOn G (outside (verts (Q ++ z::V))) U := by
    refine ⟨by intro h;simp [h] at hu;omega,hu'.1,?_,hU⟩
    intro v h h'
    exact (List.mem_append.mp h').elim (hqu _ h) (huv _ h)
  have hB : longIn G (U ++ z::Q) (a+a) := by
    refine ⟨⟨by simp,List.nodup_append.mpr ⟨hu'.1,hQQ.2.1,?_⟩,fun _ _ => trivial,?_⟩,?_⟩
    · rintro i hi j hj rfl
      rcases List.mem_cons.mp hj with rfl|h
      · exact hzu hi
      exact hqu _ hi h
    · rw [show U ++ z::Q = (U ++ [z]) ++ Q by simp]
      exact linkJoin hUZ hQ'.2.2.2 (by simp) hqHead (adjSym (hQ _ (Or.inl hqHead)))
    rw [List.length_append,List.length_cons];omega
  have hB' : pathOn G (outside (verts (U ++ z::Q))) V := by
    refine ⟨by intro h;simp [h] at hv;omega,hv'.2,?_,(linkSplit (P := [z]) hV).2⟩
    intro v h h'
    rcases List.mem_append.mp h' with h'|h'
    · exact huv _ h' (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp h' with rfl|h'
    · exact hv'.1 h
    exact hqv _ (List.mem_cons_of_mem _ h) h'
  have h1 := wingClique ha hn hR hd hf hA (hz _ _ hl) hA' hu
  have h2 := wingClique ha hn hR hd hf hB (hz _ _ hu) hB' hv
  refine ⟨z,verts U,verts V,verts Q,fun _ h h' => huv _ h (List.mem_cons_of_mem _ h'),
    hqu,fun _ h => hqv _ (List.mem_cons_of_mem _ h),?_⟩
  intro T ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨hzu,(cardList hu'.1).trans hu,h1⟩
  · exact ⟨hv'.1,(cardList hv'.2).trans hv,h2⟩
  exact ⟨hzq,(cardList hq.1.2.1).trans hl,hC⟩

theorem wingLinked {T : VSet n} {P : WalkList n} (hc : clique G T)
    (hp : ∀ v ∈ P, T v) : linked G P := by
  intro e he
  exact hc e ⟨hp _ (pathEnds he _ (Or.inl rfl)),hp _ (pathEnds he _ (Or.inr rfl))⟩

theorem weaveWings {A D : VSet n} {x a b : Fin n}
    (hab : apart A B) (had : apart A D) (hbd : apart B D)
    (hax : ¬ A x) (hbx : ¬ B x) (hdx : ¬ D x) (ha : A a) (hb : B b)
    (h1 : clique G A)
    (h2 : clique G (fun v => B v ∨ v = x))
    (h3 : clique G (fun v => D v ∨ v = x)) (hjoin : adj G a b)
    (hlen : card A + card B + card D + 1 = 2*m) : hasPath G (allV n) (2*m) := by
  let L := (a::(vertices A).erase a).reverse
  let R := b::(vertices B).erase b
  let T := vertices D
  have hl : (vertices A).Perm L :=
    (List.perm_cons_erase (vertexMem.mpr ha)).trans (List.reverse_perm _).symm
  have hr : (vertices B).Perm R := List.perm_cons_erase (vertexMem.mpr hb)
  have hL (v) : v ∈ L ↔ A v := hl.mem_iff.symm.trans vertexMem
  have hR (v) : v ∈ R ↔ B v := hr.mem_iff.symm.trans vertexMem
  have hT (v) : v ∈ T ↔ D v := vertexMem
  have hlk : linked G L := wingLinked h1 fun v hv => (hL _).mp hv
  have htk : linked G (x::T) := wingLinked h3 (by simp [hT];grind)
  have hr' : linked G R := wingLinked h2 fun v hv => Or.inl ((hR _).mp hv)
  obtain ⟨z,hz⟩ : ∃ z, R.getLast? = some z :=
    ⟨_,List.getLast?_eq_some_getLast (by simp [R])⟩
  have hz' := (hR _).mp (List.mem_of_getLast? hz)
  obtain ⟨e,he⟩ := pairExists (x := z) (y := x) (by intro h;exact hbx (h ▸ hz'))
  have hadj : adj G z x := by
    refine ⟨e,by simp [he],h2 e ?_⟩
    have := pairVertices (e := e) (x := z) (y := x) (by simp [he])
    unfold endsIn
    grind
  have huk : linked G (R ++ x::T) := linkJoin hr' htk hz rfl hadj
  have hpk : linked G (L ++ (R ++ x::T)) :=
    linkJoin hlk huk (by simp [L]) rfl hjoin
  have hln := hl.nodup (distinctVertices A)
  have hrn := hr.nodup (distinctVertices B)
  have htn : T.Nodup := distinctVertices D
  refine ⟨_,⟨by simp [R],?_,fun _ _ => trivial,hpk⟩,?_⟩
  · simp only [List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append,hL,hR,hT]
    refine ⟨hln,⟨hrn,⟨hdx,htn⟩,?_⟩,?_⟩
    · rintro i hi j hj rfl
      exact hj.elim (fun eq => hbx (eq ▸ hi)) (hbd i hi)
    rintro i hi j hj rfl
    exact hj.elim (hab i hi) (fun h => h.elim (fun eq => hax (eq ▸ hi)) (had i hi))
  rw [List.length_append,List.length_append,← hl.length_eq,← hr.length_eq,List.length_cons]
  change card A + (card B + (card D + 1)) = _
  omega

theorem wingDisjoint {A D : VSet n} {x : Fin n} {e : Edge n} (h : apart A D)
    (he : endsIn (fun v => A v ∨ v = x) e) : ¬ endsIn (fun v => D v ∨ v = x) e := by
  intro h'
  have ho (v) (ha : A v ∨ v = x) (hd : D v ∨ v = x) : v = x := by
    rcases ha with ha|ha
    · exact hd.resolve_left (h v ha)
    exact ha
  have := ho _ he.1 h'.1
  have := ho _ he.2 h'.2
  have := e.property
  omega

theorem wingSingleton (v : Fin n) : card (n := n) (fun w => w = v) = 1 := by
  have h : (fun w => w = v) = verts [v] := funext fun _ => propext (by simp [verts])
  rw [h,cardList (by simp)]
  rfl

theorem wingSingleClique (R : Graph n) (v : Fin n) : clique R (fun w => w = v) := by
  rintro e ⟨h,h'⟩
  have := e.property
  exact False.elim (by omega)

theorem wingSpare {D : VSet n} (hd : 2 ≤ card D) (x : Fin n) (f : Edge n) :
    ∃ t, D t ∧ ¬ endsIn (fun v => v = t ∨ v = x) f := by
  obtain ⟨t,ht⟩ := cardPos (S := D) (by omega)
  by_cases hf : endsIn (fun v => v = t ∨ v = x) f
  · have he : ∃ z, D z ∧ z ≠ t := by
      apply Classical.byContradiction
      intro h
      have hl : card D ≤ 1 := lenSubset (distinctVertices D) (r := [t])
        fun z hz => List.mem_singleton.mpr (Classical.byContradiction
          fun hn => h ⟨z,vertexMem.mp hz,hn⟩)
      omega
    obtain ⟨z,hz,hn⟩ := he
    exact ⟨z,hz,wingDisjoint (A := fun v => v = t) (D := fun v => v = z)
      (by rintro i rfl;exact Ne.symm hn) hf⟩
  exact ⟨t,ht,hf⟩

theorem wingStart {A D : VSet n} {x a b : Fin n}
    (hm : 3 ≤ m) (hab : apart A B) (had : apart A D) (hbd : apart B D)
    (hax : ¬ A x) (hbx : ¬ B x) (hdx : ¬ D x) (ha : A a) (hb : B b)
    (hB : card B = m-1) (hD : card D = m-1)
    (h2 : clique G (fun v => B v ∨ v = x))
    (h3 : clique G (fun v => D v ∨ v = x)) (hjoin : adj G a b) :
    hasPath G (allV n) (2*m) := by
  apply weaveWings (A := fun v => v = a) _ _ hbd _ hbx hdx rfl hb
    (wingSingleClique G a) h2 h3 hjoin
  · rw [wingSingleton];omega
  · rintro i rfl;exact hab _ ha
  · rintro i rfl;exact had _ ha
  intro h;exact hax (h ▸ ha)

theorem threeWingPath (hm : 3 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [2*m] := by
  obtain ⟨x,A,B,D,hab,had,hbd,hw'⟩ := hw
  obtain ⟨hax,hA,h1⟩ := hw' A (by simp)
  obtain ⟨hbx,hB,h2⟩ := hw' B (by simp)
  obtain ⟨hdx,hD,h3⟩ := hw' D (by simp)
  obtain ⟨a,ha⟩ := cardPos (S := A) (by omega)
  obtain ⟨b,hb⟩ := cardPos (S := B) (by omega)
  have hn : a ≠ b := fun eq => hab a ha (eq ▸ hb)
  obtain ⟨e,he⟩ := pairExists hn
  obtain ⟨f,hf,hc⟩ := hr.2 e
  let R := swapIn c G e
  have hj : adj R a b := ⟨e,by simp [he],Or.inl rfl⟩
  have keep (S : VSet n) (hs : clique G S) (ho : ¬ endsIn S f) : clique R S := by
    intro g hg
    have h := hs g hg
    refine Or.inr ⟨h,?_⟩
    intro heq
    have hu := repInject hr.1 h hf (heq.trans hc.symm)
    exact ho (hu ▸ hg)
  apply repCopy (exchange hr e)
  apply copyPath (S := allV n)
  by_cases hfa : endsIn (fun v => A v ∨ v = x) f
  · exact wingStart hm hab had hbd hax hbx hdx ha hb hB hD
      (keep _ h2 (wingDisjoint hab hfa)) (keep _ h3 (wingDisjoint had hfa)) hj
  have keepA := keep _ h1 hfa
  by_cases hfb : endsIn (fun v => B v ∨ v = x) f
  · have hba : apart B A := fun v hv hv' => hab v hv' hv
    exact wingStart hm hba hbd had hbx hax hdx hb ha hA hD
      keepA (keep _ h3 (wingDisjoint hbd hfb)) (adjSym hj)
  obtain ⟨t,ht,hn'⟩ := wingSpare (D := D) (by omega) x f
  have htc : clique G (fun v => v = t ∨ v = x) := by
    have sub (v : Fin n) (hv : v = t ∨ v = x) : D v ∨ v = x := by
      rcases hv with rfl|h
      · exact Or.inl ht
      exact Or.inr h
    exact fun g hg => h3 g ⟨sub _ hg.1,sub _ hg.2⟩
  have hat : apart A (fun v => v = t) := by rintro v hv rfl; exact had _ hv ht
  have hbt : apart B (fun v => v = t) := by rintro v hv rfl; exact hbd _ hv ht
  exact weaveWings hab hat hbt hax hbx (fun h => hdx (h ▸ ht)) ha hb
    (fun g hg => keepA g ⟨Or.inl hg.1,Or.inl hg.2⟩) (keep _ h2 hfb)
    (keep _ htc hn') hj (by rw [wingSingleton];omega)

theorem wingsPair (hm : 4 ≤ m) (hr : rep c G) (hw : threeCliques G m) :
    HasRainbowCopy c [m,m] := by
  apply rainbowContain (F := [2*m]) _ (threeWingPath (by omega) hr hw)
  intro N ps hps
  obtain ⟨p,rfl,hp⟩ := List.map_eq_singleton_iff.mp hps.1
  obtain ⟨qs,he,hf,hs⟩ := cutPath [m,m] p (by simp;omega)
  refine ⟨qs,⟨he,?_⟩,?_⟩
  · rw [hf];simpa using hps.2
  intro e he'
  simpa [onEdges] using hs e he'

theorem orderedSplit (ha : 2 ≤ a) (hb : a ≤ b) (hn : 2*(a+b) ≤ n)
    (hd : everyMin c (a+b-1)) : HasRainbowCopy c (pair a b) := by
  apply Classical.byContradiction
  intro hf
  obtain ⟨G,hr,P,hp,hl⟩ := forceLongPath (by omega) hn hd
  have hcard := cardOutside (verts P)
  rw [cardList hp.2.1] at hcard
  obtain ⟨x,hx⟩ := cardPos (S := outside (verts P)) (by omega)
  obtain ⟨Q,hq⟩ := getLongest G hx
  have ht : pairOutside c G P Q a b := ⟨ha,hb,hn,hr,hd _ hr,hf,⟨hp,hl⟩,hq⟩
  have hsub : contained (pair a b) [2*(a+b)] :=
    (sandwich (F := pair a b) (by simp [pair,allEven];omega) (m := a+b)
      (by simp [pair];omega)).2
  by_cases hs : Q.length = 1
  · exact hf (rainbowContain hsub (completeCrossPath (by omega) hn hr
      (alternateCard hp.2.1 hl) (singletonComplete ht hs).2))
  have hq' := (outsidePositions ht).1
  have ht' : 2 ≤ Q.length := by omega
  by_cases hg : 2 ≤ a+b-Q.length
  · exact hf (rainbowContain hsub (repCopy hr (copyPath (insertOutside ht ht' hg))))
  obtain ⟨_,he,hw⟩ := balancedWings ht ht' (by omega)
  have h := wingsPair (by omega) hr hw
  rw [show pair a b = [a+b,a+b] by unfold pair;congr 1 <;> grind] at hf
  exact hf h

-- Lemma 3.5, lem-long-path-splitting
theorem splitLongPath (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hd : everyMin c (m-1)) : HasRainbowCopy c (pair a b) := by
  subst m
  by_cases h : a ≤ b
  · exact orderedSplit ha h hn hd
  rw [Nat.add_comm] at hn hd
  exact rainbowContain (permContain (List.Perm.swap _ _ [])) (orderedSplit hb (by omega) hn hd)

/- §4.2. The reserved edge is a host edge. -/
theorem reservePositions (hm : 3 ≤ m) (hn : 2*m < n) (hr : rep c G)
    (hd : m-1 ≤ minDeg G) (hp : longIn G P m) (hf : avoids c (D m)) :
    independent G (outside (verts P)) ∧
    ∀ x, x ∉ P → neighbors G x = alternate P 1 := by
  have _ := hn
  have hlong : ¬ hasPath G (allV n) (2*m) := by
    intro h
    apply hf
    apply rainbowContain (F := [2*m]) _ (repCopy hr (copyPath h))
    exact (sandwich (by simp [allEven,D];omega) (m := m) (by simp [D];omega)).2
  have hi : independent G (outside (verts P)) := by
    intro e he hg
    have hn1 : e.val.1 ∉ P := he.1
    have hn2 : e.val.2 ∉ P := he.2
    have hne := adjNe (edgeAdj hg)
    have hlen := hp.2
    obtain ⟨v,t,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
    have ht : linked G t := (linkSplit (G := G) (P := [v]) hp.1.2.2.2).2
    have htd := (List.nodup_cons.mp hp.1.2.1).2
    have hE : pathEdges [e.val.1,e.val.2] = [e] := by simp [pathEdges,edgeBetween,e.property]
    apply hf
    apply repCopy hr
    refine ⟨[t,[e.val.1,e.val.2]],⟨?_,?_⟩,?_⟩
    · simp only [List.length_cons] at hlen
      simp [D];omega
    · simp [List.nodup_append,List.nodup_cons,htd,hne]
      grind
    intro f h
    simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      hE,List.mem_singleton] at h
    exact h.elim (ht f) (fun eq => eq ▸ hg)
  refine ⟨hi,?_⟩
  intro x hx
  apply forcedAlternate hm hp.1 hp.2 (Nat.le_trans hd (minAt G x)) hx _ hlong
  rintro y ⟨e,he,hg⟩
  apply Classical.byContradiction
  intro hy
  apply hi e _ hg
  have := pairVertices he
  change y ∉ P at hy
  unfold endsIn outside verts
  grind

theorem replaceTail (hm : 3 ≤ m) (hr : rep c G) (hp : longIn G P m)
    {x y v : Fin n} (hv : P.head? = some v) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (ha : ∀ z, alternate P 1 z → adj G x z) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.length = 2*m-2 ∧ v ∉ Q ∧ y ∉ Q ∧ Q.head? = P[1]? ∧
      ∀ i, hostColor c v y i → i ∉ colors c (pathGraph Q) := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hv
  have hl := hp.2
  have hl' : t.length = 2*m-2 := by simp only [List.length_cons] at hl;omega
  have hne' : v ≠ y := fun h => hy (by simp [h])
  obtain ⟨e,he⟩ := pairExists hne'
  obtain ⟨f,hg,hc⟩ := hr.2 e
  have hv' := (List.nodup_cons.mp hp.1.2.1).1
  have hy' : y ∉ t := fun h => hy (List.mem_cons_of_mem _ h)
  have hvx : v ≠ x := fun eq => hx (by simp [eq])
  suffices ∃ Q, pathOn G (allV n) Q ∧ Q.length = 2*m-2 ∧ v ∉ Q ∧ y ∉ Q ∧ Q.head? = t[0]? ∧
      f ∉ pathEdges Q by
    obtain ⟨Q,hq,hql,hv,hy,hhead,hf⟩ := this
    refine ⟨Q,hq,hql,hv,hy,hhead,?_⟩
    rintro i ⟨g,hg',rfl⟩ hi
    have : g = e := by simpa [he] using hg'
    subst g
    obtain ⟨a,hh,he'⟩ := (memColors _).mp hi
    have eq := repInject hr.1 (hq.2.2.2 a hh) hg (he'.trans hc.symm)
    exact hf (eq ▸ hh)
  by_cases hf : f ∈ pathEdges t
  · obtain ⟨i,a,b,h1,h2,hf'⟩ := edgeIndex hf
    have hodd : ∃ j z, t[j]? = some z ∧ j%2 = 1 ∧ incident f z := by
      by_cases h : i%2 = 1
      · exact ⟨i,a,h1,h,(pairEnds hf').1⟩
      exact ⟨i+1,b,h2,by omega,(pairEnds hf').2.1⟩
    obtain ⟨j,z,hz,hj,hiz⟩ := hodd
    let r := fun w => if w = z then x else w
    have hmap : pathOn G (allV n) ((v::t).map r) :=
      replacePosition hp.1 hl hx (i := j+1) hz (by omega) ha
    have hq : linked G (t.map r) := (linkSplit (G := G) (P := [r v]) hmap.2.2.2).2
    refine ⟨t.map r,⟨by intro h;have := congrArg List.length h;rw [List.length_map,List.length_nil] at this;omega,
      (List.nodup_cons.mp hmap.2.1).2,fun _ _ => trivial,hq⟩,by simp [hl'],?_,?_,?_,?_⟩
    · intro h
      obtain ⟨w,hw,heq⟩ := List.mem_map.mp h
      unfold r at heq;grind
    · intro h
      obtain ⟨w,hw,heq⟩ := List.mem_map.mp h
      unfold r at heq;grind
    · rw [List.head?_eq_getElem?,List.getElem?_map]
      cases h0 : t[0]? with
      | none => rfl
      | some w =>
        have hn : w ≠ z := by
          intro h
          subst w
          have := indexUnique (List.nodup_cons.mp hp.1.2.1).2 h0 hz
          omega
        simp [r,hn]
    intro h
    obtain ⟨w,hw,heq⟩ := List.mem_map.mp (pathEnds h z hiz)
    have := List.mem_iff_getElem?.mpr ⟨j,hz⟩
    unfold r at heq;grind
  exact ⟨t,⟨by intro h;simp [h] at hl';omega,(List.nodup_cons.mp hp.1.2.1).2,
    fun _ _ => trivial,(linkSplit (G := G) (P := [v]) hp.1.2.2.2).2⟩,hl',hv',hy',List.head?_eq_getElem?,hf⟩

theorem replaceOddEndpoint (hm : 3 ≤ m) (hr : rep c G) (hp : longIn G P m)
    {x y v : Fin n} (hv : P.head? = some v) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (ha : ∀ z, alternate P 1 z → adj G x z) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.length = 2*m-2 ∧ v ∉ Q ∧ y ∉ Q ∧
      ∀ i, hostColor c v y i → i ∉ colors c (pathGraph Q) := by
  obtain ⟨T,ht,hl,hv,hy,_,he⟩ := replaceTail hm hr hp hv hx hy hne ha
  exact ⟨T,ht,hl,hv,hy,he⟩

theorem prependReserved (hm : 3 ≤ m) (hr : rep c G) (hp : longIn G P m)
    {x y : Fin n} (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (ha : ∀ z, alternate P 1 z → adj G x z) (hb : ∀ z, alternate P 1 z → adj G y z) :
    HasRainbowCopy c [2*m] := by
  have hl := hp.2
  have hv := List.head?_eq_some_head hp.1.1
  generalize P.head hp.1.1 = v at hv
  have h1 : 1 < P.length := by omega
  have ht := List.getElem?_eq_getElem h1
  generalize P[1] = z at ht
  have hyz := hb z (placeEven hl ht rfl)
  have hvy : v ≠ y := fun eq => hy (eq ▸ List.mem_of_head? hv)
  obtain ⟨e,he⟩ := pairExists hvy
  have hem : e ∈ edgeBetween v y := by simp [he]
  have had : adj (swapIn c G e) v y := ⟨e,hem,Or.inl rfl⟩
  obtain ⟨g,hg,hg'⟩ := hyz
  apply repCopy (exchange hr e)
  apply copyPath (S := allV n)
  by_cases h : c g = c e
  · have hq : pathOn (swapIn c G e) (allV n) P := by
      refine ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,?_⟩
      intro f hf
      have hh := hp.1.2.2.2 f hf
      refine Or.inr ⟨hh,?_⟩
      intro eq
      have hfg := repInject hr.1 hh hg' (eq.trans h.symm)
      subst f
      exact hy (pathEnds hf y (pairEnds hg).1)
    exact ⟨_,pathPrepend hq hv (adjSym had) trivial hy,by rw [List.length_cons];omega⟩
  obtain ⟨T,ht',htl,hv',hy',hh,hc⟩ := replaceTail hm hr hp hv hx hy hne ha
  have hq : pathOn (swapIn c G e) (allV n) T := by
    refine ⟨ht'.1,ht'.2.1,ht'.2.2.1,?_⟩
    intro f hf
    exact Or.inr ⟨ht'.2.2.2 _ hf,fun eq =>
      hc _ ⟨e,hem,rfl⟩ ((memColors _).mpr ⟨f,hf,eq⟩)⟩
  have hnew := pathPrepend hq (hh.trans ht)
    (show adj (swapIn c G e) y z from ⟨g,hg,Or.inr ⟨hg',h⟩⟩) trivial hy'
  exact ⟨_,pathPrepend hnew rfl had trivial (by simp [hvy,hv']),
    by simp only [List.length_cons];omega⟩

-- Lemma 4.2, strict inequality in the host order.
theorem forceD (hm : 3 ≤ m) (hn : 2*m < n) (hd : everyMin c (m-1)) :
    HasRainbowCopy c (D m) := by
  apply Classical.byContradiction
  intro hf
  obtain ⟨G,hr,P,hp,hl⟩ := forceLongPath hm (by omega) hd
  have hlong : longIn G P m := ⟨hp,hl⟩
  obtain ⟨f,hf'⟩ := outsidePair (S := verts P) (by rw [cardList hp.2.1];omega)
  obtain ⟨v,hh⟩ : ∃ v, P.head? = some v := by
    cases P with
    | nil => simp at hl;omega
    | cons v t => exact ⟨_,rfl⟩
  have hne : f.val.1 ≠ f.val.2 := by have := f.property;omega
  have hx := (reservePositions hm hn hr (hd G hr) hlong hf).2 f.val.1 hf'.1
  obtain ⟨Q,hq,hql,hv,hy,hc⟩ := replaceOddEndpoint hm hr hlong hh hf'.1 hf'.2 hne
    (fun z hz => show neighbors G _ z from hx.symm ▸ hz)
  have hne' : v ≠ f.val.2 := fun h => hf'.2 (h ▸ List.mem_of_head? hh)
  obtain ⟨e,he⟩ := pairExists hne'
  have he' := hc (c e) ⟨e,by simp [he],rfl⟩
  apply hf
  apply repCopy (exchange hr e)
  refine ⟨[Q,[v,f.val.2]],⟨by simp [D,hql],?_⟩,?_⟩
  · simp [List.nodup_append,List.nodup_cons,hq.2.1,hne']
    grind
  intro g hg
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hg
  rcases hg with hg|hg
  · exact Or.inr ⟨hq.2.2.2 g hg,fun h => he' ((memColors _).mpr ⟨g,hg,h⟩)⟩
  exact Or.inl (by simpa [pathEdges,he] using hg)

/-- §4.2. Once the host is nonspanning, the one-step bound applies to every
    even forest containing an isolated edge. No matching formula is needed. -/
theorem isolatedStepBound {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n F ≤ antiRamsey (n-1) F + (m-2) := by
  apply arBound.mpr
  intro d ha
  apply Classical.byContradiction
  intro h
  apply ha
  apply rainbowContain (reserveEdge hf hs (by omega) h2)
  apply forceD hm hn
  intro R hr
  have := deletionMin ha R hr
  omega

/-- §4. The excess over the linear construction cannot
    increase with host order, even from a spanning starting host. -/
theorem isolatedPropagation {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) (hm : 3 ≤ m) {j : Nat} (hj : 2*m ≤ j) (hn : j ≤ n) :
    antiRamsey n F + L m j ≤ antiRamsey j F + L m n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k+1
    · subst j;exact Nat.le_refl _
    have ht : 2*m < k+1 := by omega
    have hu := isolatedStepBound hf hs h2 hm ht
    have hl := linearStep hm ht
    simp only [Nat.add_sub_cancel] at hu hl
    have := ih (by omega)
    omega


end
end Papers.arxiv_2612_35802
