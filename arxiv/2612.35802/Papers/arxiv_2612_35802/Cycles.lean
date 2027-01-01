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

public import Papers.arxiv_2612_35802.Appendix
public import Papers.arxiv_2612_35802.RimTools

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- §3.1. Normalize a ≤ b by interchanging the two path orders if necessary. -/
variable {a b : Nat} {c : Coloring n} {G : Graph n} {P : WalkList n}

/-- A putative two-path counterexample at the critical order with one more color than the
linear bound. -/
def critical (c : Coloring n) (a b m : Nat) :=
  2 ≤ a ∧ a ≤ b ∧ a+b = m ∧ 5 ≤ m ∧ n = pairStart m ∧
  UsesColors c = L m n + 1 ∧ avoids c (pair a b)
/-- A cycle on exactly 2m − 2 vertices in the spanning graph. -/
def rim (G : Graph n) (P : WalkList n) (m : Nat) :=
  cycleOn G (allV n) P ∧ P.length = 2*m-2
/-- Every vertex off the list has a neighbor on it. -/
def attached (G : Graph n) (P : WalkList n) :=
  ∀ x, x ∉ P → ∃ y ∈ P, adj G x y
/-- A representative containing a rim to which all outside vertices are adjacent. -/
def attachedRep (c : Coloring n) (m : Nat) :=
  ∃ G P, rep c G ∧ rim G P m ∧ attached G P

theorem noEdgeLower {F : List Nat} (hf : IsEvenLinearForest F) (hs : F.sum = 2*m)
    (hn : 2*m ≤ n) (h2 : 2 ∉ F) : max (C m) (L m n) ≤ antiRamsey n F := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := splitExists hf hs h2
  exact Nat.max_le.mpr ⟨cliqueCLower (by omega) hn hs (fun i hi => by
    have := fourMin hf.2 h2 i hi;omega),linearLower (by omega) hn hs hf.2⟩

theorem pairSub (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) :
    contained (pair a b) [2*m] :=
  (sandwich (by simp [allEven,pair];omega) (m := m) (by simp [pair];omega)).2

-- (1.3), (3.1) and the pre-critical comparison. This uses only the pre-critical range.
theorem initialBounds {F : List Nat} (hf : IsEvenLinearForest F) (hs : F.sum = 2*m)
    (hn : 2*m ≤ n) (h2 : 2 ∉ F) :
    max (C m) (L m n) ≤ antiRamsey n F ∧ antiRamsey n F ≤ max (C m) (L m n+1) := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := splitExists hf hs h2
  refine ⟨noEdgeLower hf hs hn h2,?_⟩
  rw [← yuanEvenPath (by omega) hn]
  exact monotoneAR (sandwich hf.2 hs).2 (by simpa)

theorem pairClique (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hl : n < pairStart m) : antiRamsey n (pair a b) = C m := by
  have hm : 4 ≤ m := by omega
  have hu : L m n < C m := by
    have := crossover hm hn;omega
  have h := initialBounds (F := pair a b) (by simp [IsEvenLinearForest,pair];omega)
    (by simp [pair];omega) hn (by simp [pair];omega)
  omega

theorem criticalDegree (hc : critical c a b m) :
    antiRamsey (n-1) (pair a b) = C m ∧ (∀ v, baseDegree m ≤ lose c v) ∧
    everyMin c (baseDegree m) ∧ ∀ G, rep c G → ¬ hasPath G (allV n) (2*m) := by
  obtain ⟨ha,hb,hs,hm,he,hq,hf⟩ := hc
  have hg := baseGap (m := m) (by omega)
  have hp := pairClique ha (by omega) hs (n := n-1) (by omega) (by omega)
  have h : UsesColors c = C m + baseDegree m := by rw [hq,he,hg.2.1]
  refine ⟨hp,fun v => ?_,fun G hr => ?_,fun G hr hg => ?_⟩
  · have := deletionBound hf v;omega
  · have := deletionMin hf G hr;omega
  exact hf (rainbowContain (pairSub ha (by omega) hs) (repCopy hr (copyPath hg)))

theorem unattachedComponent (hp : rim G P m) (hf : ¬ hasPath G (allV n) (2*m))
    {x : Fin n} (hx : x ∉ P) (hno : ¬ ∃ y ∈ P, adj G x y) :
    ∃ B, component G (allV n) B ∧ B x ∧ apart B (verts P) ∧ minDeg G + 1 ≤ card B := by
  obtain ⟨B,hb,hx'⟩ := componentAt G (S := allV n) (x := x) trivial
  let T : VSet n := fun v => v ∉ P ∧ ¬ ∃ y ∈ P, adj G v y
  have h : inside B T := by
    apply propagate hb.2.1 hx' (show T x from ⟨hx,hno⟩)
    intro i j hi _ _ ha
    have hj : j ∉ P := fun hm => hi.2 ⟨_,hm,ha⟩
    refine ⟨hj,?_⟩
    rintro ⟨z,hz,hz'⟩
    have hh := attachTwice hp.1 hi.1 hj hz ha hz'
    have hl := hp.2
    have := hp.1.1
    rw [show P.length+2 = 2*m by omega] at hh
    exact hf hh
  refine ⟨B,hb,hx',fun v hv => (h _ hv).1,?_⟩
  have hd : card (neighbors G x) < card B :=
    cardStrict (fun v hv => hb.2.2 _ _ hx' trivial hv) hx' (fun ha => adjNe ha rfl)
  have : minDeg G ≤ card (neighbors G x) := minAt G x
  omega

theorem noConsecutive (hc : critical c a b m) (hr : rep c G)
    (hp : rim G P m) (ha : attached G P) :
    ∀ x, x ∉ P → ∀ e, cycleGraph P e → ¬ (adj G x e.val.1 ∧ adj G x e.val.2) := by
  rintro x hx e he ⟨h1,h2⟩
  obtain ⟨Q,hq,hperm⟩ := insertCycle hp.1 hx he h1 h2
  have hm := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  have hl := (baseGap (m := m) (by omega)).1
  have hs := cardOutside (verts Q)
  rw [cardList hq.2.1,← hperm.length_eq,List.length_cons,hp.2] at hs
  obtain ⟨v,hv⟩ := cardPos (S := outside (verts Q)) (by omega)
  obtain ⟨y,hy,ha'⟩ := ha v (fun h => hv (hperm.mem_iff.mp (List.mem_cons_of_mem _ h)))
  obtain ⟨T,ht,he',hh⟩ := cycleStart hq (hperm.mem_iff.mp (List.mem_cons_of_mem _ hy))
  have h := pathPrepend ht hh ha' trivial (fun h => hv (he'.mem_iff.mpr h))
  apply (criticalDegree hc).2.2.2 _ hr
  exact ⟨_,h,by rw [List.length_cons,← he'.length_eq,← hperm.length_eq,List.length_cons,hp.2];omega⟩

theorem twoNeighbors {x z : Fin n} (hd : 2 ≤ deg G x) : ∃ w, adj G x w ∧ w ≠ z := by
  apply Classical.byContradiction
  intro h
  have hs : deg G x ≤ 1 := lenSubset (distinctVertices (neighbors G x)) (r := [z])
    fun w hw => List.mem_singleton.mpr (Classical.byContradiction
      fun hn => h ⟨_,vertexMem.mp hw,hn⟩)
  omega

theorem outsideColors (hc : critical c a b m) (hr : rep c G) (hp : rim G P m)
    (ha : attached G P) (hd : baseDegree m ≤ minDeg G) :
    independent G (outside (verts P)) ∧
    ∀ e, endsIn (outside (verts P)) e → c e ∈ colors c (cycleGraph P) := by
  have ha' := hc.1
  have hb := hc.2.1
  have hs := hc.2.2.1
  have hm := hc.2.2.2.1
  have hf := hc.2.2.2.2.2.2
  have hno (R : Graph n) (hR : rep c R) (hP : cycleOn R (allV n) P)
      (e : Edge n) (he : endsIn (outside (verts P)) e) (heg : R e)
      (z : Fin n) (hz : z ∈ P) (ha : adj R e.val.1 z) : False := by
    have ht := attachTwice hP he.2 he.1 hz (adjSym (edgeAdj heg)) ha
    rw [hp.2,show 2*m-2+2 = 2*m by omega] at ht
    exact hf (rainbowContain (pairSub ha' (by omega) hs) (repCopy hR (copyPath ht)))
  have hi : independent G (outside (verts P)) := by
    intro e he hg
    obtain ⟨z,hz,had⟩ := ha _ he.1
    exact hno G hr hp.1 e he hg z hz had
  refine ⟨hi,?_⟩
  intro e he
  apply Classical.byContradiction
  intro hn
  have hP : cycleOn (swapIn c G e) (allV n) P := by
    refine ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,?_⟩
    intro f h
    exact Or.inr ⟨hp.1.2.2.2 f h,fun eq => hn ((memColors _).mpr ⟨f,h,eq⟩)⟩
  have aux := hno _ (exchange hr e) hP e he (Or.inl rfl)
  obtain ⟨z,hz,f,hf',hg⟩ := ha _ he.1
  by_cases h : c f = c e
  · have hdeg : 2 ≤ deg G e.val.1 := by
      have := minAt G e.val.1
      unfold baseDegree at hd
      split at hd <;> omega
    obtain ⟨w,⟨g,hw,hg'⟩,hnw⟩ := twoNeighbors (z := z) hdeg
    have hmem : w ∈ P := by
      apply Classical.byContradiction
      intro h'
      apply hi g _ hg'
      have := pairVertices hw
      have hx : e.val.1 ∉ P := he.1
      unfold endsIn outside verts
      grind
    apply aux w hmem
    refine ⟨g,hw,Or.inr ⟨hg',?_⟩⟩
    intro eq
    have heq := repInject hr.1 hg' hg (eq.trans h.symm)
    subst g
    have := pairVertices hw
    have := pairVertices hf'
    grind
  exact aux z hz ⟨f,hf',Or.inr ⟨hg,h⟩⟩

-- Cyclic numbering here starts at 0, unlike the path numbering.
/-- The host edge on two distinct outside vertices shares the color of the first rim edge. -/
def markedRim (c : Coloring n) (P : WalkList n) (x y : Fin n) :=
  x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ ∃ u v i, P[0]? = some u ∧ P[1]? = some v ∧
    hostColor c x y i ∧ hostColor c u v i

theorem markCycleFromColor (hp : rim G P m) {x y : Fin n}
    (hx : x ∉ P) (hy : y ∉ P) (hn : x ≠ y) {i : Nat} (hi : hostColor c x y i)
    (hc : i ∈ colors c (cycleGraph P)) :
    ∃ Q, rim G Q m ∧ P.Perm Q ∧ markedRim c Q x y := by
  obtain ⟨e,he,hc'⟩ := (memColors _).mp hc
  obtain ⟨Q,v,u,hq,hperm,hh,hl,he'⟩ := openAtEdge hp.1 he
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have ht : T.head? = some v := by
    have hlen := hp.1.1
    rw [hperm.length_eq,List.length_append,List.length_singleton] at hlen
    cases T with
    | nil => simp at hlen
    | cons w t => exact hh
  have hperm' : P.Perm (u::T) := hperm.trans (List.perm_append_comm (l₂ := [u]))
  have hcy : cycleOn G (allV n) (u::T) := by
    refine ⟨hperm'.length_eq ▸ hp.1.1,hperm'.nodup hp.1.2.1,fun _ _ => trivial,?_⟩
    have hd : adj G u v := ⟨e,he',hp.1.2.2.2 e he⟩
    have h := linkJoin (show linked G [u] by simp [linked,subgraph,pathGraph,onEdges,pathEdges])
      hq.2.2.2 rfl hh hd
    exact h
  refine ⟨u::T,⟨hcy,hperm'.length_eq.symm.trans hp.2⟩,hperm',
    fun h => hx (hperm'.mem_iff.mpr h),fun h => hy (hperm'.mem_iff.mpr h),hn,
    u,v,i,rfl,?_,hi,e,he',hc'⟩
  rw [List.head?_eq_getElem?] at ht
  exact ht

theorem rimHitBound {A : VSet n} (hl : P.length = 2*m-2)
    (ha : 2 ≤ a) (hb : a+2 ≤ m) (hs : spaced A P)
    (hf : ∀ i ∈ [0,1,2*a-2,2*a+1], ∀ v, P[i]? = some v → ¬ A v) :
    hits A P ≤ m-3 := by
  have hi := hf 0 (by simp)
  have hj := hf 1 (by simp)
  have hk := hf (2*a-2) (by simp)
  have ht := hf (2*a+1) (by simp)
  have hx : hits A (P.take 2) = 0 := by
    cases P with
    | nil => rfl
    | cons u t =>
      have hu := hi u rfl
      cases t with
      | nil => simp [hits,hu]
      | cons v t =>
        have hv := hj v rfl
        simp [hits,hu,hv]
  let R := (P.drop 2).take (2*a)
  let T := (P.drop 2).drop (2*a)
  have hr : R.length = 2*a := by
    unfold R;rw [List.length_take,List.length_drop];omega
  have ht' : T.length = 2*m-2-2-2*a := by
    unfold T;rw [List.length_drop,List.length_drop,hl]
  have hR (i : Nat) (h : i < 2*a) : R[i]? = P[2+i]? := by
    unfold R;rw [List.getElem?_take_of_lt h,List.getElem?_drop]
  have hsr : spaced A R := by
    intro i x y h1 h2
    have h := (List.getElem?_eq_some_iff.mp h2).choose
    rw [hr] at h
    rw [hR i (by omega)] at h1
    rw [hR (i+1) h,← Nat.add_assoc] at h2
    exact hs _ _ _ h1 h2
  have hst : spaced A T := by
    intro i x y h1 h2
    unfold T at h1 h2
    rw [List.getElem?_drop,List.getElem?_drop] at h1 h2
    rw [← Nat.add_assoc,← Nat.add_assoc] at h2
    rw [← Nat.add_assoc] at h1
    exact hs _ _ _ h1 h2
  have hlast (v : Fin n) (h : R.getLast? = some v) : ¬ A v := by
    rw [List.getLast?_eq_getElem?,hr,hR _ (by omega),show 2+(2*a-1) = 2*a+1 by omega] at h
    exact ht v h
  have hr' : hits A R < a := by
    obtain ⟨h1,h2⟩ := spacedBound hsr hlast
    apply Classical.byContradiction
    intro h
    have he := h2 (by omega)
    have hv := List.getElem?_eq_getElem (show 2*a-4 < R.length by omega)
    have hv' := (he _ _ hv).mpr (by omega)
    have hR' := (hR (2*a-4) (by omega)).symm.trans hv
    rw [show 2+(2*a-4) = 2*a-2 by omega] at hR'
    exact hk _ hR' hv'
  have hu := List.getElem?_eq_getElem (show 0 < P.length by omega)
  have hu' := (spacedSentinel hst (hi _ hu)).1
  have hsum : hits A P = hits A (P.take 2) + (hits A R + hits A T) := by
    unfold R T
    rw [←hitsAppend,List.take_append_drop,←hitsAppend,List.take_append_drop]
  omega

theorem arcPairCopy {x y z : Fin n} {U V : WalkList n}
    (hp : pathOn G (allV n) P) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (hyx : adj G y x) (hxz : adj G x z) (hperm : P.Perm (U ++ V))
    (hu : linked G U) (hv : linked G V) (hh : U.head? = some z) :
    copyIn G [U.length+2,V.length] := by
  have hx' : x ∉ U ++ V := fun h => hx (hperm.mem_iff.mpr h)
  have hy' : y ∉ U ++ V := fun h => hy (hperm.mem_iff.mpr h)
  have hd := hperm.nodup hp.2.1
  have hu' : pathOn G (allV n) U := by
    refine ⟨?_,(List.nodup_append.mp hd).1,fun _ _ => trivial,hu⟩
    intro h
    simp [h] at hh
  have hux := pathPrepend hu' hh hxz trivial (fun h => hx' (List.mem_append_left _ h))
  have huy := pathPrepend hux rfl hyx trivial (by
    simp only [List.mem_cons]
    exact fun h => h.elim hne.symm (fun h' => hy' (List.mem_append_left _ h')))
  refine ⟨[y::x::U,V],⟨rfl,?_⟩,?_⟩
  · simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,List.nodup_cons]
    exact ⟨fun h => (List.mem_cons.mp h).elim hne.symm hy',hx',hd⟩
  · intro e he
    simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
    exact he.elim (huy.2.2.2 e) (hv e)

theorem forbiddenAttachments (hc : critical c a b m) (hr : rep c G) (hp : rim G P m)
    {x y : Fin n} (hxy : markedRim c P x y) :
    ∀ i ∈ [0,1,2*a-2,2*a+1], ∀ v, P[i]? = some v → ¬ adj G x v := by
  obtain ⟨ha,hab,hs,_,_,_,hav⟩ := hc
  obtain ⟨hx,hy,hne,u,v,j,h0,h1,⟨e,he,ce⟩,⟨f,hf,cf⟩⟩ := hxy
  have hfg := (openCycle hp.1).1.2.2.2 f (indexEdge h0 h1 hf)
  have hform : ∃ T, P = u::v::T := by
    cases P with
    | nil => simp at h0
    | cons w T =>
      cases T with
      | nil => simp at h1
      | cons z T =>
        simp at h0 h1
        exact ⟨T,by rw [h0,h1]⟩
  obtain ⟨T,rfl⟩ := hform
  let R := (v::T) ++ [u]
  obtain ⟨hR,hRh,hRl⟩ := rotateCut (U := [u]) (V := v::T) hp.1
    (x := u) (y := v) rfl rfl
  have hpR : (u::v::T).Perm R := List.perm_append_comm (l₁ := [u])
  have hlen : R.length = 2*m-2 := hpR.length_eq.symm.trans hp.2
  have hnot := endNotAdjacent hR.2.1 (hpR.length_eq ▸ hp.1.1) hRh hRl hf
  let H := swapIn c G e
  have hR' : pathOn H (allV n) R := by
    refine ⟨hR.1,hR.2.1,hR.2.2.1,?_⟩
    intro g hg
    have hgg := hR.2.2.2 g hg
    refine Or.inr ⟨hgg,?_⟩
    intro eq
    have hgf := repInject hr.1 hgg hfg ((eq.trans ce).trans cf.symm)
    exact hnot (hgf ▸ hg)
  have hxR : x ∉ R := fun h => hx (hpR.mem_iff.mpr h)
  have hyR : y ∉ R := fun h => hy (hpR.mem_iff.mpr h)
  have hyx : adj H y x := adjSym ⟨e,he,Or.inl rfl⟩
  intro i hi z hz hxz
  have hxz' : adj H x z := by
    obtain ⟨g,hg,hgg⟩ := hxz
    refine ⟨g,hg,Or.inr ⟨hgg,?_⟩⟩
    intro eq
    have hgf := repInject hr.1 hgg hfg ((eq.trans ce).trans cf.symm)
    subst g
    exact hx (by
      have := (pairEnds hf).2.2 x (pairEnds hg).1
      simp only [List.mem_cons]
      grind)
  have hno (W : WalkList n) (hw : pathOn H (allV n) W) (hw' : R.Perm W)
      (hh : W.head? = some z) : False := by
    have hwx := pathPrepend hw hh hxz' trivial (fun h => hxR (hw'.mem_iff.mpr h))
    have hwy := pathPrepend hwx rfl hyx trivial (fun h =>
      (List.mem_cons.mp h).elim hne.symm (fun h' => hyR (hw'.mem_iff.mpr h')))
    apply hav
    apply rainbowContain (pairSub ha (by omega) hs)
    exact repCopy (exchange hr e) (copyPath ⟨_,hwy,by
      rw [List.length_cons,List.length_cons,← hw'.length_eq,hlen];omega⟩)
  have hpos (hi' : 0 < i) : R[i-1]? = some z := by
    have h := (List.getElem?_eq_some_iff.mp hz).choose
    rw [List.length_cons] at h
    unfold R
    rw [List.getElem?_append_left (by omega)]
    rw [show i = (i-1)+1 by omega,List.getElem?_cons_succ] at hz
    exact hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · have hu : u = z := Option.some.inj hz
    exact hno R.reverse (pathReverse hR') (List.reverse_perm R).symm
      (by rw [List.head?_reverse,← hu];exact hRl)
  · have hv : v = z := Option.some.inj hz
    exact hno R hR' (List.Perm.refl _) (by rw [← hv];exact hRh)
  · let k := 2*a-2
    have hke : k = 2*a-2 := rfl
    have hl : (R.take k).length = k := by rw [List.length_take];omega
    have hperm : R.Perm (R.take k ++ R.drop k) := by rw [List.take_append_drop]
    have hlinks := linkSplit (P := R.take k) (Q := R.drop k) (G := H)
      (by rw [List.take_append_drop];exact hR'.2.2.2)
    have hr' := linkReverse hlinks.1 (List.nodup_append.mp (hperm.nodup hR'.2.1)).1
    have hhead : (R.take k).reverse.head? = some z := by
      rw [List.head?_reverse,List.getLast?_eq_getElem?,hl,List.getElem?_take_of_lt (by omega)]
      exact hpos (by omega)
    have hcopy := arcPairCopy hR' hxR hyR hne hyx hxz'
      (hperm.trans ((List.reverse_perm _).symm.append (List.Perm.refl _)))
      hr' hlinks.2 hhead
    rw [List.length_reverse,hl,List.length_drop,show k+2 = 2*a by omega,
      show R.length-k = 2*b by omega] at hcopy
    exact hav (repCopy (exchange hr e) hcopy)
  · let k := 2*a
    have hke : k = 2*a := rfl
    have hperm : R.Perm (R.take k ++ R.drop k) := by rw [List.take_append_drop]
    have hlinks := linkSplit (P := R.take k) (Q := R.drop k) (G := H)
      (by rw [List.take_append_drop];exact hR'.2.2.2)
    have hhead : (R.drop k).head? = some z := by
      rw [List.head?_drop]
      exact hpos (by omega)
    have hcopy := arcPairCopy hR' hxR hyR hne hyx hxz'
      (hperm.trans List.perm_append_comm) hlinks.2 hlinks.1 hhead
    rw [List.length_drop,List.length_take,show R.length-k+2 = 2*b by omega,
      show min k R.length = 2*a by omega] at hcopy
    exact hav (repCopy (exchange hr e) (permCopy (List.Perm.swap _ _ []) hcopy))

-- Lemma 3.2, lem-cycle-attachments. Last clause quantifies over K_n.
theorem cycleSplitting (hc : critical c a b m) (hr : rep c G)
    (hp : rim G P m) (ha : attached G P) :
    independent G (outside (verts P)) ∧ (∀ x, x ∉ P → deg G x ≤ m-3) ∧
    ∀ e, endsIn (outside (verts P)) e → c e ∈ colors c (cycleGraph P) := by
  obtain ⟨hi,hc'⟩ := outsideColors hc hr hp ha ((criticalDegree hc).2.2.1 G hr)
  refine ⟨hi,?_,hc'⟩
  intro x hx
  have hm := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  have hgap := (baseGap (m := m) (by omega)).1
  obtain ⟨y,hy,hxy⟩ : ∃ y, y ∉ P ∧ x ≠ y := by
    obtain ⟨e,he⟩ := outsidePair (S := verts P) (by rw [cardList hp.1.2.1,hp.2]; omega)
    by_cases h : x = e.val.1
    · refine ⟨e.val.2,he.2,?_⟩
      rw [h]
      exact fun h' => (Nat.ne_of_lt e.property) (congrArg Fin.val h')
    exact ⟨e.val.1,he.1,h⟩
  obtain ⟨e,he⟩ := pairExists hxy
  have hem : e ∈ edgeBetween x y := by simp [he]
  have hco := hc' e (by
    have := pairVertices hem
    unfold endsIn outside verts
    grind)
  obtain ⟨Q,hq,hperm,hmark⟩ := markCycleFromColor hp hx hy hxy ⟨e,hem,rfl⟩ hco
  have ha' : attached G Q := by
    intro z hz
    obtain ⟨w,hw,hzw⟩ := ha z (fun h => hz (hperm.mem_iff.mp h))
    exact ⟨w,hperm.mem_iff.mp hw,hzw⟩
  have hinside : inside (neighbors G x) (verts Q) := by
    rintro z ⟨f,hf,hg⟩
    apply hperm.mem_iff.mp
    apply Classical.byContradiction
    intro hz
    apply hi f _ hg
    have := pairVertices hf
    unfold endsIn outside verts
    grind
  have hsp : spaced (neighbors G x) Q := by
    intro i u v hu hv hxu hxv
    obtain ⟨f,hf,_⟩ := indexAdj (openCycle hq.1).1.2.2.2 hq.1.2.1 hu hv
    have hf' : cycleGraph Q f := pathAppend Q (Q.take 1) f
      (List.mem_append_left _ (indexEdge hu hv hf))
    apply noConsecutive hc hr hq ha' x hmark.1 f hf'
    rcases pairVertices hf with h|h <;> rw [h.1,h.2]
    · exact ⟨hxu,hxv⟩
    · exact ⟨hxv,hxu⟩
  have hba := hc.2.1
  have hab := hc.2.2.1
  have hma := hc.1
  exact Nat.le_trans (countNeighbors hinside) (rimHitBound hq.2 hma (by omega) hsp
    (forbiddenAttachments hc hr hq hmark))

-- Odd m ≥ 11..
-- A single vertex cut suffices for the block bound. In the disconnected case
-- one can delete a third vertex while keeping a disconnected pair.
theorem splitAtVertex (hn : 3 ≤ n) (hd : 2 ≤ minDeg G)
    (hcut : ¬ twoConnected G (allV n)) :
    ∃ z S, component G (without (allV n) z) S ∧ ∃ y, y ≠ z ∧ ¬ S y := by
  have hd' (x : Fin n) : 2 ≤ deg G x := Nat.le_trans hd (minAt G x)
  have hbad : ∃ z, ¬ connected G (without (allV n) z) := by
    apply Classical.byContradiction
    intro h
    have hc (z : Fin n) : connected G (without (allV n) z) :=
      Classical.byContradiction (fun h' => h ⟨z,h'⟩)
    apply hcut
    refine ⟨by rw [cardAll];omega,⟨⟨⟨0,by omega⟩,trivial⟩,?_⟩,fun z _ => hc z⟩
    intro x y _ _
    obtain ⟨z,hxz,hzy⟩ := twoNeighbors (z := y) (hd' x)
    obtain ⟨P,hp,hl,hr⟩ := (hc z).2 x y ⟨trivial,adjNe hxz⟩ ⟨trivial,hzy.symm⟩
    exact ⟨P,pathWiden hp (fun _ _ => trivial),hl,hr⟩
  obtain ⟨z,hz⟩ := hbad
  obtain ⟨x,_,hx⟩ := twoNeighbors (z := z) (hd' z)
  obtain ⟨S,hs,_⟩ := componentAt G (S := without (allV n) z) (x := x) ⟨trivial,hx⟩
  refine ⟨z,S,hs,?_⟩
  apply Classical.byContradiction
  intro h
  have he : without (allV n) z = S := by
    funext y
    exact propext ⟨fun hy => Classical.byContradiction (fun h' => h ⟨y,hy.2,h'⟩),hs.1 y⟩
  apply hz
  rw [he]
  exact hs.2.1

theorem twoCliqueBound {x y : Nat} (hn : m ≤ n) (hm : 1 ≤ m) (hs : x+y = n+1)
    (hx : m-1 ≤ x) (hy : m-1 ≤ y) :
    chooseTwo x + chooseTwo y ≤ chooseTwo (n-m+2) + chooseTwo (m-1) := by
  let i := x-(m-1)
  let j := y-(m-1)
  have h1 := twiceChoose x
  have h2 := twiceChoose y
  have h3 := twiceChoose (n-m+2)
  have h4 := twiceChoose (m-1)
  rw [show x = i+(m-1) by unfold i;omega] at h1 ⊢
  rw [show y = j+(m-1) by unfold j;omega] at h2 ⊢
  rw [show n-m+2 = (i+(m-1))+j by unfold i j;omega] at h3 ⊢
  grind

theorem oddBlockCount (hc : critical c a b m) (ho : m%2 = 1) (hm : 11 ≤ m)
    (hr : rep c G) (hd : m-2 ≤ minDeg G) (hcut : ¬ twoConnected G (allV n)) :
    (∀ B, isBlock G B → card B ≤ n-m+2) ∧
    size G ≤ chooseTwo (n-m+2) + chooseTwo (m-1) := by
  have _ := repSize hr
  have hn := hc.2.2.2.2.1
  unfold pairStart at hn
  obtain ⟨z,S,hs,y,hy,hy'⟩ := splitAtVertex (G := G) (by omega) (by omega) hcut
  obtain ⟨x,hx⟩ := hs.2.1.1
  let U : VSet n := fun v => v = z ∨ S v
  have hU : U = verts (z::vertices S) := by
    funext v;apply propext
    simp [U,verts]
  have hu : card U = card S+1 := by
    have hz : ¬ S z := fun h => (hs.1 z h).2 rfl
    rw [hU,cardList (List.nodup_cons.mpr ⟨by simpa using hz,distinctVertices _⟩)]
    rfl
  have hclosed (i j : Fin n) (hi : S i) (hij : adj G i j) : U j := by
    by_cases h : j = z
    · exact Or.inl h
    exact Or.inr (hs.2.2 _ _ hi ⟨trivial,h⟩ hij)
  have hlow : m-1 ≤ card U := by
    have h := cardStrict (S := neighbors G x) (T := U) (fun i hi => hclosed x i hx hi)
      (x := x) (Or.inr hx) (fun h => adjNe h rfl)
    change deg G x < card U at h
    have := minAt G x
    omega
  have hlow' : m-1 ≤ card (outside S) := by
    have h := cardStrict (S := neighbors G y) (T := outside S)
      (fun i hi hsi => hy' (hs.2.2 i y hsi ⟨trivial,hy⟩ (adjSym hi)))
      (x := y) hy' (fun h => adjNe h rfl)
    change deg G y < card (outside S) at h
    have := minAt G y
    omega
  have hsum := cardOutside S
  constructor
  · intro B hb
    rcases hb with hb|⟨e,_,rfl⟩
    · by_cases hi : ∃ v, B v ∧ S v
      · obtain ⟨v,hv,hvs⟩ := hi
        have hconn : connected G (without B z) := by
          by_cases hz : B z
          · exact hb.2.1.2.2 z hz
          have he : without B z = B := by
            funext w
            exact propext ⟨And.left,fun hw => ⟨hw,fun he => hz (he ▸ hw)⟩⟩
          rw [he];exact hb.2.1.2.1
        have hsub : inside (without B z) S := propagate hconn ⟨hv,(hs.1 _ hvs).2⟩ hvs
          (fun i j hi _ hj => hs.2.2 i j hi ⟨trivial,hj.2⟩)
        have hBU : inside B U := by
          intro i hi
          by_cases hz : i = z
          · exact Or.inl hz
          exact Or.inr (hsub _ ⟨hi,hz⟩)
        have := cardMono hBU
        omega
      have := cardMono (S := B) (T := outside S) (fun v hv h => hi ⟨v,hv,h⟩)
      omega
    have h : card (incident e) ≤ 2 :=
      lenSubset (distinctVertices _) (r := [e.val.1,e.val.2]) (fun i hi => by
        simpa [incident] using vertexMem.mp hi)
    omega
  · refine Nat.le_trans ?_ (twoCliqueBound (by omega) (by omega) (by omega) hlow hlow')
    rw [← cliqueCount,← cliqueCount]
    unfold size
    rw [← List.length_append]
    apply lenSubset (edgeListNodup G)
    intro e he
    have h := edgeAdj ((memEdges _).mp he)
    simp only [List.mem_append,memEdges]
    by_cases h1 : S e.val.1
    · exact Or.inl ⟨Or.inr h1,hclosed _ _ h1 h⟩
    by_cases h2 : S e.val.2
    · exact Or.inl ⟨hclosed _ _ h2 (adjSym h),Or.inr h2⟩
    exact Or.inr ⟨h1,h2⟩

theorem oddCountGap (ho : m%2 = 1) (hm : 11 ≤ m) (he : n = pairStart m) :
    chooseTwo (n-m+2) + chooseTwo (m-1) < L m n + 1 := by
  let t := (m-11)/2
  unfold pairStart at he
  have h := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have ha := twiceChoose (n-m+2)
  have hb := twiceChoose (m-1)
  rw [show n-m+2 = 3*t+18 by omega] at ha ⊢
  rw [show m-1 = 2*t+10 by omega] at hb h ⊢
  rw [show m-2 = 2*t+9 by omega,show n = 5*t+27 by omega] at h
  grind

theorem evenCountGap (he : m%2 = 0) (hm : 8 ≤ m) (hn : n = pairStart m) :
    chooseTwo (3*m/2-1) + 2*chooseTwo (m/2) + n-2 < L m n+1 ∧
    chooseTwo (3*m/2) + chooseTwo m < L m n+1 := by
  let t := (m-8)/2
  unfold pairStart at hn
  have h := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have ha := twiceChoose (3*m/2-1)
  have hb := twiceChoose (m/2)
  have hc := twiceChoose (3*m/2)
  have hd := twiceChoose m
  have he' := twiceChoose (m-1)
  rw [show 3*m/2-1 = 3*t+11 by omega] at ha ⊢
  rw [show 3*m/2 = 3*t+12 by omega] at hc ⊢
  rw [show m/2 = t+4 by omega] at hb ⊢
  rw [show m-1 = 2*t+7 by omega] at he' h
  rw [show m-2 = 2*t+6 by omega] at h
  rw [show m = 2*t+8 by omega] at hd h ⊢
  rw [show n = 5*t+19 by omega] at h ⊢
  grind

theorem largeOddTwoConnected (hc : critical c a b m) (ho : m%2 = 1) (hm : 11 ≤ m)
    (hr : rep c G) : twoConnected G (allV n) := by
  apply Classical.byContradiction
  intro h
  have hd := (criticalDegree hc).2.2.1 G hr
  simp [baseDegree,ho] at hd
  have hle := (oddBlockCount hc ho hm hr (by omega) h).2
  rw [repSize hr,hc.2.2.2.2.2.1] at hle
  exact Nat.not_le_of_gt (oddCountGap ho hm hc.2.2.2.2.1) hle

theorem forceRainbowCycle {k : Nat} (hq : cycleAR n k < UsesColors c) : rainbowCycle c k := by
  apply Classical.byContradiction
  intro h
  have he := Nat.le_refl (cycleAR n k)
  unfold cycleAR maxUpTo at he
  have hb := (scanBound _ _ _ _).mp he
  have hu := hb.2 (UsesColors c) (List.mem_range.mpr (Nat.lt_succ_of_le (colorCap c))) ⟨c,rfl,h⟩
  exact Nat.not_le_of_gt hq hu

theorem cycleRepresentative {k : Nat} (hp : rainbowCycle c k) :
    ∃ G P, rep c G ∧ cycleOn G (allV n) P ∧ P.length = k := by
  obtain ⟨p,hp,he,h⟩ := hp
  obtain ⟨R,hr,hs⟩ := extendRainbow h
  exact ⟨R,p,hr,⟨hp.1,hp.2.1,hp.2.2.1,hs⟩,he⟩

theorem criticalNoPath (hc : critical c a b m) (hr : rep c G) :
    ¬ hasPath G (allV n) (2*m) := by
  intro hp
  exact hc.2.2.2.2.2.2 (rainbowContain (pairSub hc.1 (by have := hc.1;have := hc.2.1;omega)
    hc.2.2.1) (repCopy hr (copyPath hp)))

theorem criticalKopylov (hm : 5 ≤ m) (hn : n = pairStart m) :
    max (h n (2*m-2) 2) (h n (2*m-2) ((2*m-2-1)/2)) ≤ L m n := by
  have hn' := (baseGap (m := m) (by omega)).1
  have hc := (baseGap (m := m) (by omega)).2.2.mpr hm
  rw [← hn] at hc hn'
  have hl := linearIdentity (m := m) (n := n) (by omega) (by omega)
  apply Nat.max_le.mpr
  constructor
  · unfold h
    unfold C at hc
    rw [show 2*m-2 = (2*m-2-2)+1+1 by omega,nextChoose,nextChoose] at hc
    unfold pairStart at hn
    omega
  rw [show (2*m-2-1)/2 = m-2 by omega,h,
    show 2*m-2-(m-2) = m by omega,show n+(m-2)-(2*m-2) = n-m by omega]
  have ht := twiceChoose (m-1)
  have hu := nextChoose (m-1)
  rw [show m-1+1 = m by omega] at hu
  let s := m-2
  let t := n-m
  have hs : m-1 = s+1 := by omega
  rw [hs] at ht hl hu
  have he : (m-2)*n = s*(t+(s+2)) := by
    change s*n = _
    congr 1
    omega
  rw [he] at hl
  rw [hu]
  change chooseTwo (s+1)+(s+1) + s*t ≤ L m n
  grind

theorem connectedCircBound (hm : 3 ≤ m) (hn : 2*m ≤ n) (hg : connected G (allV n))
    (hf : ¬ hasPath G (allV n) (2*m)) : circBelow G (allV n) (2*m-1) := by
  intro p hp
  have hlen : p.length < 2*m := by
    apply Nat.lt_of_not_ge
    intro h
    exact hf (pathLengthDown (openCycle hp).1 (by omega) h)
  apply Nat.lt_of_not_ge
  intro hl
  have hclosed : inside (allV n) (verts p) := by
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (l := p) (by omega)
    apply propagate hg (x := z) trivial hz
    intro i j hi _ _ ha
    apply Classical.byContradiction
    intro hj
    obtain ⟨q,hq,he,hh⟩ := cycleStart hp hi
    have h := pathPrepend hq hh (adjSym ha) trivial (fun h => hj (he.mem_iff.mpr h))
    exact hf ⟨_,h,by rw [List.length_cons,← he.length_eq];omega⟩
  have ht := cardMono hclosed
  rw [cardAll,cardList hp.2.1] at ht
  omega

theorem connectedAttached (hg : connected G (allV n)) (hp : rim G P m)
    (hf : ¬ hasPath G (allV n) (2*m)) : attached G P := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  obtain ⟨B,hb,hx',ha,_⟩ := unattachedComponent hp hf hx hn
  have hs := propagate hg (show allV n x from trivial) hx'
    (fun i j hi _ hj => hb.2.2 i j hi hj)
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := P) (by have := hp.1.1;omega)
  exact ha y (hs y trivial) hy

theorem criticalRimCore (hc : critical c a b m) (hr : rep c G) (ht : twoConnected G (allV n))
    :
    ∃ P, rim G P m ∧ attached G P := by
  have hm := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  have hl := (baseGap (m := m) (by omega)).1
  have hf := criticalNoPath hc hr
  have hbound := connectedCircBound (by omega) (by omega) ht.2.1 hf
  apply Classical.byContradiction
  intro hno
  have hu : circBelow G (allV n) (2*m-2) := by
    intro p hp
    have := hbound p hp
    apply Nat.lt_of_not_ge
    intro hh
    have hR : rim G p m := ⟨hp,by omega⟩
    exact hno ⟨p,hR,connectedAttached ht.2.1 hR hf⟩
  have hk := kopylovCycle ht (by rw [cardAll];omega) (by omega) hu
  have he : induced G (allV n) = G := by
    funext e;simp [induced,endsIn,allV]
  rw [countIn,he,repSize hr,hc.2.2.2.2.2.1,cardAll] at hk
  have := criticalKopylov (by omega) hn
  omega

theorem criticalRim (hc : critical c a b m) (hr : rep c G) (ht : twoConnected G (allV n))
    (hm : (m%2 = 1 ∧ 11 ≤ m) ∨ (m%2 = 0 ∧ 8 ≤ m)) :
    ∃ P, rim G P m ∧ attached G P := by
  have _ := hm
  exact criticalRimCore hc hr ht

-- An edge incident with a large part supplies an orientation absent from the
-- small-part count. We may prescribe that edge in a representative.
theorem oddObstruction (hc : critical c a b m) (ho : m%2 = 1) :
    ¬ attachedRep c m := by
  rintro ⟨G,P,hr,hp,ha⟩
  have hd := (criticalDegree hc).2.2.1 G hr
  simp [baseDegree,ho] at hd
  have hm := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  have hl := (baseGap (m := m) (by omega)).1
  have hs := cardOutside (verts P)
  rw [cardList hp.1.2.1,hp.2] at hs
  obtain ⟨x,hx⟩ := cardPos (S := outside (verts P)) (by omega)
  have := (cycleSplitting hc hr hp ha).2.1 x hx
  have := minAt G x
  omega

theorem liftCycle {k : Nat} (v : Fin n) (hc : rainbowCycle (c ∘ skipEdge v) k) :
    rainbowCycle c k := by
  obtain ⟨P,hp,rfl,hr⟩ := hc
  refine ⟨P.map (skip v),⟨by simpa using hp.1,?_,fun _ _ => trivial,fun _ _ => trivial⟩,
    List.length_map _,?_⟩
  · apply mappedDistinct hp.2.1
    intro x _ y _ he
    have h1 := skipLt v x y
    have h2 := skipLt v y x
    rw [he] at h1 h2
    omega
  have he : pathEdges (P.map (skip v) ++ (P.map (skip v)).take 1) =
      (pathEdges (P ++ P.take 1)).map (skipEdge v) := by
    rw [← liftPath,List.map_append,List.map_take]
  apply rainbowOf
  intro e f he' hf' eq
  unfold cycleGraph pathGraph onEdges at he' hf'
  rw [he,List.mem_map] at he' hf'
  obtain ⟨i,hi,rfl⟩ := he'
  obtain ⟨j,hj,rfl⟩ := hf'
  exact congrArg (skipEdge v) (repInject hr hi hj eq)

theorem pathInPart {k : Nat} {B : VSet n} (hb : component G (allV n) B)
    (hd : k ≤ minDeg G) : hasPath G B (k+1) := by
  obtain ⟨x,hx⟩ := hb.2.1.1
  obtain ⟨Q,hq⟩ := getLongest G hx
  have hh := List.head?_eq_some_head hq.1.1
  generalize Q.head hq.1.1 = y at hh
  have hs : inside (neighbors G y) (verts Q) := by
    intro v hv
    have hi := hb.2.2 _ _ (hq.1.2.2.1 _ (List.mem_of_head? hh)) trivial hv
    apply Classical.byContradiction
    intro hn
    have := hq.2 _ (pathPrepend hq.1 hh (adjSym hv) hi hn)
    simp at this;omega
  have h := cardStrict hs (List.mem_of_head? hh) (fun h => adjNe h rfl)
  rw [cardList hq.1.2.1] at h
  have : k ≤ card (neighbors G y) := Nat.le_trans hd (minAt _ _)
  exact pathLengthDown hq.1 (by omega) (by omega)

theorem fiveMin (hc : critical c a b 5) (hl : ∀ v, UsesColors c - lose c v ≤ 28) :
    everyMin c 4 := by
  obtain ⟨_,_,_,_,he,hq,_⟩ := hc
  have : UsesColors c = 32 := by rw [hq,he];decide
  intro G hr
  apply minLower (by rw [he];decide)
  intro v
  have := hl v
  have := deletionLoss hr v
  omega

-- Even m ≥ 8..
/-- A used host color occurring only on edges incident to v. -/
def disappears (c : Coloring n) (i : Nat) (v : Fin n) :=
  i ∈ colors c (complete n) ∧ ∀ e, c e = i → incident e v

theorem uniqueDisappearance {i : Nat} {x y : Fin n} (hne : x ≠ y)
    (hx : disappears c i x) (hy : disappears c i y) :
    ∀ e, c e = i → e ∈ edgeBetween x y := by
  intro e he
  have ha := hx.2 e he
  have hb := hy.2 e he
  have h := e.property
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | simp [edgeBetween,h,show ¬ e.val.2.val < e.val.1.val by omega]

/-- Count parts of order at most ⌊m/2⌋ − 1. -/
def smallParts (P : Parts n) (m : Nat) :=
  (P.filter fun S => decide (card S ≤ m/2-1)).length

theorem groupExpansion {α β : Type} {I : List α} {k : Nat} (hd : I.Nodup)
    (f : α → List β) (hs : ∀ a ∈ I, (f a).Nodup)
    (hdiff : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ x ∈ f a, x ∉ f b)
    (hl : ∀ a ∈ I, k ≤ (f a).length) :
    (I.flatMap f).Nodup ∧ k*I.length ≤ (I.flatMap f).length := by
  induction I with
  | nil => simp
  | cons a I ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
    have hin : ∀ b ∈ I, b ∈ a::I := fun b h => List.mem_cons_of_mem _ h
    obtain ⟨hn,hk⟩ := ih hd (fun b h => hs b (hin b h))
      (fun b h c h' => hdiff b (hin b h) c (hin c h')) (fun b h => hl b (hin b h))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have hm : a ∈ a::I := by simp
    refine ⟨List.nodup_append.mpr ⟨hs a hm,hn,?_⟩,by have := hl a hm; omega⟩
    rintro x hx y hy rfl
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    exact hdiff a hm b (hin _ hb) (by intro he; subst b; contradiction) x hx hy

-- Direct each representative edge leaving a small part away from its endpoint in that
-- part. The minimum degree holds in every representative, by the deletion bound.
/-- Ordered pairs from x to its neighbors outside S. -/
def groupFans (G : Graph n) (S : VSet n) (x : Fin n) :=
  (vertices (fun y => adj G x y ∧ ¬ S y)).map fun y => (x,y)

/-- Ordered edges directed from S into its complement. -/
def groupArcs (G : Graph n) (S : VSet n) :=
  (vertices S).flatMap (groupFans G S)

theorem groupArcMem {S : VSet n} {p : Fin n × Fin n} (h : p ∈ groupArcs G S) :
    S p.1 ∧ adj G p.1 p.2 ∧ ¬ S p.2 := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hw,rfl⟩ := List.mem_map.mp hy
  rw [vertexMem] at hx hw
  exact ⟨hx,hw⟩

theorem groupArcBound {S : VSet n} (hs : ∃ x, S x)
    (hl : card S ≤ m/2-1) (hd : m/2-1 ≤ minDeg G) :
    (groupArcs G S).Nodup ∧ m/2-1 ≤ (groupArcs G S).length := by
  have hfan (x : Fin n) (hx : x ∈ vertices S) : m/2-card S ≤ (groupFans G S x).length := by
    let A : VSet n := fun y => adj G x y ∧ ¬ S y
    have h := lenSubset (distinctVertices (neighbors G x))
      (r := vertices (without S x) ++ vertices A) (by
        intro y hy
        have hy' : adj G x y := vertexMem.mp hy
        by_cases hS : S y
        · exact List.mem_append.mpr (.inl (vertexMem.mpr ⟨hS,fun h => adjNe hy' h.symm⟩))
        exact List.mem_append.mpr (.inr (vertexMem.mpr ⟨hy',hS⟩)))
    rw [List.length_append] at h
    change deg G x ≤ card (without S x) + card A at h
    have hw : card (without S x) < card S :=
      cardStrict (fun _ h => h.1) (vertexMem.mp hx) (fun h => h.2 rfl)
    have := minAt G x
    rw [groupFans,List.length_map]
    change m/2-card S ≤ card A
    omega
  have hd' (x : Fin n) (_ : x ∈ vertices S) : (groupFans G S x).Nodup :=
    mappedDistinct (distinctVertices _) (fun _ _ _ _ he => (Prod.mk.inj he).2)
  have hsep (x : Fin n) (_ : x ∈ vertices S) (y : Fin n) (_ : y ∈ vertices S) (hne : x ≠ y)
      (p : Fin n × Fin n) (hp : p ∈ groupFans G S x) (hp' : p ∈ groupFans G S y) : False := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,_,he⟩ := List.mem_map.mp hp'
    exact hne (Prod.mk.inj he).1.symm
  obtain ⟨hf,hk⟩ := groupExpansion (distinctVertices S) (groupFans G S) hd' hsep hfan
  change (m/2-card S)*card S ≤ (groupArcs G S).length at hk
  obtain ⟨x,hx⟩ := hs
  have hp : 1 ≤ card S := List.length_pos_of_mem (vertexMem.mpr hx)
  have hu := Nat.mul_le_mul_right (card S-1) (show 1 ≤ m/2-card S by omega)
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at hu
  have hv := Nat.mul_le_mul_left (m/2-card S) hp
  rw [Nat.mul_one] at hv
  exact ⟨hf,by omega⟩

theorem groupCrossBoundCore {T : Parts n} (hr : rep c G) (ht : partition T)
    (hd : m/2-1 ≤ minDeg G) : (m/2-1)*smallParts T m ≤ 2*crossCount c T ∧
    (∀ (D : VSet n) (u v : Fin n), D ∈ T → m/2-1 < card D → D u → ¬D v →
      adj G u v → (m/2-1)*smallParts T m < 2*crossCount c T) := by
  let A := T.filter fun S => decide (card S ≤ m/2-1)
  have hA : A.Nodup := ht.1.sublist List.filter_sublist
  have hmem (S : VSet n) (h : S ∈ A) : S ∈ T ∧ card S ≤ m/2-1 := by simpa [A] using h
  have ha (S : VSet n) (h : S ∈ A) :=
    groupArcBound (ht.2.1 S (hmem S h).1) (hmem S h).2 hd
  have hsep (S : VSet n) (hS : S ∈ A) (R : VSet n) (hR : R ∈ A) (hne : S ≠ R)
      (p : Fin n × Fin n) (hp : p ∈ groupArcs G S) (hp' : p ∈ groupArcs G R) : False :=
    ht.2.2.2 S (hmem S hS).1 R (hmem R hR).1 hne _ (groupArcMem hp).1 (groupArcMem hp').1
  obtain ⟨hn,hk⟩ := groupExpansion hA (groupArcs G) (fun _ h => (ha _ h).1) hsep
    (fun _ h => (ha _ h).2)
  let E : Graph n := fun e => G e ∧ crossing T e
  have hE : ((edges E).map c).Nodup := by
    apply mappedDistinct (edgeListNodup _)
    exact fun _ h _ h' => repInject hr.1 ((memEdges _).mp h).1 ((memEdges _).mp h').1
  have he := lenSubset hE (r := colors c (crossing T)) (by
    intro i hi
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hi
    exact (memColors _).mpr ⟨e,((memEdges _).mp h).2,rfl⟩)
  let L := (edges E).map (fun e => e.val) ++ (edges E).map (fun e => (e.val.2,e.val.1))
  have hdir (S : VSet n) (hs : S ∈ T) (x y : Fin n)
      (hx : S x) (hy : ¬S y) (h : adj G x y) : (x,y) ∈ L := by
    obtain ⟨e,he,hg⟩ := h
    have hv := pairVertices he
    have hc : crossing T e := by
      rintro ⟨B,hB,h1,h2⟩
      have : B x ∧ B y := by grind
      by_cases hh : B = S
      · subst B; exact hy this.2
      exact ht.2.2.2 B hB S hs hh _ this.1 hx
    have hme : e ∈ edges E := (memEdges _).mpr ⟨hg,hc⟩
    apply List.mem_append.mpr
    rcases hv with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl (List.mem_map.mpr ⟨e,hme,Prod.ext h1 h2⟩)
    exact Or.inr (List.mem_map.mpr ⟨e,hme,Prod.ext h2 h1⟩)
  have hi (p) (hp : p ∈ A.flatMap (groupArcs G)) : p ∈ L := by
    obtain ⟨S,hS,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨hx,ha,hy⟩ := groupArcMem h
    exact hdir S (hmem _ hS).1 p.1 p.2 hx hy ha
  rw [List.length_map] at he
  have hL : L.length ≤ 2*crossCount c T := by
    unfold L crossCount
    rw [List.length_append,List.length_map,List.length_map]
    omega
  constructor
  · exact Nat.le_trans hk (Nat.le_trans (lenSubset hn hi) hL)
  intro D u v hD hd' hu hv h
  have hno : (u,v) ∉ A.flatMap (groupArcs G) := by
    intro h'
    obtain ⟨S,hS,hs⟩ := List.mem_flatMap.mp h'
    have hne : S ≠ D := fun he => Nat.not_le_of_lt hd' (he ▸ (hmem S hS).2)
    exact ht.2.2.2 S (hmem S hS).1 D hD hne u (groupArcMem hs).1 hu
  have hl := lenSubset (List.nodup_cons.mpr ⟨hno,hn⟩) (r := L) (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hdir D hD u v hu hv h
    exact hi p hp)
  rw [List.length_cons] at hl
  change (m/2-1)*A.length < 2*crossCount c T
  omega

theorem groupCrossBound {T : Parts n} (hr : rep c G) (ht : partition T)
    (hd : m/2-1 ≤ minDeg G) : (m/2-1)*smallParts T m ≤ 2*crossCount c T :=
  (groupCrossBoundCore hr ht hd).1

theorem partitionCrossPos {T : Parts n} (c : Coloring n) (ht : partition T) (h : 2 ≤ T.length) :
    1 ≤ crossCount c T := by
  match T with
  | [] | [_] => simp at h
  | S::R::L =>
    have hs : S ∈ S::R::L := by simp
    have hr : R ∈ S::R::L := by simp
    have hne : S ≠ R := by have := (List.nodup_cons.mp ht.1).1; simp at this; exact this.1
    obtain ⟨x,hx⟩ := ht.2.1 S hs
    obtain ⟨y,hy⟩ := ht.2.1 R hr
    have hd := ht.2.2.2 S hs R hr hne
    obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (by intro h; subst y; exact hd _ hx hy)
    have hc : crossing (S::R::L) e := by
      rintro ⟨B,hB,h1,h2⟩
      have hh := pairVertices (e := e) (x := x) (y := y) (by simp [he])
      have : B x ∧ B y := by grind
      by_cases hb : B = S
      · subst B; exact hd _ this.2 hy
      exact ht.2.2.2 B hB S hs hb _ this.1 hx
    exact List.length_pos_of_mem ((memColors (c e)).mpr ⟨e,hc,rfl⟩)

theorem disappearingIncidences (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    {T : Parts n} (ht : partition T) (hb : crossCount c T + 2 ≤ T.length) :
    (m/2-1)*smallParts T m ≤ 2*(T.length-2) ∧ smallParts T m + 3 ≤ T.length := by
  obtain ⟨R,hr,_⟩ := extendRainbow (c := c) (G := fun _ => False) (rainbowOf (by simp))
  have hd := (criticalDegree hc).2.2.1 R hr
  simp [baseDegree,he] at hd
  have h := groupCrossBound hr ht (m := m) (by omega)
  have hp := partitionCrossPos c ht (by omega)
  have hl := Nat.mul_le_mul_right (smallParts T m) (show 3 ≤ m/2-1 by omega)
  omega

theorem threeLargePartsCore {T : Parts n} (hm : 2 ≤ m) (ht : partition T)
    (hl : smallParts T m + 3 ≤ T.length) :
    ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ m/2 ≤ card A ∧ m/2 ≤ card B ∧
      m/2 ≤ card (outside (unionV A B)) := by
  let large := fun S : VSet n => decide (m/2 ≤ card S)
  have hsum (L : Parts n) : smallParts L m + (L.filter large).length = L.length := by
    unfold smallParts
    induction L with
    | nil => rfl
    | cons S L ih =>
      by_cases h : m/2 ≤ card S
      · have hl : ¬ card S ≤ m/2-1 := by omega
        simp [large,h,hl] at ih ⊢
        omega
      have hl : card S ≤ m/2-1 := by omega
      simp [large,h,hl] at ih ⊢
      omega
  have hn : (T.filter large).Nodup := ht.1.sublist List.filter_sublist
  have hlen : 3 ≤ (T.filter large).length := by have := hsum T; omega
  have hmem : ∀ S ∈ T.filter large, S ∈ T ∧ m/2 ≤ card S := by simp [large]
  generalize T.filter large = I at hn hlen hmem
  match I with
  | [] | [_] | [_,_] => simp at hlen
  | A::B::D::L =>
    obtain ⟨ha,ha'⟩ := hmem A (by simp)
    obtain ⟨hb,hb'⟩ := hmem B (by simp)
    obtain ⟨hd,hd'⟩ := hmem D (by simp)
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    refine ⟨A,ha,B,hb,hn.1.1,ha',hb',Nat.le_trans hd' (cardMono ?_)⟩
    rintro x hx (h|h)
    · exact ht.2.2.2 A ha D hd hn.1.2.1 _ h hx
    exact ht.2.2.2 B hb D hd hn.2.1.1 _ h hx

theorem threeLargeParts {T : Parts n} (hm : 8 ≤ m) (ht : partition T)
    (hl : smallParts T m + 3 ≤ T.length) :
    ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ m/2 ≤ card A ∧ m/2 ≤ card B ∧
      m/2 ≤ card (outside (unionV A B)) :=
  threeLargePartsCore (by omega) ht hl

theorem groupCardSum {A B : VSet n} (hd : apart A B) :
    card A + card B + card (outside (unionV A B)) = n := by
  have hlo := disjointCard hd (B := unionV A B) (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have hhi : card (unionV A B) ≤ card A + card B := by
    have := lenSubset (distinctVertices (unionV A B)) (r := vertices A ++ vertices B)
      (by intro x hx; simpa [unionV] using hx)
    rw [List.length_append] at this
    exact this
  have := cardOutside (unionV A B)
  omega

theorem groupConvex {l i j k : Nat} (hi : l ≤ i) (hj : l ≤ j) (hk : l ≤ k) :
    chooseTwo i + chooseTwo j + chooseTwo k ≤ chooseTwo (i+j+k-2*l) + 2*chooseTwo l := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show l+x+(l+y)+(l+z)-2*l = l+x+y+z by omega]
  have := twiceChoose (l+x)
  have := twiceChoose (l+y)
  have := twiceChoose (l+z)
  have := twiceChoose (l+x+y+z)
  have := twiceChoose l
  have h : chooseTwo (l+x+y+z) + 2*chooseTwo l =
      chooseTwo (l+x) + chooseTwo (l+y) + chooseTwo (l+z) + x*y + x*z + y*z := by grind
  omega

theorem groupPalette {T : Parts n} {A B : VSet n} (c : Coloring n)
    (ht : partition T) (ha : A ∈ T) (hb : B ∈ T) :
    UsesColors c ≤ chooseTwo (card A) + chooseTwo (card B) +
      chooseTwo (card (outside (unionV A B))) + crossCount c T := by
  let D := outside (unionV A B)
  let L := (edges (endsIn A)).map c ++ (edges (endsIn B)).map c ++
    (edges (endsIn D)).map c ++ colors c (crossing T)
  have h := lenSubset (show (colors c (complete n)).Nodup from distinctErase _) (r := L) (by
    intro i hi
    obtain ⟨e,_,rfl⟩ := (memColors _).mp hi
    simp only [L,List.mem_append]
    by_cases hc : crossing T e
    · exact .inr ((memColors _).mpr ⟨_,hc,rfl⟩)
    unfold crossing at hc
    obtain ⟨S,hs,hx,hy⟩ := Classical.byContradiction hc
    by_cases hA : S = A
    · subst S
      exact .inl (.inl (.inl (List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨hx,hy⟩,rfl⟩)))
    by_cases hB : S = B
    · subst S
      exact .inl (.inl (.inr (List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨hx,hy⟩,rfl⟩)))
    have hh : inside S D := by
      rintro x hx (h|h)
      · exact ht.2.2.2 S hs A ha hA _ hx h
      exact ht.2.2.2 S hs B hb hB _ hx h
    exact .inl (.inr (List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨hh _ hx,hh _ hy⟩,rfl⟩)))
  simp only [L,List.length_append,List.length_map,paletteSize] at h
  rw [← cliqueCount,← cliqueCount,← cliqueCount]
  exact h

theorem threeGroupsBound (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    {T : Parts n} (ht : partition T) (hb : crossCount c T + 2 ≤ T.length)
    (hl : smallParts T m + 3 ≤ T.length) :
    UsesColors c ≤ chooseTwo (3*m/2-1) + 2*chooseTwo (m/2) + n-2 := by
  obtain ⟨A,hA,B,hB,hne,h1,h2,h3⟩ := threeLargeParts hm ht hl
  have hn := hc.2.2.2.2.1
  unfold pairStart at hn
  have hs := groupCardSum (ht.2.2.2 A hA B hB hne)
  have hu := groupConvex h1 h2 h3
  rw [hs,show n-2*(m/2) = 3*m/2-1 by omega] at hu
  have := groupPalette c ht hA hB
  have := partitionSize ht (by omega)
  omega

theorem evenConnected (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m) :
    connectedRep c := by
  apply Classical.byContradiction
  intro h
  have hn := hc.2.2.2.2.1
  obtain ⟨T,R,hr,_,hf,_⟩ := badPartition (by unfold pairStart at hn;omega) h
  have hs := (disappearingIncidences hc he hm hr.1 hf).2
  have hu := threeGroupsBound hc he hm hr.1 hf hs
  rw [hc.2.2.2.2.2.1] at hu
  exact Nat.not_le_of_gt (evenCountGap he hm hn).1 hu

-- A cycle avoids at least one component of the graph with a cut vertex removed.
theorem sideOffCycle (hg : connected G (allV n))
    (hcut : ¬ twoConnected G (allV n)) (hp : cycleOn G (allV n) P) :
    ∃ (v : Fin n) (B : VSet n), component G (without (allV n) v) B ∧ apart B (verts P) := by
  have ht := cycleVertexTwoConnected hp
  have hn : 3 ≤ card (allV n) := Nat.le_trans ht.1 (cardMono (fun _ _ => trivial))
  obtain ⟨v,hv⟩ : ∃ v, ¬ connected G (without (allV n) v) := by
    exact Classical.byContradiction fun h => hcut ⟨hn,hg,fun x _ =>
      Classical.byContradiction fun hx => h ⟨x,hx⟩⟩
  let S := without (allV n) v
  have hr : connected G (without (verts P) v) := by
    by_cases h : v ∈ P
    · exact ht.2.2 _ h
    have he : without (verts P) v = verts P := by
      funext y
      apply propext
      exact ⟨fun h => h.1,fun hy => ⟨hy,by intro he; subst y; contradiction⟩⟩
    rw [he]
    exact ht.2.1
  obtain ⟨x,hx,hx'⟩ := hr.1
  obtain ⟨C,hC,hcx⟩ := componentAt G (S := S) (x := x) ⟨trivial,hx'⟩
  have hi : inside (without (verts P) v) C :=
    propagate hr ⟨hx,hx'⟩ hcx (fun i j h _ hj => hC.2.2 _ _ h ⟨trivial,hj.2⟩)
  obtain ⟨y,hy,hy'⟩ : ∃ y, S y ∧ ¬ C y := by
    apply Classical.byContradiction
    intro h
    have he : S = C := by
      funext z
      apply propext
      exact ⟨fun hz => Classical.byContradiction fun h' => h ⟨z,hz,h'⟩,hC.1 z⟩
    apply hv
    change connected G S
    rw [he]
    exact hC.2.1
  obtain ⟨B,hB,hby⟩ := componentAt G hy
  refine ⟨v,B,hB,?_⟩
  intro z hz hz'
  have : C z := hi z ⟨hz',(hB.1 z hz).2⟩
  exact hy' (propagate hB.2.1 hz this
    (fun i j h _ hj => hC.2.2 _ _ h (hB.1 _ hj)) _ hby)

theorem cutSideEdge {v : Fin n} {B : VSet n} (hg : connected G (allV n))
    (hb : component G (without (allV n) v) B) : ∃ x, B x ∧ adj G x v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx⟩ := hb.2.1.1
  have hi : inside (allV n) B := by
    apply propagate hg (x := x) trivial hx
    intro i j hi _ _ ha
    exact hb.2.2 _ _ hi ⟨trivial,by intro he; subst j; exact h ⟨i,hi,ha⟩⟩ ha
  exact (hb.1 _ (hi v trivial)).2 rfl

-- Reach the cycle from the cut vertex, then traverse the whole cycle.
-- Truncating the prefix whenever the next vertex is already there preserves simplicity.
theorem cutTail {v : Fin n} {B : VSet n} (hg : connected G (allV n))
    (hb : component G (without (allV n) v) B) (hp : cycleOn G (allV n) P)
    (hd : apart B (verts P)) :
    ∃ Q, pathOn G (outside B) Q ∧ Q.head? = some v ∧ P.length ≤ Q.length := by
  let T : VSet n := fun x => ∃ U R : WalkList n, P.Perm R ∧
    pathOn G (outside B) (U ++ R) ∧ (U ++ R).head? = some x
  have ht (x : Fin n) (hx : x ∈ P) : T x := by
    obtain ⟨Q,hq,he,hh⟩ := cycleStart hp hx
    exact ⟨[],Q,he,⟨hq.1,hq.2.1,fun i hi hi' => hd _ hi' (he.mem_iff.mpr hi),hq.2.2.2⟩,hh⟩
  have hv : T v := by
    apply Classical.byContradiction
    intro h
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l := P) (by have := hp.1; omega)
    apply h
    suffices inside (allV n) T from this _ trivial
    apply propagate hg (x := x) trivial (ht x hx)
    intro i j hi _ _ ha
    have hne : i ≠ v := by intro he; subst i; contradiction
    obtain ⟨U,R,he,hr,hh⟩ := hi
    have hj : outside B j := by
      intro hbj
      exact hr.2.2.1 _ (List.mem_of_head? hh) (hb.2.2 _ _ hbj ⟨trivial,hne⟩ (adjSym ha))
    by_cases hm : j ∈ U ++ R
    · rcases List.mem_append.mp hm with hu|hu
      · obtain ⟨W,Z,rfl⟩ := List.mem_iff_append.mp hu
        rw [List.append_assoc] at hr
        refine ⟨j::Z,R,he,⟨by simp,(List.nodup_append.mp hr.2.1).2.1,?_,
          (linkSplit (G := G) (P := W) hr.2.2.2).2⟩,rfl⟩
        exact fun y hy => hr.2.2.1 _ (List.mem_append.mpr (.inr hy))
      exact ht _ (he.mem_iff.mpr hu)
    exact ⟨j::U,R,he,pathPrepend hr hh (adjSym ha) hj hm,rfl⟩
  obtain ⟨U,R,he,hr,hh⟩ := hv
  exact ⟨_,hr,hh,by rw [List.length_append,he.length_eq];omega⟩

theorem cutPathLength {v : Fin n} {B : VSet n} {Q : WalkList n}
    (hg : connected G (allV n)) (hb : component G (without (allV n) v) B)
    (hq : pathOn G (outside B) Q) (hh : Q.head? = some v) :
    ∃ R, pathOn G (allV n) R ∧ minDeg G + Q.length ≤ R.length := by
  let p : Nat → Prop := fun k => ∃ U : WalkList n,
    inside (verts U) B ∧ pathOn G (allV n) (U ++ Q) ∧ U.length = k
  have hex : p 1 := by
    obtain ⟨x,hx,ha⟩ := cutSideEdge hg hb
    refine ⟨[x],fun y hy => (List.mem_singleton.mp hy).symm ▸ hx,?_,rfl⟩
    exact pathPrepend (pathWiden hq (fun _ _ => trivial)) hh ha trivial
      (fun h => hq.2.2.1 _ h hx)
  have hle (k : Nat) (hk : p k) : k ≤ n := by
    obtain ⟨U,_,hu,rfl⟩ := hk
    rw [← cardList (List.nodup_append.mp hu.2.1).1]
    exact cardLe _
  obtain ⟨k,⟨U,hU,hu,rfl⟩,hmax⟩ := attain p n ⟨1,hex⟩ hle
  have hn : U ≠ [] := by
    have := hmax 1 hex
    intro he
    rw [he,List.length_nil] at this
    omega
  have hx := List.head?_eq_some_head hn
  generalize U.head hn = x at hx
  have hx' : B x := hU _ (List.mem_of_head? hx)
  have hs : inside (neighbors G x) (verts (U ++ [v])) := by
    intro y hy
    by_cases h : y = v
    · subst y; simp [verts]
    have hy' := hb.2.2 _ _ hx' ⟨trivial,h⟩ hy
    apply Classical.byContradiction
    intro hno
    have hne : y ∉ U ++ Q := by
      intro he
      rcases List.mem_append.mp he with h|h
      · exact hno (List.mem_append.mpr (.inl h))
      exact hq.2.2.1 _ h hy'
    have hi : inside (verts (y::U)) B := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact hy'
      exact hU i h
    have he : (U ++ Q).head? = some x := by rw [List.head?_append,hx];rfl
    have := hmax (y::U).length ⟨y::U,hi,pathPrepend hu he (adjSym hy) trivial hne,rfl⟩
    simp at this;omega
  have hd : (U ++ [v]).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp hu.2.1).1,by simp,?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact (hb.1 _ (hU i hi)).2
  have hbnd : deg G x < card (verts (U ++ [v])) :=
    cardStrict hs (List.mem_append.mpr (.inl (List.mem_of_head? hx))) (fun h => adjNe h rfl)
  rw [cardList hd,List.length_append,List.length_singleton] at hbnd
  exact ⟨_,hu,by have := minAt G x; rw [List.length_append]; omega⟩

theorem cutCircumference (hg : connected G (allV n))
    (hcut : ¬ twoConnected G (allV n)) (hp : cycleOn G (allV n) P)
    (hn : ¬ hasPath G (allV n) (2*m)) (hm : 1 ≤ m) :
    minDeg G + P.length < 2*m := by
  obtain ⟨v,B,hb,hd⟩ := sideOffCycle hg hcut hp
  obtain ⟨Q,hq,hh,hl⟩ := cutTail hg hb hp hd
  obtain ⟨R,hr,hR⟩ := cutPathLength hg hb hq hh
  apply Nat.lt_of_not_ge
  intro h
  exact hn (pathLengthDown hr (by omega) (by omega))

theorem evenCut (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m)
    (hr : rep c G) (hg : connected G (allV n)) (hcut : ¬ twoConnected G (allV n)) :
    circBelow G (allV n) (3*m/2+1) ∧ size G ≤ chooseTwo (3*m/2) + chooseTwo m := by
  have hd := (criticalDegree hc).2.2.1 G hr
  simp [baseDegree,he] at hd
  have hl : circBelow G (allV n) (3*m/2+1) := by
    intro P hp
    have := cutCircumference hg hcut hp (criticalNoPath hc hr) (by omega)
    omega
  refine ⟨hl,?_⟩
  have hn := hc.2.2.2.2.1
  unfold pairStart at hn
  have hw := woodall (q := 1) (r := m-1) (by omega) (by rw [cardAll]; omega) (by omega) hl
  have hall : induced G (allV n) = G := by funext e; simp [induced,endsIn,allV]
  rw [countIn,hall,Nat.one_mul,Nat.add_sub_cancel,show m-1+1 = m by omega] at hw
  exact hw

theorem smallCriticalGroups {T : Parts n} {d : Nat} (hD : 2 ≤ d)
    (he : everyMin c d) (ht : partition T) (hb : crossCount c T + 2 ≤ T.length) :
    smallParts T (2*(d+1)) + 3 ≤ T.length := by
  let s := 2*(d+1)
  have hs : s/2-1 = d := by unfold s;omega
  obtain ⟨R,hr,_⟩ := extendRainbow (c := c) (G := fun _ => False) (rainbowOf (by simp))
  have hu := groupCrossBound (m := s) hr ht (by rw [hs];exact he R hr)
  rw [hs] at hu
  have hmul := Nat.mul_le_mul_right (smallParts T s) hD
  have hx : ∃ D ∈ T, d < card D := by
    apply Classical.byContradiction
    intro h
    have h' : smallParts T s = T.length := by
      unfold smallParts
      rw [List.filter_eq_self.mpr]
      intro S hS
      exact decide_eq_true (by rw [hs];exact Nat.le_of_not_gt (fun hh => h ⟨S,hS,hh⟩))
    omega
  obtain ⟨D,hD',hd⟩ := hx
  obtain ⟨x,hx⟩ := ht.2.1 D hD'
  have hy : ∃ y, ¬D y := by
    have h : ∃ B ∈ T, B ≠ D := by
      apply Classical.byContradiction
      intro h
      have hle : T.length ≤ 1 := lenSubset ht.1 (r := [D]) (by
        intro S hS
        exact List.mem_singleton.mpr (Classical.byContradiction (fun h' => h ⟨_,hS,h'⟩)))
      omega
    obtain ⟨B,hB,hne⟩ := h
    obtain ⟨y,hy⟩ := ht.2.1 B hB
    exact ⟨y,ht.2.2.2 B hB D hD' hne _ hy⟩
  obtain ⟨y,hy⟩ := hy
  obtain ⟨e,he'⟩ := pairExists (show x ≠ y from fun h => hy (h ▸ hx))
  have hr' := exchange hr e
  have hh := (groupCrossBoundCore (m := s) hr' ht (by rw [hs];exact he _ hr')).2
    D x y hD' (by omega) hx hy ⟨e,by simp [he'],.inl rfl⟩
  rw [hs] at hh
  change smallParts T s + 3 ≤ T.length
  omega

theorem smallCriticalConnected (hc : critical c a b m)
    (hm : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9) : connectedRep c := by
  apply Classical.byContradiction
  intro h
  have hn := hc.2.2.2.2.1
  have hv := hc.2.2.2.2.2.1
  have hN : 2 ≤ n := by unfold pairStart at hn;omega
  have hd := (criticalDegree hc).2.2.1
  have hD : 2 ≤ baseDegree m := by rcases hm with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨T,R,hr,_,hb,_⟩ := badPartition hN h
  have hs := smallCriticalGroups hD hd hr.1 hb
  obtain ⟨A,hA,B,hB,hne,h1,h2,h3⟩ := threeLargePartsCore (by omega) hr.1 hs
  have hsum := groupCardSum (hr.1.2.2.2 A hA B hB hne)
  have hconv := groupConvex h1 h2 h3
  rw [hsum] at hconv
  have hp := groupPalette c hr.1 hA hB
  have ht := partitionSize hr.1 (by omega)
  rw [hv] at hp
  have hgap : chooseTwo (n-2*(2*(baseDegree m+1)/2)) +
      2*chooseTwo (2*(baseDegree m+1)/2) + (n-2) < L m n+1 := by
    rw [hn]
    rcases hm with rfl|rfl|rfl|rfl <;> decide
  omega

theorem smallOddAttached (hc : critical c a b m)
    (hm : m = 5 ∨ m = 7 ∨ m = 9) : attachedRep c m := by
  obtain ⟨R,hr,hg⟩ := smallCriticalConnected hc (by omega)
  have hn := hc.2.2.2.2.1
  have ht : twoConnected R (allV n) := by
    apply Classical.byContradiction
    intro h
    have hd := (criticalDegree hc).2.2.1 R hr
    have hdeg : m-2 ≤ minDeg R := by
      rw [baseDegree,ite_eq_left (by omega)] at hd
      exact hd
    have hl : circBelow R (allV n) (m+2) := by
      intro P hp
      have := cutCircumference hg h hp (criticalNoPath hc hr) (by omega)
      omega
    have hw := woodall (q := 2) (r := (m-3)/2) (by omega)
      (by rw [cardAll,hn];rcases hm with rfl|rfl|rfl <;> decide) (by omega) hl
    rw [countIn,inducedUniverse,repSize hr,hc.2.2.2.2.2.1,hn] at hw
    rcases hm with rfl|rfl|rfl <;> revert hw <;> decide
  obtain ⟨P,hp,ha⟩ := criticalRimCore hc hr ht
  exact ⟨R,P,hr,hp,ha⟩

theorem oddSevenNine (hc : critical c a b m) (hm : m = 7 ∨ m = 9) :
    attachedRep c m := smallOddAttached hc (.inr hm)

theorem fiveDeletion (hc : critical c a b 5) (hl : ∃ v, 29 ≤ UsesColors c - lose c v) :
    attachedRep c 5 ∨ HasRainbowCopy c [4,6] := by
  have _ := hl
  exact .inl (smallOddAttached hc (.inl rfl))

theorem evenLargeRim (hc : critical c a b m) (he : m%2 = 0) (hm : 8 ≤ m) :
    attachedRep c m := by
  obtain ⟨R,hr,hg⟩ := evenConnected hc he hm
  have ht : twoConnected R (allV n) := by
    apply Classical.byContradiction
    intro h
    have hu := (evenCut hc he hm hr hg h).2
    rw [repSize hr,hc.2.2.2.2.2.1] at hu
    exact Nat.not_le_of_gt (evenCountGap he hm hc.2.2.2.2.1).2 hu
  obtain ⟨P,hp,ha⟩ := criticalRim hc hr ht (Or.inr ⟨he,hm⟩)
  exact ⟨R,P,hr,hp,ha⟩

-- Lemma 3.3. S retains all cycle vertices.
/-- The two cross chords needed to switch the first rim edge with the edge at position i. -/
def switchPair (G : Graph n) (P : WalkList n) (i : Nat) :=
  2 ≤ i ∧ i+2 ≤ P.length ∧ ∃ u v w z, P[0]? = some u ∧ P[1]? = some v ∧
    P[i]? = some w ∧ P[i+1]? = some z ∧ adj G u w ∧ adj G v z





/-- One of the two cross chords in a rim switch. -/
def switchChord (P : WalkList n) (i : Nat) (e : Edge n) :=
  ∃ d, d ≤ 1 ∧ ∃ u v, P[d]? = some u ∧ P[i+d]? = some v ∧ e ∈ edgeBetween u v

theorem distinctSwitchChord {i j : Nat} {e : Edge n} (hd : P.Nodup)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (he : switchChord P i e) (hf : switchChord P j e) :
    i = j := by
  obtain ⟨d,hd',u,v,h1,h2,h3⟩ := he
  obtain ⟨k,hk,a,b,h4,h5,h6⟩ := hf
  have hu := (pairEnds h6).2.2 _ (pairEnds h3).1
  have hv := (pairEnds h6).2.2 _ (pairEnds h3).2.1
  rcases hu with h|h
  · subst a
    have := indexUnique hd h1 h4
    rcases hv with h|h
    · subst v;have := indexUnique hd h1 h2;omega
    subst b;have := indexUnique hd h2 h5;omega
  subst b;have := indexUnique hd h1 h5;omega

theorem absentSwitchChord {i : Nat} (hd : P.Nodup)
    (hi : 2 ≤ i) (hl : i+2 ≤ P.length) (hn : ¬ switchPair G P i) :
    ∃ e, endsIn (verts P) e ∧ ¬ G e ∧ switchChord P i e := by
  apply Classical.byContradiction
  intro h
  have had (d : Nat) (hm : d ≤ 1) (u v : Fin n)
      (hu : P[d]? = some u) (hv : P[i+d]? = some v) : adj G u v := by
    have hne : u ≠ v := by intro he;subst v;have := indexUnique hd hu hv;omega
    obtain ⟨e,he⟩ := pairExists hne
    have he' : e ∈ edgeBetween u v := by simp [he]
    refine ⟨e,he',?_⟩
    apply Classical.byContradiction
    intro hno
    apply h
    refine ⟨e,?_,hno,d,hm,u,v,hu,hv,he'⟩
    have h1 : verts P u := List.mem_iff_getElem?.mpr ⟨_,hu⟩
    have h2 : verts P v := List.mem_iff_getElem?.mpr ⟨_,hv⟩
    rcases pairVertices he' with ⟨h3,h4⟩|⟨h3,h4⟩ <;> unfold endsIn <;> grind
  have h1 := List.getElem?_eq_getElem (l := P) (i := 0) (by omega)
  have h2 := List.getElem?_eq_getElem (l := P) (i := 1) (by omega)
  have h3 := List.getElem?_eq_getElem (l := P) (i := i) (by omega)
  have h4 := List.getElem?_eq_getElem (l := P) (i := i+1) (by omega)
  exact hn ⟨hi,hl,_,_,_,_,h1,h2,h3,h4,had 0 (by decide) _ _ h1 h3,had 1 (by decide) _ _ h2 h4⟩

theorem tenSwitch (hp : rim G P 6) (hd : missing G (verts P) ≤ 5) :
    ∃ i, switchPair G P i := by
  let H : Graph n := fun e => endsIn (verts P) e ∧ ¬ G e
  have ht : chooseTwo (card (verts P)) = countIn G (verts P) + size H := by
    rw [← cliqueCount]
    exact splitSize _ _ _ (by intro e;unfold induced H;grind)
      (fun _ h h' => h'.2 h.1)
  have hl : P.length = 10 := hp.2
  apply Classical.byContradiction
  intro hn
  have hex (i : Fin 7) : ∃ e, H e ∧ switchChord P (i.val+2) e := by
    obtain ⟨e,he,hf,hc⟩ := absentSwitchChord hp.1.2.1 (i := i.val+2) (G := G)
      (by omega) (by omega) (fun h => hn ⟨_,h⟩)
    exact ⟨e,⟨he,hf⟩,hc⟩
  let f := fun i => Classical.choose (hex i)
  have hf (i : Fin 7) : H (f i) ∧ switchChord P (i.val+2) (f i) := Classical.choose_spec (hex i)
  have hin : ((List.finRange 7).map f).Nodup := by
    apply mappedDistinct (List.nodup_finRange _)
    intro i _ j _ h
    have := distinctSwitchChord hp.1.2.1 (by omega : 2 ≤ i.val+2)
      (by omega : 2 ≤ j.val+2) (hf i).2 (h ▸ (hf j).2)
    omega
  have hu := lenSubset hin (r := edges H) (by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact (memEdges _).mpr (hf i).1)
  rw [List.length_map,List.length_finRange] at hu
  change 7 ≤ size H at hu
  unfold missing at hd
  omega

theorem rimPermVerts {Q : WalkList n} (he : P.Perm Q) : verts Q = verts P :=
  funext fun _ => propext he.mem_iff.symm

theorem rimNoFirst {u v w z : Fin n} {T : WalkList n} {f : Edge n}
    (hd : (u::T).Nodup) (hw : T.head? = some w) (hz : (u::T).getLast? = some z)
    (hne : v ≠ w) (hnz : v ≠ z) (hf : f ∈ edgeBetween u v) : ¬ cycleGraph (u::T) f := by
  intro h
  change f ∈ pathEdges ((u::T) ++ [u]) at h
  rw [appendEdges _ hz,List.mem_append] at h
  have hi := (pairEnds hf).1
  have hj := (pairEnds hf).2.1
  have hn : u ≠ v := by intro e;subst v;simp [edgeBetween] at hf
  rcases h with h | h
  · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hw
    rw [pathEdges,List.mem_append] at h
    rcases h with h | h
    · have := (pairEnds h).2.2 v hj
      grind
    exact (List.nodup_cons.mp hd).1 (pathEnds h _ hi)
  have := (pairEnds h).2.2 v hj
  grind

theorem rimSwitchPath {u v w z : Fin n} {T V : WalkList n} {f : Edge n}
    (hp : rim G (u::(T ++ V)) m) (hv : T.head? = some v) (hw : T.getLast? = some w)
    (hz : V.head? = some z) (hne : v ≠ w)
    (hu : adj G u w) (ha : adj G v z) (hf : f ∈ edgeBetween u v) :
    ∃ Q, rim G Q m ∧ verts Q = verts (u::(T ++ V)) ∧ ¬ cycleGraph Q f := by
  have hperm := List.Perm.cons u ((List.reverse_perm T).symm.append_right V)
  have hd := hperm.nodup hp.1.2.1
  have htd := List.nodup_append.mp (List.nodup_cons.mp hp.1.2.1).2
  obtain ⟨hq,hclose⟩ := openCycle hp.1
  have ht := (linkSplit (P := [u]) (Q := T ++ V) (G := G) hq.2.2.2).2
  have hs := linkSplit ht
  have hv' : T.reverse.getLast? = some v := by rw [List.getLast?_reverse,hv]
  have hw' : T.reverse.head? = some w := by rw [List.head?_reverse,hw]
  have hg := linkJoin (linkReverse hs.1 htd.1) hs.2 hv' hz ha
  have hh : (T.reverse ++ V).head? = some w := by simp [List.head?_append,hw']
  have hsel : linked G [u] := by simp [linked,subgraph,pathGraph,onEdges,pathEdges]
  have hlink := linkJoin hsel hg rfl hh hu
  have hne' : V ≠ [] := by intro h;rw [h] at hz;contradiction
  have hl := List.getLast?_eq_some_getLast hne'
  generalize V.getLast hne' = t at hl
  have hlast (R : WalkList n) : (u::(R ++ V)).getLast? = some t := by
    change ((u::R) ++ V).getLast? = some t
    rw [List.getLast?_append,hl];rfl
  have hvt : v ≠ t := htd.2.2 v (List.mem_of_head? hv) t (List.mem_of_getLast? hl)
  have hc := hclose u t rfl (hlast T)
  refine ⟨_,⟨⟨?_,hd,fun _ _ => trivial,?_⟩,hperm.length_eq.symm.trans hp.2⟩,
    rimPermVerts hperm,rimNoFirst hd hh (hlast _) hne hvt hf⟩
  · rw [← hperm.length_eq];exact hp.1.1
  exact linkJoin (P := u::(T.reverse ++ V)) hlink hsel (hlast _) rfl hc

theorem switchAvoidsFirst {i : Nat} {u v : Fin n} {f : Edge n} (hp : rim G P m)
    (hs : switchPair G P i) (hu : P[0]? = some u) (hv : P[1]? = some v)
    (hf : f ∈ edgeBetween u v) :
    ∃ Q, rim G Q m ∧ verts Q = verts P ∧ ¬ cycleGraph Q f := by
  obtain ⟨hi,_,a,b,w,z,h1,h2,hw,hz,ha,hb⟩ := hs
  have hwu : w ≠ u := by intro h;subst w;have := indexUnique hp.1.2.1 hw hu;omega
  have hvw : v ≠ w := by intro h;subst v;have := indexUnique hp.1.2.1 hv hw;omega
  have : u = a := Option.some.inj (hu.symm.trans h1)
  have : v = b := Option.some.inj (hv.symm.trans h2)
  subst a b
  obtain ⟨U,V,rfl,hl,hr⟩ := indexSplit hw hz
  cases U with
  | nil => simp at hl
  | cons t U =>
    change some t = some u at hu
    have := Option.some.inj hu
    subst t
    cases U with
    | nil => simp at hl;grind
    | cons s U =>
      change some s = some v at hv
      have := Option.some.inj hv
      subst s
      exact rimSwitchPath (T := v::U) hp rfl hl hr hvw ha hb hf

theorem switchRim (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {x y : Fin n} (hxy : markedRim c P x y) (hs : ∃ i, switchPair G P i) :
    (∃ Q, rim G Q m ∧ verts Q = verts P ∧
      ∀ j, hostColor c x y j → j ∉ colors c (cycleGraph Q)) ∧
    HasRainbowCopy c [2*m] := by
  obtain ⟨hx,hy,hne,u,v,k,hu,hv,⟨e,he,rfl⟩,⟨f,hf,hc⟩⟩ := hxy
  obtain ⟨i,hs⟩ := hs
  obtain ⟨Q,hq,hperm,hno⟩ := switchAvoidsFirst hp hs hu hv hf
  have hgf : G f := (openCycle hp.1).1.2.2.2 f (indexEdge hu hv hf)
  have hh (g : Edge n) (hg : G g) (heq : c g = c e) : g = f :=
    repInject hr.1 hg hgf (heq.trans hc.symm)
  constructor
  · refine ⟨Q,hq,hperm,?_⟩
    rintro j ⟨d,hd,rfl⟩ h
    obtain ⟨d',h'⟩ := pairExists hne
    have hde : d = e := by simp [h'] at hd he;grind
    subst d
    obtain ⟨g,hg,hc'⟩ := (memColors _).mp h
    exact hno ((hh _ (hq.1.2.2.2 _ hg) hc') ▸ hg)
  have hq' : cycleOn (swapIn c G e) (allV n) Q := by
    refine ⟨hq.1.1,hq.1.2.1,hq.1.2.2.1,?_⟩
    intro g hg
    have ht := hq.1.2.2.2 _ hg
    exact Or.inr ⟨ht,fun h => hno ((hh _ ht h) ▸ hg)⟩
  obtain ⟨z,hz,g,hg,hg'⟩ := ha y hy
  have hne' : c g ≠ c e := by
    intro h
    have eq := hh g hg' h
    have hi : incident f y := eq ▸ (pairEnds hg).1
    rcases (pairEnds hf).2.2 _ hi with rfl|rfl
    · exact hy (List.mem_iff_getElem?.mpr ⟨_,hu⟩)
    exact hy (List.mem_iff_getElem?.mpr ⟨_,hv⟩)
  have hmem (w : Fin n) : w ∈ Q ↔ w ∈ P := by change verts Q w ↔ verts P w;rw [hperm]
  have ht := attachTwice hq' (x := x) (y := y) (z := z)
    (fun h => hx ((hmem x).mp h)) (fun h => hy ((hmem y).mp h)) ((hmem z).mpr hz)
    ⟨e,he,Or.inl rfl⟩ ⟨g,hg,Or.inr ⟨hg',hne'⟩⟩
  have hl := hq.1.1
  rw [show Q.length+2 = 2*m by have := hq.2;omega] at ht
  exact repCopy (exchange hr e) (copyPath ht)

theorem rimDeletionBound {S : VSet n} {k : Nat}
    (hd : ∀ v, ¬ S v → deg G v ≤ k) : size G ≤ countIn G S + k*card (outside S) := by
  let R (q : WalkList n) : Graph n := fun e => G e ∧ ∃ v ∈ q, incident e v
  have h (q : WalkList n) (hs : ∀ v ∈ q, ¬ S v) : size (R q) ≤ k*q.length := by
    induction q with
    | nil => simp [R,size,edges]
    | cons x q ih =>
      let H : Graph n := fun e => G e ∧ incident e x
      let J : Graph n := fun e => R q e ∧ ¬ incident e x
      have he : size (R (x::q)) = size H + size J := by
        apply splitSize
        · intro e
          simp only [R,H,J,List.mem_cons]
          grind
        intro e he hj
        exact hj.2 he.2
      have h1 : size H ≤ k := Nat.le_trans (incidentBound G x) (hd x (hs x (by simp)))
      have h2 : size J ≤ size (R q) := sizeMono (fun _ a => a.1)
      have := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
      rw [he,List.length_cons,Nat.mul_succ]
      omega
  have he : size G = size (induced G S) + size (R (vertices (outside S))) := by
    apply splitSize
    · intro e
      unfold R induced endsIn
      simp only [vertexMem,outside,incident]
      grind
    rintro e he ⟨_,v,hv,h⟩
    have hn : ¬ S v := vertexMem.mp hv
    rcases h with rfl|rfl
    · exact hn he.2.1
    exact hn he.2.2
  rw [he]
  exact Nat.add_le_add_left (h _ (fun _ hv => vertexMem.mp hv)) _

theorem alternateZero {i : Nat} {v : Fin n} (hd : P.Nodup) (hv : P[i]? = some v) :
    alternate P 0 v ↔ i%2 = 0 := by
  constructor
  · rintro ⟨j,⟨_,hj⟩,_,_,_⟩
    have := indexUnique hd hv hj
    omega
  intro hi
  have := (List.getElem?_eq_some_iff.mp hv).choose
  exact ⟨i+1,⟨by omega,hv⟩,by omega,by omega,by omega⟩

theorem rimAlternates {A : VSet n} (hp : rim G P m) (hc : card A = m-1)
    (ha : ∀ u v, u ∈ P → v ∈ P → adj G u v → A u ∨ A v) :
    ∃ d : Nat, d ≤ 1 ∧ ∀ i v, P[i]? = some v → (A v ↔ i%2 = d) := by
  have hlen := hp.2
  have hcard := hitsBound hp.1.2.1 A
  have hsplit := hitsSplit A P
  have hlink := (openCycle hp.1).1
  have hs : spaced (outside A) P := by
    intro i u v hu hv h h'
    have had := indexAdj (G := G) hlink.2.2.2 hp.1.2.1 hu hv
    exact (ha u v (List.mem_iff_getElem?.mpr ⟨_,hu⟩)
      (List.mem_iff_getElem?.mpr ⟨_,hv⟩) had).elim h h'
  by_cases hh : ∀ v, P.getLast? = some v → ¬ outside A v
  · have hb := spacedBound hs hh
    refine ⟨1,by decide,?_⟩
    intro i v hv
    have ht := hb.2 (by omega) i v hv
    unfold outside at ht
    by_cases h : A v <;> simp [h] at ht ⊢ <;> omega
  obtain ⟨v,hv,hn⟩ : ∃ v, P.getLast? = some v ∧ ¬ A v := by
    exact Classical.byContradiction fun h => hh (fun v hv ht => h ⟨v,hv,ht⟩)
  have hr : spaced (outside A) P.reverse := by
    intro i u w hu hw h h'
    have hl := (List.getElem?_eq_some_iff.mp hw).choose
    rw [List.length_reverse] at hl
    rw [List.getElem?_reverse (by omega)] at hu hw
    rw [show P.length-1-i = P.length-1-(i+1)+1 by omega] at hu
    exact hs _ w u hw hu h' h
  have he : ∀ x, P.reverse.getLast? = some x → ¬ outside A x := by
    intro x hx h
    rw [List.getLast?_reverse] at hx
    have had := (openCycle hp.1).2 _ _ hx hv
    exact (ha v x (List.mem_of_getLast? hv) (List.mem_of_head? hx) had).elim hn h
  have hb := spacedBound hr he
  have heq : hits (outside A) P.reverse = hits (outside A) P := by simp [hits]
  have hl := List.length_reverse (as := P)
  refine ⟨0,by decide,?_⟩
  intro i x hx
  have := (List.getElem?_eq_some_iff.mp hx).choose
  have ht := hb.2 (by omega) (P.length-1-i) x (by
    rw [List.getElem?_reverse' (j := i) (by omega)];exact hx)
  unfold outside at ht
  by_cases h : A x <;> simp [h] at ht ⊢ <;> omega

theorem rimBipartCap {X Y V : VSet n} {k : Nat}
    (h : ∀ v, V v ↔ X v ∨ Y v) (ha : apart X Y) (hv : card V = 2*k) :
    size (bipart (complete n) X Y) ≤ k^2 := by
  let I : Graph n := fun e => endsIn X e ∨ endsIn Y e
  have hu := splitSize (endsIn V) I (bipart (complete n) X Y) (by
    intro e;unfold I endsIn bipart complete;rw [h,h];grind) (by
    intro e;unfold I endsIn bipart complete
    have := ha e.val.1;have := ha e.val.2;grind)
  have hi := splitSize I (endsIn X) (endsIn Y) (by intro e;rfl)
    (fun e hx hy => ha _ hx.1 hy.1)
  have hd : (vertices X ++ vertices Y).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinctVertices _,distinctVertices _,?_⟩
    rintro i hi j hj rfl
    exact ha _ (vertexMem.mp hi) (vertexMem.mp hj)
  have hlen := lenAgree (distinctVertices V) hd (by
    intro v;simp only [List.mem_append,vertexMem];exact h v)
  rw [List.length_append] at hlen
  change card V = card X + card Y at hlen
  rw [hi,cliqueCount,cliqueCount,cliqueCount,hv] at hu
  have ht := twiceChoose (2*k)
  have hx := twiceChoose (card X)
  have hy := twiceChoose (card Y)
  have hsq (a b : Nat) (hab : a+b = 2*k) : 2*(k*k) ≤ a*a + b*b := by
    have hu : (a+b)*(a+b) = 4*(k*k) := by rw [hab];grind
    by_cases hh : a ≤ b
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
      have he : 2*(a*a + (a+d)*(a+d)) = (a+(a+d))*(a+(a+d)) + d*d := by grind
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hh)
    have he : 2*((b+d)*(b+d) + b*b) = (b+d+b)*(b+d+b) + d*d := by grind
    omega
  have := hsq (card X) (card Y) (by omega)
  rw [Nat.pow_two]
  rw [show 2*k*(2*k) = 4*(k*k) by grind] at ht
  omega

theorem rimAcross {A : VSet n} (hp : rim G P m) (hc : card A = m-1)
    (ha : ∀ u v, u ∈ P → v ∈ P → adj G u v → A u ∨ A v) :
    countIn G (verts P) ≤ chooseTwo (m-1) +
      size (bipart G (alternate P 0) (diffV (verts P) (alternate P 0))) := by
  let X := alternate P 0
  let Y := diffV (verts P) X
  obtain ⟨d,hd,ht⟩ := rimAlternates hp hc ha
  let I : Graph n := fun e => induced G (verts P) e ∧ endsIn A e
  let J : Graph n := fun e => induced G (verts P) e ∧ ¬ endsIn A e
  have he := splitSize (induced G (verts P)) I J (by intro e;unfold I J;grind)
    (fun e hi hj => hj.2 hi.2)
  have hi : size I ≤ chooseTwo (m-1) := by
    rw [← hc,← cliqueCount]
    exact sizeMono (fun e h => h.2)
  have hj : size J ≤ size (bipart G X Y) := by
    apply sizeMono
    rintro e ⟨⟨hg,h1,h2⟩,hne⟩
    have := ha _ _ h1 h2 (edgeAdj hg)
    obtain ⟨i,hu⟩ := List.getElem?_of_mem h1
    obtain ⟨j,hv⟩ := List.getElem?_of_mem h2
    have hx : X e.val.1 ↔ i%2 = 0 := alternateZero hp.1.2.1 hu
    have hy : X e.val.2 ↔ j%2 = 0 := alternateZero hp.1.2.1 hv
    have := ht _ _ hu
    have := ht _ _ hv
    refine ⟨hg,?_⟩
    unfold Y diffV
    unfold endsIn at hne
    grind
  rw [countIn,he]
  exact Nat.add_le_add hi hj

theorem rimOddSwitch (hm : 6 ≤ m) (hp : rim G P m)
    (hb : (m-1)^2 + 4 ≤ size (bipart G (alternate P 0)
      (diffV (verts P) (alternate P 0))) + m/2) :
    ∃ i, i%2 = 1 ∧ switchPair G P i := by
  let X := alternate P 0
  let Y := diffV (verts P) X
  let H : Graph n := fun e => bipart (complete n) X Y e ∧ ¬ G e
  have hpart (v : Fin n) : verts P v ↔ X v ∨ Y v := by
    constructor
    · intro h;unfold Y diffV;exact Classical.or_iff_not_imp_left.mpr (fun h' => ⟨h,h'⟩)
    rintro (⟨i,⟨_,hi⟩,_⟩|h)
    · exact List.mem_iff_getElem?.mpr ⟨_,hi⟩
    exact h.1
  have hcap := rimBipartCap (k := m-1) hpart (fun _ hx hy => hy.2 hx)
    (by rw [cardList hp.1.2.1,hp.2];omega)
  have he := splitSize (bipart (complete n) X Y) (bipart G X Y) H
    (by intro e;unfold H bipart complete;grind) (fun e h h' => h'.2 h.1)
  change (m-1)^2 + 4 ≤ size (bipart G X Y) + m/2 at hb
  apply Classical.byContradiction
  intro hn
  have hl := hp.2
  have hex (i : Fin (m-3)) : ∃ e, H e ∧ switchChord P (2*i.val+3) e := by
    obtain ⟨e,⟨hu,hv⟩,hf,hc⟩ := absentSwitchChord hp.1.2.1 (i := 2*i.val+3) (G := G)
      (by omega) (by omega) (fun h => hn ⟨_,by omega,h⟩)
    refine ⟨e,⟨⟨trivial,?_⟩,hf⟩,hc⟩
    obtain ⟨d,hd,u,v,h1,h2,h3⟩ := hc
    have hx : X u ↔ d%2 = 0 := alternateZero hp.1.2.1 h1
    have hy : X v ↔ (2*i.val+3+d)%2 = 0 := alternateZero hp.1.2.1 h2
    rcases pairVertices h3 with ⟨h4,h5⟩|⟨h4,h5⟩ <;> unfold Y diffV <;> grind
  let f := fun i => Classical.choose (hex i)
  have hf (i : Fin (m-3)) : H (f i) ∧ switchChord P (2*i.val+3) (f i) := Classical.choose_spec (hex i)
  have hin : ((List.finRange (m-3)).map f).Nodup := by
    apply mappedDistinct (List.nodup_finRange _)
    intro i _ j _ h
    have := distinctSwitchChord hp.1.2.1 (by omega : 2 ≤ 2*i.val+3)
      (by omega : 2 ≤ 2*j.val+3) (hf i).2 (h ▸ (hf j).2)
    omega
  have hu := lenSubset hin (r := edges H) (by
    intro e hh
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact (memEdges _).mpr (hf i).1)
  rw [List.length_map,List.length_finRange] at hu
  change m-3 ≤ size H at hu
  omega

theorem rimCover {A B S : VSet n} (hm : 6 ≤ m)
    (hs : inside (verts P) S) (hab : inside A B)
    (ha : card A = m-1) (hb : card B = 2*m-1-(m-1))
    (hg : subgraph (induced G S) (kopylovGraph A B)) :
    ∀ u v, u ∈ P → v ∈ P → adj G u v → A u ∨ A v := by
  rintro u v hu hv ⟨e,he,hg'⟩
  have hne : u ≠ v := adjNe (G := G) ⟨e,he,hg'⟩
  have hpair := pairVertices he
  have h1 := hs _ hu
  have h2 := hs _ hv
  have h := hg e ⟨hg',by unfold endsIn;grind⟩
  apply Classical.byContradiction
  intro hn
  have hB : B u ∧ B v := by unfold kopylovGraph endsIn meets at h;grind
  let T : VSet n := fun x => A x ∨ x = u
  have ht : inside T B := fun x hx => hx.elim (hab x) (fun eq => eq ▸ hB.1)
  have := cardStrict (S := A) (T := T) (fun _ hx => Or.inl hx) (x := u) (Or.inr rfl)
    (fun h => hn (Or.inl h))
  have := cardStrict ht hB.2 (fun hv' => hv'.elim (fun h => hn (Or.inr h)) (Ne.symm hne))
  omega

theorem rimEvenCount (hm : 6 ≤ m) (he : m%2 = 0) (hn : n = pairStart m) :
    (m-1)^2 + 4 + (m-3)*(n-(2*m-2)) + chooseTwo (m-1) ≤ L m n + 1 + m/2 := by
  unfold pairStart at hn
  have hl := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have ht := twiceChoose (m-1)
  let k := m/2-3
  rw [show m-1 = 2*k+5 by omega] at ht hl ⊢
  rw [show m-2 = 2*k+4 by omega,show m = 2*k+6 by omega,
      show n = 5*k+14 by omega] at hl
  rw [show m-3 = 2*k+3 by omega,show n-(2*m-2) = k+4 by omega,
      show m/2 = k+3 by omega,show m = 2*k+6 by omega,show n = 5*k+14 by omega,Nat.pow_two]
  grind

theorem alternatingBound (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m)
    (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {S : VSet n} (hs : inside (verts P) S) (hh : inH G S (2*m-1) (m-1)) :
    let X := alternate P 0
    let Y := diffV (verts P) X
    (m-1)^2 + 4 ≤ size (bipart G X Y) + m/2 ∧
      ∃ i, i%2 = 1 ∧ switchPair G P i := by
  obtain ⟨A,B,hab,_,ha',hb,hg⟩ := hh
  have hu := rimCover hm hs hab ha' hb hg
  have hcount := rimAcross hp ha' hu
  have hd := (cycleSplitting hc hr hp ha).2.1
  have hdel := rimDeletionBound (G := G) (S := verts P) hd
  rw [repSize hr,hc.2.2.2.2.2.1] at hdel
  have ht := cardOutside (verts P)
  rw [cardList hp.1.2.1,hp.2] at ht
  rw [show card (outside (verts P)) = n-(2*m-2) by omega] at hdel
  have := rimEvenCount hm he hc.2.2.2.2.1
  exact ⟨by omega,rimOddSwitch hm hp (by omega)⟩

theorem connectedExtendSet {S T : VSet n} (hs : connected G S) (hi : inside S T)
    (ha : ∀ v, T v → ¬ S v → ∃ w, S w ∧ adj G v w) : connected G T := by
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨B,hb,hx'⟩ := componentAt G (hi _ hx)
  have hh := propagate hs hx hx' (fun i j h _ hj => hb.2.2 i j h (hi j hj))
  have he : T = B := by
    apply funext
    intro v
    apply propext
    refine ⟨fun hv => ?_,hb.1 v⟩
    by_cases hn : S v
    · exact hh v hn
    obtain ⟨w,hw,hg⟩ := ha _ hv hn
    exact hb.2.2 w v (hh _ hw) hv (adjSym hg)
  exact he.symm ▸ hb.2.1

theorem rimNeighbors (hi : independent G (outside (verts P))) {x : Fin n} (hx : x ∉ P) :
    inside (neighbors G x) (verts P) := by
  rintro y ⟨e,he,hg⟩
  apply Classical.byContradiction
  intro hy
  apply hi e _ hg
  rcases pairVertices he with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [endsIn,hu,hv] <;> exact ⟨by assumption,by assumption⟩

theorem rimTwoConnected {S : VSet n} (hp : rim G P m) (ha : attached G P)
    (hi : independent G (outside (verts P))) (hd : 2 ≤ minDeg G)
    (hs : inside (verts P) S) : twoConnected G S := by
  have ht := cycleVertexTwoConnected hp.1
  have hg := connectedExtendSet ht.2.1 hs (fun x _ hx => ha x hx)
  refine ⟨Nat.le_trans ht.1 (cardMono hs),hg,?_⟩
  intro x hx
  have hc : connected G (without (verts P) x) := by
    by_cases h : x ∈ P
    · exact ht.2.2 x h
    have he : without (verts P) x = verts P := by
      apply funext
      intro y
      apply propext
      exact ⟨fun h => h.1,fun h' => ⟨h',fun eq => h (eq ▸ h')⟩⟩
    rw [he];exact ht.2.1
  apply connectedExtendSet hc (fun _ hv => ⟨hs _ hv.1,hv.2⟩)
  intro v hv hn
  have hne : v ∉ P := fun h => hn ⟨h,hv.2⟩
  obtain ⟨w,hw,hw'⟩ := twoNeighbors (z := x) (Nat.le_trans hd (minAt G v))
  exact ⟨w,⟨rimNeighbors hi hne w hw,hw'⟩,hw⟩

theorem rimTrimSet {x : Fin n} (hh : card (verts P) + 3 ≤ n) :
    ∃ S : VSet n, inside (verts P) S ∧ S x ∧ card S = n-2 := by
  let T : VSet n := fun v => v = x ∨ verts P v
  have ht : card T ≤ card (verts P)+1 :=
    lenSubset (distinctVertices T) (r := x :: vertices (verts P)) fun v hv =>
      List.mem_cons.mpr ((vertexMem.mp hv).imp_right vertexMem.mpr)
  obtain ⟨e,he⟩ := outsidePair (S := T) (by omega)
  have hne : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hi : card (incident e) = 2 := by
    have h : incident e = verts [e.val.1,e.val.2] := by funext v;simp [incident,verts]
    rw [h,cardList (by simp [hne])];rfl
  have hs : inside T (outside (incident e)) := by
    intro v hv hn
    rcases hn with rfl|rfl
    · exact he.1 hv
    exact he.2 hv
  exact ⟨outside (incident e),fun _ h => hs _ (Or.inr h),hs _ (Or.inl rfl),by have := cardOutside (incident e);omega⟩

theorem trimStabilityGap (he : m%2 = 0) (hm : 6 ≤ m) (hn : n = pairStart m) :
    stability (n-2) (2*m-1) + 2*(m-3) < L m n+1 := by
  unfold pairStart at hn
  have hl := linearIdentity (m := m) (n := n) (by omega) (by omega)
  let t := m/2-3
  have ht := twiceChoose (m-1)
  have h1 := twiceChoose (2*m-1-3)
  have h2 := twiceChoose (2*m-1-(m-2))
  unfold stability h
  rw [show (2*m-1-1)/2-1 = m-2 by omega]
  rw [show 2*m-1-3 = 4*t+8 by omega] at h1 ⊢
  rw [show 2*m-1-(m-2) = 2*t+7 by omega] at h2 ⊢
  rw [show n-2+3-(2*m-1) = t+4 by omega,
      show n-2+(m-2)-(2*m-1) = 3*t+5 by omega]
  rw [show m-1 = 2*t+5 by omega] at ht hl
  rw [show m-2 = 2*t+4 by omega] at hl ⊢
  rw [show m-3 = 2*t+3 by omega]
  rw [show m = 2*t+6 by omega,show n = 5*t+14 by omega] at hl ⊢
  grind

theorem rimSideIndices {i : Nat} {v : Fin n} (hp : cycleOn G (allV n) P)
    (hv : P[i]? = some v) :
    ∃ j k u w, P[j]? = some u ∧ P[k]? = some w ∧ adj G v u ∧ adj G v w ∧
      j = (if i = 0 then P.length-1 else i-1) ∧
      k = (if i+1 = P.length then 0 else i+1) ∧ j ≠ k := by
  have hlen := hp.1
  have hi := (List.getElem?_eq_some_iff.mp hv).choose
  let j := if i = 0 then P.length-1 else i-1
  let k := if i+1 = P.length then 0 else i+1
  have hj : j < P.length := by unfold j;split <;> omega
  have hk : k < P.length := by unfold k;split <;> omega
  have hu := List.getElem?_eq_getElem hj
  have hw := List.getElem?_eq_getElem hk
  obtain ⟨hpath,hclose⟩ := openCycle hp
  refine ⟨j,k,_,_,hu,hw,?_,?_,rfl,rfl,?_⟩
  · by_cases h : i = 0
    · subst i
      exact adjSym (hclose _ _ (by rw [List.head?_eq_getElem?];exact hv)
        (by rw [List.getLast?_eq_getElem?];exact hu))
    have : j+1 = i := by unfold j;split <;> omega
    exact adjSym (indexAdj hpath.2.2.2 hp.2.1 hu (by rw [this];exact hv))
  · by_cases h : i+1 = P.length
    · have hk' : k = 0 := by unfold k;simp [h]
      have hh : P.head? = some P[k] := by
        rw [List.head?_eq_getElem?,← hk'];exact hw
      exact hclose _ _ hh (by rw [List.getLast?_eq_getElem?,show P.length-1 = i by omega];exact hv)
    have : k = i+1 := by unfold k;split <;> omega
    exact indexAdj hpath.2.2.2 hp.2.1 hv (by rw [← this];exact hw)
  unfold j k
  split <;> split <;> omega

theorem rimTwoCover {A : VSet n} {x y : Fin n} (ha : card A = 2)
    (hx : A x) (hy : A y) (hne : x ≠ y) : ∀ z, A z → z=x ∨ z=y := by
  intro z hz
  apply Classical.byContradiction
  intro h
  have hd : [x,y,z].Nodup := by simp;grind
  have hle := lenSubset hd (r := vertices A) (by
    intro u hu
    apply vertexMem.mpr
    simp at hu;grind)
  change 3 ≤ card A at hle
  omega

theorem twoHubUniqueness {A B : VSet n} (hp : cycleOn G (allV n) P)
    (hl : 5 ≤ P.length) (ha : card A = 2)
    (had : ∀ x y, x ∈ P → y ∈ P → ¬ B x → adj G x y → A y)
    {x y : Fin n} (hx : x ∈ P) (hy : y ∈ P) (hnx : ¬ B x) (hny : ¬ B y) :
    x = y := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hx
  obtain ⟨t,ht⟩ := List.getElem?_of_mem hy
  obtain ⟨j,k,u,v,hu,hv,hxu,hxv,hj,hk,hjk⟩ := rimSideIndices hp hi
  obtain ⟨r,s,a,b,h1,h2,hya,hyb,hr,hs,hrs⟩ := rimSideIndices hp ht
  have hne : u ≠ v := fun eq => hjk (indexUnique hp.2.1 hu (eq ▸ hv))
  have ha' := rimTwoCover ha
    (had _ _ hx (List.mem_iff_getElem?.mpr ⟨_,hu⟩) hnx hxu)
    (had _ _ hx (List.mem_iff_getElem?.mpr ⟨_,hv⟩) hnx hxv) hne
  have hm : ∀ d w, P[d]? = some w → adj G y w → d = j ∨ d = k := by
    intro d w h h'
    rcases ha' w (had _ _ hy (List.mem_iff_getElem?.mpr ⟨_,h⟩) hny h') with rfl|rfl
    · exact Or.inl (indexUnique hp.2.1 h hu)
    exact Or.inr (indexUnique hp.2.1 h hv)
  have := hm r _ h1 hya
  have := hm s _ h2 hyb
  have := (List.getElem?_eq_some_iff.mp hi).choose
  have := (List.getElem?_eq_some_iff.mp ht).choose
  have heq : i = t := by
    split at hj <;> split at hk <;> split at hr <;> split at hs <;> omega
  rw [heq,ht] at hi
  exact (Option.some.inj hi).symm

theorem twoHubExclusion {S : VSet n} {x : Fin n} (hm : 6 ≤ m)
    (hp : rim G P m) (hi : independent G (outside (verts P)))
    (hx : x ∉ P) (hd : 3 ≤ deg G x) (hs : inside (verts P) S)
    (hsx : S x) : ¬ inH G S (2*m-1) 2 := by
  rintro ⟨A,B,hab,_,ha,hb,hg⟩
  have had (u v : Fin n) (hu : S u) (hv : S v) (hn : ¬ B u) (h : adj G u v) : A v := by
    obtain ⟨e,he,hg'⟩ := h
    have hh := pairVertices he
    have he' := hg e ⟨hg',by unfold endsIn;grind⟩
    have hn' : ¬ A u := fun h => hn (hab _ h)
    unfold kopylovGraph endsIn meets at he'
    grind
  have hbx : B x := by
    apply Classical.byContradiction
    intro hx'
    have hle : deg G x ≤ card A :=
      cardMono (fun v hv => had x v hsx (hs v (rimNeighbors hi hx v hv)) hx' hv)
    omega
  have hcard := cardList hp.1.2.1
  rw [hp.2] at hcard
  obtain ⟨y,hy,hy'⟩ : ∃ y, y ∈ P ∧ ¬ B y := by
    apply Classical.byContradiction
    intro hno
    have hle := cardMono (S := verts P) (T := B)
      (fun v hv => Classical.byContradiction (fun h => hno ⟨v,hv,h⟩))
    omega
  have huniq (v : Fin n) := twoHubUniqueness (x := v) (y := y) (B := B) hp.1 (by rw [hp.2];omega) ha
    (fun i j hi hj => had i j (hs i hi) (hs j hj))
  let T : VSet n := fun v => v = y ∨ B v
  have ht : inside (verts P) T := by
    intro v hv
    by_cases hn : B v
    · exact Or.inr hn
    exact Or.inl (huniq v hv hy hn hy')
  have hlt := cardStrict ht (x := x) (Or.inr hbx) hx
  have hle : card T ≤ card B+1 :=
    lenSubset (distinctVertices T) (r := y :: vertices B) fun v hv =>
      List.mem_cons.mpr ((vertexMem.mp hv).imp_right vertexMem.mpr)
  omega

theorem trimmedStability (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m)
    (hr : rep c G) (hp : rim G P m) (ha : attached G P)
    {x : Fin n} (hx : x ∉ P) (hd : 3 ≤ deg G x) :
    ∃ S, inside (verts P) S ∧ S x ∧ card S = n-2 ∧ twoConnected G S ∧
      stability (card S) (2*m-1) < countIn G S ∧ inH G S (2*m-1) (m-1) := by
  have hn := hc.2.2.2.2.1
  have hn' : 2*m+1 ≤ n := by unfold pairStart at hn;omega
  obtain ⟨S,hs,hsx,hsize⟩ := rimTrimSet (x := x)
    (show card (verts P)+3 ≤ n by rw [cardList hp.1.2.1,hp.2];omega)
  obtain ⟨hi,hd',_⟩ := cycleSplitting hc hr hp ha
  have hmin := (criticalDegree hc).2.2.1 G hr
  simp [baseDegree,he] at hmin
  have ht := rimTwoConnected hp ha hi (by omega) hs
  have hdeg : ∀ v, ¬ S v → deg G v ≤ m-3 := fun v hv => hd' v (fun h => hv (hs v h))
  have hcount := rimDeletionBound hdeg
  have hout : card (outside S) = 2 := by have := cardOutside S;omega
  rw [repSize hr,hc.2.2.2.2.2.1,hout,Nat.mul_comm (m-3)] at hcount
  have hgap : stability (card S) (2*m-1) < countIn G S := by
    have := trimStabilityGap he hm hn
    rw [hsize];omega
  have hconn := connectedExtendSet (cycleVertexTwoConnected hp.1).2.1
    (T := allV n) (fun _ _ => trivial) (fun v _ hv => ha v hv)
  have hb := connectedCircBound (by omega) (by omega) hconn (criticalNoPath hc hr)
  have hbound : circBelow G S (2*m-1) := fun p h =>
    hb p ⟨h.1,h.2.1,fun _ _ => trivial,h.2.2.2⟩
  refine ⟨S,hs,hsx,hsize,ht,hgap,?_⟩
  rcases fklvStability ht (by omega) (by omega) (by omega) hbound hgap with h|h
  · exact False.elim (twoHubExclusion hm hp hi hx hd hs hsx h)
  rw [show (2*m-1-1)/2 = m-1 by omega] at h
  exact h

theorem evenExchange (hc : critical c a b m) (he : m%2 = 0) (hm : 6 ≤ m) :
    ¬ attachedRep c m := by
  rintro ⟨R,p,hr,hp,ha⟩
  have hn := hc.2.2.2.2.1
  have hd := (criticalDegree hc).2.2.1 R hr
  obtain ⟨e,he'⟩ := outsidePair (S := verts p) (by
    rw [cardList hp.1.2.1,hp.2];unfold pairStart at hn;omega)
  have hx : e.val.1 ∉ p := he'.1
  have hy : e.val.2 ∉ p := he'.2
  have hn' : e.val.1 ≠ e.val.2 := by have := e.property;omega
  have hmark := (outsideColors hc hr hp ha hd).2 e he'
  obtain ⟨Q,hq,hperm,hxy⟩ := markCycleFromColor hp hx hy hn'
    (show hostColor c e.val.1 e.val.2 (c e) from ⟨e,by simp [edgeBetween,e.property],rfl⟩) hmark
  have ha' : attached R Q := by
    intro x hx
    obtain ⟨y,hy,had⟩ := ha x (fun h => hx (hperm.mem_iff.mp h))
    exact ⟨y,hperm.mem_iff.mp hy,had⟩
  suffices hs : ∃ i, switchPair R Q i by
    have h := (switchRim hr hq ha' hxy hs).2
    exact hc.2.2.2.2.2.2 (rainbowContain
      (pairSub hc.1 (by have := hc.1;have := hc.2.1;omega) hc.2.2.1) h)
  by_cases hhigh : ∃ x, x ∉ Q ∧ 3 ≤ deg R x
  · obtain ⟨x,hx,hdeg⟩ := hhigh
    obtain ⟨S,hs,_,_,_,_,hh⟩ := trimmedStability hc he hm hr hq ha' hx hdeg
    obtain ⟨i,_,hi⟩ := (alternatingBound hc he hm hr hq ha' hs hh).2
    exact ⟨i,hi⟩
  have hlow : ∀ x, x ∉ Q → deg R x ≤ 2 := fun x hx =>
    Nat.le_of_not_gt (fun h => hhigh ⟨x,hx,h⟩)
  have hm6 : m = 6 := by
    have := hlow e.val.1 hxy.1
    have := minAt R e.val.1
    simp [baseDegree,he] at hd
    omega
  subst m
  have hR : size R = 48 := by rw [repSize hr,hc.2.2.2.2.2.1,hn];decide
  have hcard : card (verts Q) = 10 := (cardList hq.1.2.1).trans hq.2
  have hcount := rimDeletionBound (S := verts Q) hlow
  have hsize := cardOutside (verts Q)
  change n = 14 at hn
  rw [hcard] at hsize
  apply tenSwitch hq
  rw [missing,hcard,show chooseTwo 10 = 45 by decide]
  omega

theorem pathSmallValues : exPath 10 9 = 29 ∧ exPath 10 8 = 24 ∧ exPath 9 8 = 22 := by
  constructor
  · rw [faudreeSchelp (q := 1) (r := 2) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [faudreeSchelp (q := 1) (r := 3) (by decide) (by decide) (by decide)];decide
  rw [faudreeSchelp (q := 1) (r := 2) (by decide) (by decide) (by decide)]
  decide

theorem smallCutTail {v : Fin n} {S : VSet n} (hg : connected G (allV n))
    (hs : ∀ i j, S i → i ≠ v → adj G i j → S j) (hp : cycleOn G S P) :
    ∃ Q, pathOn G S Q ∧ Q.head? = some v ∧ P.length ≤ Q.length := by
  have hp' : cycleOn G (allV n) P := ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
  let T : VSet n := fun x => ∃ U R : WalkList n, P.Perm R ∧
    pathOn G S (U ++ R) ∧ (U ++ R).head? = some x
  have ht (x : Fin n) (hx : x ∈ P) : T x := by
    obtain ⟨Q,hq,he,hh⟩ := cycleStart hp' hx
    exact ⟨[],Q,he,⟨hq.1,hq.2.1,fun i hi => hp.2.2.1 _ (he.mem_iff.mpr hi),hq.2.2.2⟩,hh⟩
  have hv : T v := by
    apply Classical.byContradiction
    intro h
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l := P) (by have := hp.1; omega)
    apply h
    suffices inside (allV n) T from this _ trivial
    apply propagate hg (x := x) trivial (ht x hx)
    intro i j hi _ _ ha
    have hne : i ≠ v := by intro he; subst i; contradiction
    obtain ⟨U,R,he,hr,hh⟩ := hi
    have hj := hs i j (hr.2.2.1 _ (List.mem_of_head? hh)) hne ha
    by_cases hm : j ∈ U ++ R
    · rcases List.mem_append.mp hm with hu|hu
      · obtain ⟨W,Z,rfl⟩ := List.mem_iff_append.mp hu
        rw [List.append_assoc] at hr
        refine ⟨j::Z,R,he,⟨by simp,(List.nodup_append.mp hr.2.1).2.1,?_,
          (linkSplit (G := G) (P := W) hr.2.2.2).2⟩,rfl⟩
        exact fun y hy => hr.2.2.1 _ (List.mem_append.mpr (.inr hy))
      exact ht _ (he.mem_iff.mpr hu)
    exact ⟨j::U,R,he,pathPrepend hr hh (adjSym ha) hj hm,rfl⟩
  obtain ⟨U,R,he,hr,hh⟩ := hv
  exact ⟨_,hr,hh,by rw [List.length_append,he.length_eq];omega⟩

-- Both sides of a cut in the fourteen-vertex case must be large. A side
-- together with the cut vertex has order 6 to 9 and contains a cycle
-- missing at most one vertex of that side.
theorem sixSide {A B : VSet n} {v : Fin n} (hg : connected G (allV n))
    (hs : ∀ i j, A i → i ≠ v → adj G i j → A j)
    (hA : 3 ≤ card A) (hB : 3 ≤ card B) (hsz : card A + card B = 15)
    (he : 48 ≤ countIn G A + countIn G B) (hcir : circBelow G (allV n) 10) :
    ∃ Q, pathOn G A Q ∧ Q.head? = some v ∧ card A ≤ Q.length + 1 := by
  have hsmall {S T : VSet n} (hS : 3 ≤ card S) (hsz : card S + card T = 15)
      (he : 48 ≤ countIn G S + countIn G T) : 6 ≤ card S := by
    apply Nat.le_of_not_gt
    intro h
    have hmax : countIn G S ≤ chooseTwo (card S) := by
      rw [← cliqueCount]
      exact sizeMono (fun _ h => h.2)
    have hl : circBelow G T 10 :=
      fun P hp => hcir P ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
    have hw := woodall (q := 1) (r := card T-9) (by omega) (by omega) (by omega) hl
    have hu : chooseTwo (card S) + (1*chooseTwo (10-1)+chooseTwo (card T-9+1)) < 48 := by
      have hf : card S = 3 ∨ card S = 4 ∨ card S = 5 := by omega
      rw [show card T = 15 - card S by omega]
      rcases hf with h|h|h <;> rw [h] <;> decide
    omega
  have ha := hsmall hA hsz he
  have hb := hsmall hB (by omega : card B + card A = 15)
    (by omega : 48 ≤ countIn G B + countIn G A)
  have hp : ∃ P, cycleOn G A P ∧ card A ≤ P.length+1 := by
    apply Classical.byContradiction
    intro h
    have hl := egCycleBound (G := G) (S := A) (k := card A-2) (by omega) (by omega) (by
      intro P hp
      have : ¬ card A ≤ P.length+1 := fun hh => h ⟨_,hp,hh⟩
      omega)
    have hmax : countIn G B ≤ chooseTwo (card B) := by
      rw [← cliqueCount]
      exact sizeMono (fun _ h => h.2)
    have hu : (card A-2)*(card A) + 2*chooseTwo (card B) < 96 + (card A-2) := by
      have hf : card A = 6 ∨ card A = 7 ∨ card A = 8 ∨ card A = 9 := by omega
      rw [show card B = 15 - card A by omega]
      rcases hf with h|h|h|h <;> rw [h] <;> decide
    omega
  obtain ⟨P,hp,hl⟩ := hp
  obtain ⟨Q,hq,hh,hg'⟩ := smallCutTail hg hs hp
  exact ⟨Q,hq,hh,by omega⟩

theorem sixCutContradiction (hc : critical c a b 6)
    (hr : rep c G) (hg : connected G (allV n)) (hcut : ¬twoConnected G (allV n)) : False := by
  have hn : n = 14 := hc.2.2.2.2.1
  have hd : 2 ≤ minDeg G := (criticalDegree hc).2.2.1 _ hr
  have hno := criticalNoPath hc hr
  have hl : circBelow G (allV n) 10 := by
    intro P hp
    have := cutCircumference hg hcut hp hno (by omega)
    omega
  obtain ⟨v,S,hs,y,hy,hy'⟩ := splitAtVertex (G := G) (by omega) hd hcut
  obtain ⟨x,hx⟩ := hs.2.1.1
  let A : VSet n := fun z => z = v ∨ S z
  let B := outside S
  have ha (i j : Fin n) (hi : A i) (hne : i ≠ v) (he : adj G i j) : A j := by
    by_cases h : j = v
    · exact .inl h
    exact .inr (hs.2.2 _ _ (hi.resolve_left hne) ⟨trivial,h⟩ he)
  have hb (i j : Fin n) (hi : B i) (hne : i ≠ v) (he : adj G i j) : B j :=
    fun hj => hi (hs.2.2 _ _ hj ⟨trivial,hne⟩ (adjSym he))
  have hA : 3 ≤ card A := by
    have h : deg G x < card A := cardStrict
      (fun i hi => ha _ _ (.inr hx) (hs.1 _ hx).2 hi) (x := x) (.inr hx) (fun h => adjNe h rfl)
    have := minAt G x
    omega
  have hB : 3 ≤ card B := by
    have h : deg G y < card B := cardStrict
      (fun i hi => hb _ _ hy' hy hi) (x := y) hy' (fun h => adjNe h rfl)
    have := minAt G y
    omega
  have hsz : card A + card B = 15 := by
    have hz : ¬ S v := fun h => (hs.1 v h).2 rfl
    have h : card S+1 = card A := lenAgree
      (List.nodup_cons.mpr ⟨fun h => hz (vertexMem.mp h),distinctVertices S⟩)
      (distinctVertices A) (by intro w;simp [A])
    have hm : card S + card B = n := cardOutside S
    omega
  have he : 48 ≤ countIn G A + countIn G B := by
    have h : size G = 48 := by rw [repSize hr,hc.2.2.2.2.2.1,hn];decide
    rw [← h]
    unfold countIn size
    rw [← List.length_append]
    apply lenSubset (edgeListNodup G)
    intro e he
    have hh := (memEdges _).mp he
    have h := edgeAdj hh
    simp only [List.mem_append,memEdges]
    by_cases h1 : S e.val.1
    · exact .inl ⟨hh,.inr h1,ha _ _ (.inr h1) (hs.1 _ h1).2 h⟩
    by_cases h2 : S e.val.2
    · exact .inl ⟨hh,ha _ _ (.inr h2) (hs.1 _ h2).2 (adjSym h),.inr h2⟩
    exact .inr ⟨hh,h1,h2⟩
  obtain ⟨P,hp,hp',hL⟩ := sixSide hg ha hA hB hsz he hl
  obtain ⟨Q,hq,hq',hR⟩ := sixSide hg hb hB hA (by omega) (by omega) hl
  obtain ⟨U,hU⟩ := List.getLast?_eq_some_iff.mp
    (show P.reverse.getLast? = some v by rw [List.getLast?_reverse,hp'])
  obtain ⟨V,rfl⟩ := List.head?_eq_some_iff.mp hq'
  have hpR := pathReverse hp
  rw [hU] at hpR
  have hu := congrArg List.length hU
  have hx : pathOn G (allV n) (U++v::V) := by
    refine ⟨by simp,List.nodup_append.mpr ⟨(List.nodup_append.mp hpR.2.1).1,hq.2.1,?_⟩,
      fun _ _ => trivial,contractGlue hpR.2.2.2 hq.2.2.2 hq.2.1⟩
    intro w hw z hz h
    subst z
    have ho := (List.nodup_append.mp hpR.2.1).2.2 _ hw v (by simp)
    exact hq.2.2.1 _ hz ((hpR.2.2.1 _ (List.mem_append.mpr (.inl hw))).resolve_left ho)
  apply hno
  apply pathLengthDown hx (by decide)
  simp at hu hR ⊢
  omega

theorem sixComponent (hc : critical c a b 6) :
    attachedRep c 6 ∨ ∃ G P B, rep c G ∧ rim G P 6 ∧ component G (allV n) B ∧
      inside (verts P) B ∧ (card B = 10 ∨ card B = 11) := by
  obtain ⟨R,hr,hg⟩ := smallCriticalConnected hc (.inr (.inl rfl))
  have ht := Classical.byContradiction (sixCutContradiction hc hr hg)
  obtain ⟨P,hp,ha⟩ := criticalRimCore hc hr ht
  exact .inl ⟨R,P,hr,hp,ha⟩

theorem componentSizeSplit {B : VSet n} (hb : component G (allV n) B) :
    size G = countIn G B + countIn G (outside B) := by
  apply splitSize
  · intro e
    refine ⟨fun he => ?_,fun h => h.elim And.left And.left⟩
    by_cases h : B e.val.1
    · exact Or.inl ⟨he,h,hb.2.2 _ _ h trivial (edgeAdj he)⟩
    exact Or.inr ⟨he,h,fun h' => h (hb.2.2 _ _ h' trivial (adjSym (edgeAdj he)))⟩
  · exact fun _ h h' => h'.2.1 h.2.1

theorem tenSurvives (hr : rep c G) (hp : rim G P 6) (hd : missing G (verts P) ≤ 5)
    (e : Edge n) : ∃ Q, rim (swapIn c G e) Q 6 ∧ verts Q = verts P := by
  obtain ⟨f,hf,hcf⟩ := hr.2 e
  have help (Q : WalkList n) (hq : rim G Q 6) (h : ¬ cycleGraph Q f) :
      rim (swapIn c G e) Q 6 := by
    refine ⟨⟨hq.1.1,hq.1.2.1,hq.1.2.2.1,?_⟩,hq.2⟩
    intro g hg
    have hg' := hq.1.2.2.2 _ hg
    refine Or.inr ⟨hg',fun he => h ?_⟩
    exact (repInject hr.1 hg' hf (he.trans hcf.symm)) ▸ hg
  by_cases h : cycleGraph P f
  · obtain ⟨R,v,u,hR,he,hh,hl,hf'⟩ := openAtEdge hp.1 h
    obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp hl
    have ht : T.head? = some v := by
      have hlen := hp.1.1
      rw [he.length_eq,List.length_append,List.length_singleton] at hlen
      cases T with
      | nil => simp at hlen
      | cons w t => exact hh
    have he' : P.Perm (u::T) := he.trans (List.perm_append_comm (l₂ := [u]))
    have hcy : rim G (u::T) 6 := by
      refine ⟨⟨he'.length_eq ▸ hp.1.1,he'.nodup hp.1.2.1,fun _ _ => trivial,?_⟩,
        he'.length_eq.symm.trans hp.2⟩
      exact linkJoin (P := [u]) (Q := T ++ [u]) (x := u) (y := v) (show linked G [u] by simp [linked,subgraph,pathGraph,onEdges,pathEdges])
        hR.2.2.2 rfl hh ⟨f,hf',hf⟩
    obtain ⟨i,hi⟩ := tenSwitch hcy (by rw [rimPermVerts he'];exact hd)
    rw [List.head?_eq_getElem?] at ht
    obtain ⟨Q,hq,hperm,hno⟩ := switchAvoidsFirst hcy hi rfl ht hf'
    exact ⟨Q,help Q hq hno,hperm.trans (rimPermVerts he')⟩
  exact ⟨P,help P hp h,rfl⟩

theorem survivingNeighbor {B : VSet n} {y : Fin n} (hr : rep c G)
    (hb : component G (allV n) B) (hy : ¬ B y) (hd : 2 ≤ deg G y) (e : Edge n) :
    ∃ x, ¬ B x ∧ adj (swapIn c G e) x y := by
  obtain ⟨z,⟨g,hg,hg'⟩,_⟩ := twoNeighbors (z := y) hd
  obtain ⟨w,⟨f,hf,hf'⟩,hn⟩ := twoNeighbors (z := z) hd
  have help (x : Fin n) (h : adj (swapIn c G e) y x) (ha : adj G y x) :
      ¬ B x ∧ adj (swapIn c G e) x y :=
    ⟨fun h' => hy (hb.2.2 _ _ h' trivial (adjSym ha)),adjSym h⟩
  by_cases he : c g = c e
  · refine ⟨w,help _ ⟨f,hf,Or.inr ⟨hf',?_⟩⟩ ⟨f,hf,hf'⟩⟩
    intro he'
    have hfg := repInject hr.1 hf' hg' (he'.trans he.symm)
    subst f
    have := pairVertices hf
    have := pairVertices hg
    grind
  exact ⟨z,help _ ⟨g,hg,Or.inr ⟨hg',he⟩⟩ ⟨g,hg,hg'⟩⟩

theorem degreeTwoOnFour {S : VSet n} (hs : card S = 4)
    (hc : 3 ≤ countIn G S) : ∃ v, S v ∧ 2 ≤ deg G v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (l := edges (induced G S))
    (Nat.lt_of_lt_of_le (by decide : 0 < 3) hc)
  obtain ⟨hg,hx,hy⟩ := (memEdges _).mp he
  have hx' : e.val.1 ≠ e.val.2 := fun eq => Nat.ne_of_lt e.property (congrArg Fin.val eq)
  let T := without (without S e.val.1) e.val.2
  have ht : card T = 2 := by
    have := removeOneCard hx
    have h' := removeOneCard (X := without S e.val.1) (x := e.val.2) ⟨hy,hx'.symm⟩
    unfold T;omega
  have heq {f : Edge n} (hf : G f) {v : Fin n} (hv : S v)
      (h1 : incident e v) (h2 : incident f v) : f = e := by
    have h3 : other v f = other v e := by
      apply Classical.byContradiction
      intro hn
      have hl : inside (verts [other v f,other v e]) (neighbors G v) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨f,by simp [recover h2],hf⟩
        rw [List.mem_singleton.mp hz]
        exact ⟨e,by simp [recover h1],hg⟩
      have := cardMono hl
      rw [cardList (by simp [hn])] at this
      exact h ⟨v,hv,this⟩
    have hh := recover h2
    rw [h3,recover h1] at hh
    exact (List.cons.inj hh).1.symm
  have hle : countIn G S ≤ size (endsIn T) + 1 := by
    apply lenSubset (edgeListNodup _) (r := e::edges (endsIn T))
    intro f hf
    obtain ⟨hg',h1,h2⟩ := (memEdges _).mp hf
    rw [List.mem_cons,memEdges]
    by_cases hfe : f = e
    · exact Or.inl hfe
    have hx' : ¬ incident f e.val.1 := fun i => hfe (heq hg' hx (Or.inl rfl) i)
    have hy' : ¬ incident f e.val.2 := fun i => hfe (heq hg' hy (Or.inr rfl) i)
    right
    unfold incident at hx' hy'
    unfold endsIn T without
    grind
  rw [cliqueCount,ht,show chooseTwo 2 = 1 by decide] at hle
  omega

theorem sixTen (hc : critical c a b 6) (hr : rep c G) (hp : rim G P 6)
    (hb : component G (allV n) (verts P)) : HasRainbowCopy c [12] := by
  have hn : n = 14 := hc.2.2.2.2.1
  have hu : size G = 48 := by rw [repSize hr,hc.2.2.2.2.2.1,hn];decide
  have hcard : card (verts P) = 10 := (cardList hp.1.2.1).trans hp.2
  have ho : card (outside (verts P)) = 4 := by have := cardOutside (verts P);omega
  have hd : missing G (verts P) ≤ 5 := by
    have h := componentSizeSplit hb
    have hle : countIn G (outside (verts P)) ≤ chooseTwo (card (outside (verts P))) := by
      rw [← cliqueCount]
      exact sizeMono (fun _ h => h.2)
    rw [ho,show chooseTwo 4 = 6 by decide] at hle
    rw [missing,hcard,show chooseTwo 10 = 45 by decide]
    omega
  have hout : 3 ≤ countIn G (outside (verts P)) := by
    have h := componentSizeSplit hb
    have hle : countIn G (verts P) ≤ chooseTwo (card (verts P)) := by
      rw [← cliqueCount]
      exact sizeMono (fun _ h => h.2)
    rw [hcard,show chooseTwo 10 = 45 by decide] at hle
    omega
  obtain ⟨y,hy,hd'⟩ := degreeTwoOnFour ho hout
  obtain ⟨v,hv⟩ := hb.2.1.1
  obtain ⟨e,he⟩ := pairExists (show y ≠ v from fun h => hy (h ▸ hv))
  obtain ⟨Q,hq,hperm⟩ := tenSurvives hr hp hd e
  obtain ⟨x,hx,hxy⟩ := survivingNeighbor hr hb hy hd' e
  rw [← hperm] at hx hy hv
  have hp' := attachTwice hq.1 hx hy hv hxy ⟨e,by simp [he],Or.inl rfl⟩
  rw [hq.2] at hp'
  exact repCopy (exchange hr e) (copyPath hp')

-- Restrict the path extremal theorem to an arbitrary vertex set.
theorem pathFromExtremal {S : VSet n} {k : Nat} (h : exPath (card S) k < countIn G S) :
    hasPath G S k := by
  let f : Fin (card S) → Fin n := (vertices S).get
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j he
    have h₁ : (vertices S)[i.val]? = some (f i) := List.getElem?_eq_getElem i.isLt
    have h₂ : (vertices S)[j.val]? = some (f j) := List.getElem?_eq_getElem j.isLt
    rw [he] at h₁
    exact Fin.ext (indexUnique (distinctVertices S) h₁ h₂)
  have hpair (e : Edge (card S)) : ∃ d, edgeBetween (f e.val.1) (f e.val.2) = [d] :=
    pairExists (fun he => Nat.ne_of_lt e.property (congrArg Fin.val (hinj _ _ he)))
  let g := fun e => Classical.choose (hpair e)
  let R : Graph (card S) := fun e => G (g e)
  have hg (e : Edge (card S)) : edgeBetween (f e.val.1) (f e.val.2) = [g e] :=
    Classical.choose_spec (hpair e)
  have hle : countIn G S ≤ size R := by
    unfold size
    rw [← List.length_map (f := g)]
    apply lenSubset (edgeListNodup _)
    intro d hd
    obtain ⟨hd',hx,hy⟩ := (memEdges _).mp hd
    obtain ⟨i,hi⟩ : ∃ i, f i = d.val.1 := List.mem_iff_get.mp (vertexMem.mpr hx)
    obtain ⟨j,hj⟩ : ∃ j, f j = d.val.2 := List.mem_iff_get.mp (vertexMem.mpr hy)
    have hne : d.val.1 ≠ d.val.2 := fun eq => Nat.ne_of_lt d.property (congrArg Fin.val eq)
    obtain ⟨e,he⟩ := pairExists (show i ≠ j from fun h => hne (hi.symm.trans ((congrArg f h).trans hj)))
    have he' : e ∈ edgeBetween i j := by simp [he]
    have hsel : g e = d := by
      have hmem : g e ∈ edgeBetween (f e.val.1) (f e.val.2) := by simp [hg]
      have hends := pairVertices hmem
      have hends' := pairVertices he'
      have h₁ := (g e).property
      have h₂ := d.property
      apply Subtype.ext
      apply Prod.ext <;> grind
    exact List.mem_map.mpr ⟨e,(memEdges _).mpr (show G (g e) by rw [hsel];exact hd'),hsel⟩
  have hp : hasPath R (allV _) k := by
    apply Classical.byContradiction
    intro hno
    have he := Nat.le_refl (exPath (card S) k)
    unfold exPath maxUpTo at he
    have hcap : size R ≤ card S * card S := by
      have hsize : size R ≤ size (complete _) :=
        lenSubset (edgeListNodup _) (fun d _ => (memEdges d).mpr trivial)
      rw [completeCount] at hsize
      have := twiceChoose (card S)
      omega
    have hmax := ((scanBound _ _ _ _).mp he).2 _ (List.mem_range.mpr (Nat.lt_succ_of_le hcap))
      ⟨R,rfl,hno⟩
    exact Nat.not_le_of_gt h (Nat.le_trans hle hmax)
  obtain ⟨W,hw,hl⟩ := hp
  refine ⟨W.map f,⟨by simp [hw.1],mappedDistinct hw.2.1 (fun i _ j _ => hinj i j),?_,?_⟩,
    by rw [List.length_map,hl]⟩
  · intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact vertexMem.mp (List.get_mem _ _)
  · apply linkOfIndex
    intro i u v hu hv
    rw [List.getElem?_map,Option.map_eq_some_iff] at hu hv
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    obtain ⟨e,he,hR⟩ := indexAdj hw.2.2.2 hw.2.1 hx hy
    have ha : adj G (f e.val.1) (f e.val.2) := ⟨g e,by simp [hg],hR⟩
    rcases pairVertices he with h'|h' <;> rw [h'.1,h'.2] at ha
    · exact ha
    exact adjSym ha

theorem degreeCapEdges {S : VSet n} {d : Nat} (hd : ∀ v, S v → deg G v ≤ d) :
    2 * countIn G S ≤ card S * d := by
  let F := edges (induced G S)
  let X := F.map (fun e => (e.val.1,e))
  let Y := F.map (fun e => (e.val.2,e))
  let I := fun v => (edges (fun e => G e ∧ incident e v)).map (fun e => (v,e))
  have h₁ : (X ++ Y).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨mappedDistinct (edgeListNodup _) (fun _ _ _ _ he => congrArg Prod.snd he),
      mappedDistinct (edgeListNodup _) (fun _ _ _ _ he => congrArg Prod.snd he),?_⟩
    intro a ha b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
    intro h
    have he : e = g := congrArg Prod.snd h
    subst g
    exact Nat.ne_of_lt e.property (congrArg Fin.val (congrArg Prod.fst h))
  have h₂ (l : WalkList n) (hl : inside (verts l) S) : (l.flatMap I).length ≤ l.length * d := by
    induction l with
    | nil => simp
    | cons v l ih =>
      have h := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      have hv := Nat.le_trans (incidentBound G v) (hd v (hl v (by simp [verts])))
      have hi : (I v).length ≤ d := by unfold I;rw [List.length_map];exact hv
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have h₃ : (X ++ Y).length ≤ ((vertices S).flatMap I).length := by
    apply lenSubset h₁
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      have h := (memEdges _).mp he
      exact List.mem_flatMap.mpr ⟨_,vertexMem.mpr h.2.1,
        List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨h.1,Or.inl rfl⟩,rfl⟩⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have h := (memEdges _).mp he
    exact List.mem_flatMap.mpr ⟨_,vertexMem.mpr h.2.2,
      List.mem_map.mpr ⟨e,(memEdges _).mpr ⟨h.1,Or.inr rfl⟩,rfl⟩⟩
  have h := Nat.le_trans h₃ (h₂ _ (fun _ hv => vertexMem.mp hv))
  unfold X Y at h
  rw [List.length_append,List.length_map,List.length_map] at h
  rw [Nat.two_mul]
  exact h

theorem edgeCountAfterRemoval {S : VSet n} {x : Fin n} (hx : S x) :
    countIn G S < countIn G (without S x) + card S := by
  let H := induced G S
  have hi : inside (neighbors H x) S := by
    rintro y ⟨e,he,_,h⟩
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact h.1
    exact h.2
  have hdeg : deg H x < card S := cardStrict hi hx (fun h => adjNe h rfl)
  have h := incidentBound H x
  have heq : countIn G S = countIn G (without S x) + size (fun e => H e ∧ incident e x) := by
    apply splitSize
    · intro e
      unfold H induced endsIn without incident
      grind
    · intro e
      unfold H induced endsIn without incident
      grind
  omega

theorem prependAtHighVertex {S U : VSet n} {v : Fin n} {k : Nat} {H : Graph n}
    (hp : hasPath G S k) (hk : 2 ≤ k) (hs : inside S U) (hv : U v) (hn : ¬ S v)
    (had : ∀ x y, S x → S y → x ≠ y → adj G v x ∨ adj G v y)
    (hkeep : subgraph (induced G U) H) :
    ∃ Q, pathOn H U Q ∧ Q.head? = some v ∧ Q.length = k+1 := by
  obtain ⟨W,hw,hl⟩ := hp
  have hx := List.head?_eq_some_head hw.1
  have hy := List.getLast?_eq_some_getLast hw.1
  generalize W.head hw.1 = x at hx
  generalize W.getLast hw.1 = y at hy
  have hne : x ≠ y := by
    intro h
    subst y
    rw [List.head?_eq_getElem?] at hx
    rw [List.getLast?_eq_getElem?] at hy
    have := indexUnique hw.2.1 hx hy
    omega
  have help (R : WalkList n) (z : Fin n) (hr : pathOn G S R) (hl' : R.length = k)
      (hh : R.head? = some z) (hz : adj G v z) :
      ∃ Q, pathOn H U Q ∧ Q.head? = some v ∧ Q.length = k+1 := by
    have h := pathPrepend (pathWiden hr hs) hh hz hv (fun h => hn (hr.2.2.1 v h))
    refine ⟨v::R,⟨h.1,h.2.1,h.2.2.1,?_⟩,rfl,by simp [hl']⟩
    intro e he
    exact hkeep e ⟨h.2.2.2 e he,h.2.2.1 _ (pathEnds he _ (Or.inl rfl)),
      h.2.2.1 _ (pathEnds he _ (Or.inr rfl))⟩
  rcases had x y (hw.2.2.1 _ (List.mem_of_head? hx)) (hw.2.2.1 _ (List.mem_of_getLast? hy))
      hne with h|h
  · exact help W x hw hl hx h
  exact help _ y (pathReverse hw) (by simp [hl]) (by rw [List.head?_reverse,hy]) h

theorem sixEleven (hc : critical c a b 6) (hr : rep c G)
    {B : VSet n} (hb : component G (allV n) B) (hs : card B = 11) :
    clique G (outside B) ∧ countIn G B = 45 ∧ HasRainbowCopy c [12] := by
  have hn : n = 14 := hc.2.2.2.2.1
  have hu : size G = 48 := by rw [repSize hr,hc.2.2.2.2.2.1,hn];decide
  have ho : card (outside B) = 3 := by have := cardOutside B;omega
  have hd' : 2 ≤ minDeg G := (criticalDegree hc).2.2.1 G hr
  have hadj (x y : Fin n) (hx : ¬ B x) (hy : ¬ B y) (hne : x ≠ y) : adj G x y := by
    have hi : inside (neighbors G x) (without (outside B) x) := fun z h =>
      ⟨fun h' => hx (hb.2.2 _ _ h' trivial (adjSym h)),(adjNe h).symm⟩
    apply Classical.byContradiction
    intro h
    have h1 := cardStrict hi (x := y) ⟨hy,hne.symm⟩ h
    have h2 := removeOneCard (X := outside B) hx
    have h3 : 2 ≤ card (neighbors G x) := Nat.le_trans hd' (minAt G x)
    omega
  have hcl : clique G (outside B) := by
    intro e he
    have hne : e.val.1 ≠ e.val.2 := fun h => Nat.ne_of_lt e.property (congrArg Fin.val h)
    exact edgeOfAdj (hadj _ _ he.1 he.2 hne) e (by simp [onEdges,edgeBetween,e.property])
  have he : countIn G B = 45 := by
    have h : induced G (outside B) = endsIn (outside B) :=
      funext fun e => propext ⟨And.right,fun h => ⟨hcl e h,h⟩⟩
    have h' := componentSizeSplit hb
    unfold countIn at h'
    rw [h,cliqueCount,ho,show chooseTwo 3 = 3 by decide] at h'
    unfold countIn;omega
  refine ⟨hcl,he,?_⟩
  obtain ⟨v,hv,hdeg⟩ : ∃ v, B v ∧ 9 ≤ deg G v := by
    apply Classical.byContradiction
    intro h
    have hcap := degreeCapEdges (G := G) (S := B) (d := 8) (fun v hv =>
      Nat.le_of_not_gt (fun h' => h ⟨v,hv,h'⟩))
    omega
  have hhit (x y : Fin n) (hx : without B v x) (hy : without B v y) (hne : x ≠ y) :
      adj G v x ∨ adj G v y := by
    by_cases h : adj G v x
    · exact Or.inl h
    right
    apply Classical.byContradiction
    intro h'
    have hi : inside (neighbors G v) (without (without B v) x) := by
      intro z hz
      exact ⟨⟨hb.2.2 _ _ hv trivial hz,(adjNe hz).symm⟩,fun eq => h (eq ▸ hz)⟩
    have hlt := cardStrict hi (x := y) ⟨hy,hne.symm⟩ h'
    change deg G v < _ at hlt
    have := removeOneCard hx
    have := removeOneCard hv
    omega
  obtain ⟨y,hy⟩ := cardPos (S := outside B) (by omega)
  obtain ⟨e,hye⟩ := pairExists (show y ≠ v from fun h => hy (h ▸ hv))
  obtain ⟨f,hf,hcf⟩ := hr.2 e
  let H := swapIn c G e
  have hyv : adj H y v := ⟨e,by simp [hye],Or.inl rfl⟩
  have hstay (d : Edge n) (hg : G d) (hne : d ≠ f) : H d :=
    Or.inr ⟨hg,fun h => hne (repInject hr.1 hg hf (h.trans hcf.symm))⟩
  have h10 : card (without B v) = 10 := by have := removeOneCard hv;omega
  have h35 : 35 ≤ countIn G (without B v) := by have := edgeCountAfterRemoval (G := G) hv;omega
  apply repCopy (exchange hr e)
  apply copyPath
  by_cases hfin : endsIn B f
  · -- Delete v and one endpoint t of f distinct from v. This works whether
    -- or not f is incident to v, since ex(9,P₈) = 22 < 26.
    obtain ⟨t,ht,hft⟩ : ∃ t, without B v t ∧ incident f t := by
      by_cases h : f.val.1 = v
      · have hne : f.val.2 ≠ f.val.1 := fun he =>
          Nat.ne_of_lt f.property (congrArg Fin.val he.symm)
        exact ⟨_,⟨hfin.2,by rw [← h];exact hne⟩,Or.inr rfl⟩
      exact ⟨_,⟨hfin.1,h⟩,Or.inl rfl⟩
    let S := without (without B v) t
    have h9 : card S = 9 := by unfold S;have := removeOneCard ht;omega
    have h26 : 26 ≤ countIn G S := by
      unfold S;have := edgeCountAfterRemoval (G := G) ht;omega
    have hp : hasPath G S 8 := pathFromExtremal (by rw [h9,pathSmallValues.2.2];omega)
    have hkeep : subgraph (induced G (without B t)) H := by
      intro d hd
      apply hstay d hd.1
      rintro rfl
      exact hft.elim (fun eq => hd.2.1.2 eq.symm) (fun eq => hd.2.2.2 eq.symm)
    obtain ⟨Q,hq,hh,hl⟩ := prependAtHighVertex hp (by decide)
      (fun _ h => ⟨h.1.1,h.2⟩) ⟨hv,ht.2.symm⟩ (fun h => h.1.2 rfl)
      (fun i j hi hj => hhit i j hi.1 hj.1) hkeep
    have hi : inside (verts Q) B := fun i h => (hq.2.2.1 i h).1
    have hout (i j : Fin n) (hi : ¬ B i) (hj : ¬ B j) (hne : i ≠ j) : adj H i j := by
      obtain ⟨d,hd,hg⟩ := hadj i j hi hj hne
      refine ⟨d,hd,hstay _ hg ?_⟩
      rintro rfl
      exact (pairEnds hd).1.elim (fun eq => hi (eq.symm ▸ hfin.1)) (fun eq => hi (eq.symm ▸ hfin.2))
    have hdy := Nat.le_trans hd' (minAt G y)
    obtain ⟨x,hxy,_⟩ := twoNeighbors (z := y) hdy
    obtain ⟨w,hwy,hwx⟩ := twoNeighbors (z := x) hdy
    have hx : ¬ B x := fun h => hy (hb.2.2 _ _ h trivial (adjSym hxy))
    have hw : ¬ B w := fun h => hy (hb.2.2 _ _ h trivial (adjSym hwy))
    have hqy := pathPrepend (pathWiden hq (T := allV n) (fun _ _ => trivial)) hh hyv trivial
      (fun h => hy (hi _ h))
    have hqx := pathPrepend hqy rfl (hout x y hx hy (adjNe hxy).symm) trivial
      (fun h => (List.mem_cons.mp h).elim (adjNe hxy).symm (fun h => hx (hi _ h)))
    have hqw := pathPrepend hqx rfl (hout w x hw hx hwx) trivial
      (fun h => (List.mem_cons.mp h).elim hwx fun h =>
        (List.mem_cons.mp h).elim (adjNe hwy).symm (fun h => hw (hi _ h)))
    exact ⟨_,hqw,by simp [hl]⟩
  have hp : hasPath G (without B v) 9 := pathFromExtremal (by rw [h10,pathSmallValues.1];omega)
  have hkeep : subgraph (induced G B) H :=
    fun d hd => hstay d hd.1 (fun eq => hfin (eq ▸ hd.2))
  obtain ⟨Q,hq,hh,hl⟩ := prependAtHighVertex hp (by decide)
    (fun _ h => h.1) hv (fun h => h.2 rfl) hhit hkeep
  obtain ⟨x,hx,hxy⟩ := survivingNeighbor hr hb hy (Nat.le_trans hd' (minAt G y)) e
  have hqy := pathPrepend (pathWiden hq (T := allV n) (fun _ _ => trivial)) hh hyv trivial
    (fun h => hy (hq.2.2.1 _ h))
  have hqx := pathPrepend hqy rfl hxy trivial
    (fun h => (List.mem_cons.mp h).elim (adjNe hxy) (fun h => hx (hq.2.2.1 _ h)))
  exact ⟨_,hqx,by simp [hl]⟩

end
end Papers.arxiv_2612_35802
