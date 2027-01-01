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

public import Papers.arxiv_2612_35802.RimTools

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n : Nat} {G : Graph n} {S : VSet n}

/- The two-path case of Menger. Minimize the common suffix of two
   paths. Bypassing their meeting point either shortens this suffix or
   gives two disjoint paths. -/
section Vine
variable {L R : VSet n} {x y z : Fin n} {P Q U T : WalkList n}

/-- A path in S from a vertex of L to x. -/
def vineArm (G : Graph n) (S L : VSet n) (x : Fin n) (P : WalkList n) :=
  pathOn G S P ∧ (∃ a, P.head? = some a ∧ L a) ∧ P.getLast? = some x

theorem vinePrefix (hp : pathOn G S (P++Q)) (hne : P ≠ []) : pathOn G S P :=
  ⟨hne,(List.nodup_append.mp hp.2.1).1,fun _ h => hp.2.2.1 _ (List.mem_append.mpr (.inl h)),
    (linkSplit (G := G) (P := P) hp.2.2.2).1⟩

theorem vineArmCut (hp : vineArm G S L x P) (hy : y ∈ P) :
    ∃ U, vineArm G S L y U ∧ U ⊆ P ∧ (y ≠ x → x ∉ U) := by
  obtain ⟨A,B,he⟩ := List.mem_iff_append.mp hy
  have hh : P = (A ++ [y]) ++ B := by simp [he]
  rw [hh] at hp ⊢
  have hn : A++[y] ≠ [] := by simp
  refine ⟨A++[y],⟨vinePrefix hp.1 hn,?_,by simp⟩,List.subset_append_left _ _,?_⟩
  · obtain ⟨a,ha,h⟩ := hp.2.1
    rw [List.head?_append,List.head?_eq_some_head hn] at ha
    exact ⟨a,(List.head?_eq_some_head hn).trans (by simpa using ha),h⟩
  intro hne hx
  have hl := hp.2.2
  by_cases h : B = []
  · simp [h] at hl
    exact hne hl
  rw [List.getLast?_append,List.getLast?_eq_some_getLast h] at hl
  have hx' : x ∈ B := List.mem_of_getLast? ((List.getLast?_eq_some_getLast h).trans (by simpa using hl))
  exact (List.nodup_append.mp hp.1.2.1).2.2 _ hx _ hx' rfl

theorem vineArmAppend (hp : vineArm G S L x P) (ht : pathOn G S (x::T))
    (ha : apart (verts P) (verts T)) (he : (x::T).getLast? = some y) :
    vineArm G S L y (P++T) := by
  obtain ⟨h,⟨a,hh,hL⟩,hl⟩ := hp
  refine ⟨⟨by simp [h.1],List.nodup_append.mpr ⟨h.2.1,(List.nodup_cons.mp ht.2.1).2,
    by rintro i hi j hj rfl; exact ha _ hi hj⟩,?_,?_⟩,
    ⟨a,by simp [List.head?_append,hh],hL⟩,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (h.2.2.1 _) (fun h' => ht.2.2.1 _ (List.mem_cons_of_mem _ h'))
  · cases T with
    | nil => simpa using (show subgraph (pathGraph P) G from h.2.2.2)
    | cons v t =>
      exact linkJoin h.2.2.2 (linkSplit (G := G) (P := [x]) ht.2.2.2).2 hl rfl
        (indexAdj (P := x::v::t) (i := 0) ht.2.2.2 ht.2.1 rfl rfl)
  · cases T with
    | nil => simpa [hl] using he
    | cons v t =>
      have ht' : (v::t).getLast? = some y := he
      simp [List.getLast?_append,ht']

/-- Two arms meeting only at x and a disjoint continuation from x to R. -/
def vineFork (G : Graph n) (S L R : VSet n) (x : Fin n) (P Q T : WalkList n) :=
  vineArm G S L x P ∧ vineArm G S L x Q ∧ (∀ z ∈ P, z ∈ Q → z = x) ∧
  pathOn G S (x::T) ∧ (∃ y, (x::T).getLast? = some y ∧ R y) ∧
  apart (verts P) (verts T) ∧ apart (verts Q) (verts T)

/-- An arm to z that avoids one of the two initial arms and meets the tail only at z if at all. -/
def vineReach (G : Graph n) (S L : VSet n) (P Q T : WalkList n) (z : Fin n) :=
  ∃ U, vineArm G S L z U ∧ (apart (verts U) (verts P) ∨ apart (verts U) (verts Q)) ∧
    ∀ y ∈ U, y ∈ T → y = z

theorem vineNoShorter (hp : vineArm G S L x P) (ht : pathOn G S (x::T))
    (hr : ∃ y, (x::T).getLast? = some y ∧ R y) (ha : apart (verts P) (verts T))
    (hu : vineArm G S L z U) (hup : apart (verts U) (verts P))
    (hut : ∀ y ∈ U, y ∈ T → y = z) (hz : z ∈ T) :
    ∃ W V, V.length < T.length ∧ vineFork G S L R z U W V := by
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hz
  have hh : x::(A++z::B) = (x::(A++[z]))++B := by simp
  have hn := (List.nodup_append.mp (show ((x::(A++[z]))++B).Nodup from hh ▸ ht.2.1)).2.2
  have ht' := vinePrefix (show pathOn G S ((x::(A++[z]))++B) by rw [←hh];exact ht)
    (by simp : x::(A++[z]) ≠ [])
  have sub : A++[z] ⊆ A++z::B := by intro a h; simp at h ⊢; grind
  have hW := vineArmAppend hp ht' (fun i hi hi' => ha i hi (sub hi')) (y := z)
    (by change ((x::A)++[z]).getLast? = some z; rw [List.getLast?_append]; simp)
  refine ⟨_,B,by simp;omega,hu,hW,?_,?_,?_,?_,?_⟩
  · intro a h h'
    exact hut a h (sub ((List.mem_append.mp h').resolve_left (hup a h)))
  · have he : x::(A++z::B) = (x::A)++z::B := rfl
    rw [he] at ht
    exact ⟨by simp,(List.nodup_append.mp ht.2.1).2.1,fun _ h =>
      ht.2.2.1 _ (List.mem_append.mpr (.inr h)),(linkSplit (G := G) (P := x::A) ht.2.2.2).2⟩
  · obtain ⟨y,hl,hy⟩ := hr
    refine ⟨y,?_,hy⟩
    rw [show x::(A++z::B) = (x::A)++z::B from rfl,List.getLast?_append,
      List.getLast?_eq_some_getLast (by simp : z::B ≠ [])] at hl
    exact (List.getLast?_eq_some_getLast (by simp : z::B ≠ [])).trans (by simpa using hl)
  · intro a h h'
    have := hut a h (by simp [show a ∈ B from h'])
    exact hn z (by simp) a h' this.symm
  · intro a h h'
    rcases List.mem_append.mp h with h|h
    · exact ha _ h (by simp [verts,show a ∈ B from h'])
    exact hn _ (List.mem_cons_of_mem _ h) _ h' rfl

theorem vineTrimReach (hp : vineArm G S L x P) (hq : vineArm G S L x Q)
    (hh : ∀ v ∈ P, v ∈ Q → v = x) (ha : apart (verts P) (verts T))
    (hb : apart (verts Q) (verts T)) (hz : z ≠ x) (hm : z ∈ P ∨ z ∈ Q) :
    vineReach G S L P Q T z := by
  rcases hm with hm|hm
  · obtain ⟨U,hu,hs,hn⟩ := vineArmCut hp hm
    exact ⟨U,hu,.inr (fun i hi hi' => hn hz (hh i (hs hi) hi' ▸ hi)),
      fun _ hi hi' => False.elim (ha _ (hs hi) hi')⟩
  obtain ⟨U,hu,hs,hn⟩ := vineArmCut hq hm
  exact ⟨U,hu,.inl (fun i hi hi' => hn hz (hh i hi' (hs hi) ▸ hi)),
    fun _ hi hi' => False.elim (hb _ (hs hi) hi')⟩

theorem vineGrow (hu : vineReach G S L P Q T z) (hz : z ∉ T)
    (hy : S y) (h : adj G z y) (hp : y ∉ P) (hq : y ∉ Q) :
    vineReach G S L P Q T y := by
  obtain ⟨U,hU,hd,ht⟩ := hu
  have hi : ∀ v ∈ U, v ∉ T := fun v hv hi => hz (ht v hv hi ▸ hi)
  by_cases hm : y ∈ U
  · obtain ⟨A,hA,hs,_⟩ := vineArmCut hU hm
    exact ⟨A,hA,hd.imp (fun h _ hv => h _ (hs hv)) (fun h _ hv => h _ (hs hv)),
      fun _ hv ht => False.elim (hi _ (hs hv) ht)⟩
  obtain ⟨a,he,ha⟩ := hU.2.1
  refine ⟨U++[y],⟨pathSnoc hU.1 hU.2.2 h hy hm,⟨a,by simp [List.head?_append,he],ha⟩,
    by simp⟩,?_,?_⟩
  · unfold apart verts at *
    simp only [List.mem_append,List.mem_singleton]
    grind
  · intro v hv ht'
    exact List.mem_singleton.mp ((List.mem_append.mp hv).resolve_left (fun hv => hi _ hv ht'))

theorem vineOther (h : 2 ≤ card L) (x : Fin n) : ∃ y, L y ∧ y ≠ x := by
  apply Classical.byContradiction
  intro hn
  have : card L ≤ 1 := lenSubset (distinctVertices L) (r := [x])
    fun y hy => List.mem_singleton.mpr (Classical.byContradiction (fun h => hn ⟨y,vertexMem.mp hy,h⟩))
  omega

theorem twoVines {L R : VSet n} (hc : twoConnected G S) (hl : inside L S) (hr : inside R S)
    (ha : apart L R) (hL : 2 ≤ card L) (hR : 2 ≤ card R) :
    ∃ a b c d P Q, pathOn G S P ∧ P.head? = some a ∧ P.getLast? = some b ∧ L a ∧ R b ∧
      pathOn G S Q ∧ Q.head? = some c ∧ Q.getLast? = some d ∧ L c ∧ R d ∧ apart (verts P) (verts Q) := by
  apply Classical.byContradiction
  intro hno
  have aux {x : Fin n} {P Q T : WalkList n} (hf : vineFork G S L R x P Q T) : False := by
    induction hlen : T.length using Nat.strongRecOn generalizing x P Q T with
    | ind k ih =>
      obtain ⟨hp,hq,hh,ht,htR,ha',hb'⟩ := hf
      have hs : S x := ht.2.2.1 _ (by simp [verts])
      have hshort (z) (hz : vineReach G S L P Q T z) : z ∉ T := by
        intro hzt
        obtain ⟨U,hu,hd,hU⟩ := hz
        rcases hd with hd|hd
        · obtain ⟨W,V,hV,hf⟩ := vineNoShorter hp ht htR ha' hu hd hU hzt
          exact ih V.length (by omega) hf rfl
        · obtain ⟨W,V,hV,hf⟩ := vineNoShorter hq ht htR hb' hu hd hU hzt
          exact ih V.length (by omega) hf rfl
      obtain ⟨a,hLa,hax⟩ := vineOther hL x
      have hstart : vineReach G S L P Q T a := by
        by_cases hm : a ∈ P ∨ a ∈ Q
        · exact vineTrimReach hp hq hh ha' hb' hax hm
        exact ⟨[a],⟨pathSingleton G (hl _ hLa),⟨a,rfl,hLa⟩,rfl⟩,
          .inl (by simp [apart,verts];grind),by simp⟩
      have hreach := propagate (hc.2.2 x hs) (x := a) ⟨hl _ hLa,hax⟩ hstart (by
        intro i j hi _ hj hij
        by_cases hm : j ∈ P ∨ j ∈ Q
        · exact vineTrimReach hp hq hh ha' hb' hj.2 hm
        exact vineGrow hi (hshort i hi) hj.1 hij (fun h => hm (.inl h)) (fun h => hm (.inr h)))
      obtain ⟨b,hb,hbx⟩ := vineOther hR x
      have hz := hreach b ⟨hr _ hb,hbx⟩
      have hbt := hshort b hz
      obtain ⟨U,⟨hU,⟨a,he,hL'⟩,hu⟩,hd,ht'⟩ := hz
      obtain ⟨d,hend,hdR⟩ := htR
      have finish {V} (hv : vineArm G S L x V) (hav : apart (verts V) (verts T))
          (huv : apart (verts U) (verts V)) : False := by
        obtain ⟨hV,⟨c,hc',hL''⟩,hlast⟩ := vineArmAppend hv ht hav hend
        refine hno ⟨a,b,c,d,U,V++T,hU,he,hu,hL',hb,hV,hc',hlast,hL'',hdR,?_⟩
        intro v hv h
        have hh' := (List.mem_append.mp h).resolve_left (huv _ hv)
        exact hbt (ht' _ hv hh' ▸ hh')
      exact hd.elim (finish hp ha') (finish hq hb')
  obtain ⟨x,hx⟩ := cardPos (S := L) (by omega)
  obtain ⟨y,hy⟩ := cardPos (S := R) (by omega)
  have hne : x ≠ y := fun he => ha _ hx (he.symm ▸ hy)
  obtain ⟨P,hp,hh,hl'⟩ := hc.2.1.2 x y (hl _ hx) (hr _ hy)
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp hh
  have hh' : vineArm G S L x [x] := ⟨pathSingleton G (hl _ hx),⟨x,rfl,hx⟩,rfl⟩
  have hh'' : apart (verts [x]) (verts T) := by
    simpa [apart,verts] using (List.nodup_cons.mp hp.2.1).1
  exact aux ⟨hh',hh',by simp,hp,⟨y,hl',hy⟩,hh'',hh''⟩

end Vine

/-- A path from L to R whose only vertices in those sets are its indicated endpoints. -/
def vineLink (G : Graph n) (S L R : VSet n) (a b : Fin n) (P : WalkList n) :=
  pathOn G S P ∧ P.head? = some a ∧ P.getLast? = some b ∧ L a ∧ R b ∧
    (∀ z ∈ P, L z → z = a) ∧ (∀ z ∈ P, R z → z = b)

theorem vineReversePath {P : WalkList n} (hp : pathOn G S P) :
    pathOn G S P.reverse :=
  ⟨by simpa using hp.1,(List.reverse_perm _).symm.nodup hp.2.1,
    fun _ h => hp.2.2.1 _ (List.mem_reverse.mp h),linkReverse hp.2.2.2 hp.2.1⟩

theorem vineReverse {L R : VSet n} {a b : Fin n} {P : WalkList n}
    (hp : vineLink G S L R a b P) : vineLink G S R L b a P.reverse := by
  obtain ⟨h,hl,hr,ha,hb,hL,hR⟩ := hp
  exact ⟨vineReversePath h,by rw [List.head?_reverse,hr],by rw [List.getLast?_reverse,hl],
    hb,ha,fun z hz => hR z (List.mem_reverse.mp hz),fun z hz => hL z (List.mem_reverse.mp hz)⟩

theorem vineFirst {X : VSet n} {P : WalkList n} (h : ∃ x ∈ P, X x) :
    ∃ U x V, P = U ++ x::V ∧ X x ∧ ∀ z ∈ U, ¬ X z := by
  induction P with
  | nil => simp at h
  | cons y P ih =>
    by_cases hy : X y
    · exact ⟨[],y,P,rfl,hy,by simp⟩
    obtain ⟨w,hw,hw'⟩ := h
    have hwP := (List.mem_cons.mp hw).resolve_left (fun h => hy (h ▸ hw'))
    obtain ⟨U,x,V,rfl,hx,hu⟩ := ih ⟨w,hwP,hw'⟩
    refine ⟨y::U,x,V,rfl,hx,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hy
    exact hu z hz

theorem vineCut {X : VSet n} {P : WalkList n} {a : Fin n}
    (hp : pathOn G S P) (ha : P.head? = some a) (hx : ∃ x ∈ P, X x) :
    ∃ Q b, pathOn G S Q ∧ Q.head? = some a ∧ Q.getLast? = some b ∧ X b ∧
      (∀ z ∈ Q, X z → z = b) ∧ inside (verts Q) (verts P) := by
  obtain ⟨U,b,V,rfl,hb,hu⟩ := vineFirst hx
  have h' : pathOn G S ((U ++ [b]) ++ V) := by rw [List.append_assoc];exact hp
  have hi : inside (verts (U ++ [b])) (verts (U ++ b::V)) := by
    intro z hz
    rw [verts,List.mem_append]
    exact (List.mem_append.mp hz).imp_right (fun h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
  refine ⟨U ++ [b],b,⟨by simp,(List.nodup_append.mp h'.2.1).1,
    fun z hz => hp.2.2.1 _ (hi z hz),(linkSplit (G := G) (P := U ++ [b]) (Q := V) h'.2.2.2).1⟩,
    ?_,by simp [List.getLast?_append],hb,?_,hi⟩
  · simpa [List.head?_append] using ha
  · intro z hz h
    exact List.mem_singleton.mp ((List.mem_append.mp hz).resolve_left (fun h' => hu z h' h))

theorem vineNormalize {L R : VSet n} {a b : Fin n} {P : WalkList n}
    (hp : pathOn G S P) (ha : P.head? = some a) (hb : P.getLast? = some b) (hl : L a) (hr : R b) :
    ∃ x y Q, vineLink G S L R x y Q ∧ inside (verts Q) (verts P) := by
  obtain ⟨U,y,hu,hu₁,hu₂,hy,hr',hi⟩ := vineCut (X := R) hp ha ⟨_,List.mem_of_getLast? hb,hr⟩
  obtain ⟨V,x,hv,hv₁,hv₂,hx,hl',hj⟩ := vineCut (X := L) (vineReversePath hu)
    (by rw [List.head?_reverse,hu₂]) ⟨_,List.mem_reverse.mpr (List.mem_of_head? hu₁),hl⟩
  have hsub : inside (verts V) (verts U) := fun z h => List.mem_reverse.mp (hj z h)
  exact ⟨x,y,V.reverse,vineReverse (G := G) (S := S) (P := V) (L := R) (R := L)
    ⟨hv,hv₁,hv₂,hy,hx,fun z hz => hr' z (hsub z hz),hl'⟩,
    fun z h => hi z (hsub z (List.mem_reverse.mp h))⟩

theorem vineSpliceEdges (U : WalkList n) (x : Fin n) (Y : WalkList n) :
    pathEdges (U ++ x::Y) = pathEdges (U ++ [x]) ++ pathEdges (x::Y) := by
  induction U with
  | nil => simp [pathEdges]
  | cons a U ih =>
    cases U with
    | nil => simp [pathEdges]
    | cons b U =>
      simp only [List.cons_append,pathEdges,List.append_assoc]
      exact congrArg (edgeBetween a b ++ ·) ih

theorem vineEnd {U V : WalkList n} {x b : Fin n}
    (h : (U ++ x::V).getLast? = some b) : (x::V).getLast? = some b := by
  rw [List.getLast?_append,List.getLast?_cons] at h
  rw [List.getLast?_cons]
  exact h

-- Follow T up to its first contact with P, then follow P to its right end.
theorem vineSplice {L R : VSet n} {a b i j x : Fin n} {U V X Y : WalkList n}
    (ht : vineLink G S L R i j (U ++ x::V)) (hp : vineLink G S L R a b (X ++ x::Y))
    (hd : apart (verts U) (verts (X ++ x::Y))) : vineLink G S L R i b (U ++ x::Y) := by
  obtain ⟨ht,h₁,h₂,hi,_,htl,htr⟩ := ht
  obtain ⟨hp,h₃,h₄,_,hb,hpl,hpr⟩ := hp
  have htu := List.nodup_append.mp ht.2.1
  have hpy := List.nodup_append.mp hp.2.1
  have hle (z : Fin n) (hz : z ∈ U) : z ∈ U ++ x::V := List.mem_append_left _ hz
  have hre (z : Fin n) (hz : z ∈ x::Y) : z ∈ X ++ x::Y := List.mem_append_right _ hz
  have hnodup : (U ++ x::Y).Nodup := List.nodup_append.mpr
    ⟨htu.1,hpy.2.1,fun z hz w hw eq => hd z hz (hre z (eq.symm ▸ hw))⟩
  refine ⟨⟨by simp,hnodup,?_,?_⟩,?_,?_,hi,hb,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact ht.2.2.1 _ (hle z h)
    exact hp.2.2.1 _ (hre z h)
  · have htu' : linked G ((U ++ [x]) ++ V) := by rw [List.append_assoc];exact ht.2.2.2
    have hpre := (linkSplit htu').1
    have hpost := (linkSplit (P := X) (Q := x::Y) (G := G) hp.2.2.2).2
    intro e he
    rw [pathGraph,onEdges,vineSpliceEdges,List.mem_append] at he
    exact he.elim (hpre e) (hpost e)
  · simpa [List.head?_append] using h₁
  · simp [List.getLast?_append,vineEnd h₄]
  · intro z hz h
    rcases List.mem_append.mp hz with h'|h'
    · exact htl z (hle z h') h
    have he := hpl z (hre z h') h
    have hzx : z = x := by
      cases X with
      | nil => exact he.trans (Option.some.inj h₃).symm
      | cons w X =>
        have haw : a = w := (Option.some.inj h₃).symm
        exact (hpy.2.2 a (by simp [haw]) z h' he.symm).elim
    exact htl z (List.mem_append_right _ (List.mem_cons.mpr (Or.inl hzx))) h
  · intro z hz h
    rcases List.mem_append.mp hz with h'|h'
    · have he := htr z (hle z h') h
      exact (htu.2.2 z h' j (List.mem_of_getLast? (vineEnd h₂)) he).elim
    exact hpr z (hre z h') h

theorem vineStart {L R : VSet n} {a b c d i j : Fin n} {P Q T : WalkList n}
    (ht : vineLink G S L R i j T) (hp : vineLink G S L R a b P)
    (hq : vineLink G S L R c d Q) (hd : apart (verts P) (verts Q)) :
    ∃ b' c' d' P' Q', vineLink G S L R i b' P' ∧ vineLink G S L R c' d' Q' ∧
      apart (verts P') (verts Q') ∧ (j = b ∨ j = d → j = b' ∨ j = d') := by
  by_cases hhit : ∃ x ∈ T, x ∈ P ∨ x ∈ Q
  case neg =>
    exact ⟨j,c,d,T,Q,ht,hq,fun z hz h => hhit ⟨z,hz,Or.inr h⟩,fun _ => Or.inl rfl⟩
  obtain ⟨U,x,V,rfl,hx,hpre⟩ := vineFirst (X := fun z => z ∈ P ∨ z ∈ Q) hhit
  have help {p q : WalkList n} {l r : Fin n} (h : vineLink G S L R l r p)
      (hd' : apart (verts p) (verts q)) (hs : x ∈ p) (hu : apart (verts U) (verts p))
      (hv : apart (verts U) (verts q)) :
      ∃ W, vineLink G S L R i r W ∧ apart (verts W) (verts q) := by
    obtain ⟨X,Y,rfl⟩ := List.mem_iff_append.mp hs
    refine ⟨_,vineSplice ht h hu,?_⟩
    intro z hz
    rcases List.mem_append.mp hz with h'|h'
    · exact hv z h'
    exact hd' z (List.mem_append_right _ h')
  have hu : apart (verts U) (verts P) := fun z hz h => hpre z hz (Or.inl h)
  have hv : apart (verts U) (verts Q) := fun z hz h => hpre z hz (Or.inr h)
  rcases hx with hx|hx
  · obtain ⟨W,hw,hw'⟩ := help hp hd hx hu hv
    exact ⟨b,c,d,W,Q,hw,hq,hw',fun h => h⟩
  obtain ⟨W,hw,hw'⟩ := help hq (q := P) (fun z hz h => hd z h hz) hx hv hu
  exact ⟨d,a,b,W,P,hw,hp,hw',fun h => h.symm⟩

theorem vinePair {L R : VSet n} {i j : Fin n} {T : WalkList n} (hc : twoConnected G S)
    (hl : inside L S) (hr : inside R S) (ha : apart L R) (hL : 2 ≤ card L)
    (hR : 2 ≤ card R) (ht : vineLink G S L R i j T) :
    ∃ a b c d P Q, vineLink G S L R a b P ∧ vineLink G S L R c d Q ∧
      apart (verts P) (verts Q) ∧ (i = a ∨ i = c) ∧ (j = b ∨ j = d) := by
  obtain ⟨a,b,c,d,P,Q,hp,h₁,h₂,ha',hb,hq,h₃,h₄,hc',hd,hsep⟩ := twoVines hc hl hr ha hL hR
  obtain ⟨_,_,_,hU,hu⟩ := vineNormalize hp h₁ h₂ ha' hb
  obtain ⟨_,_,_,hV,hv⟩ := vineNormalize hq h₃ h₄ hc' hd
  obtain ⟨_,_,_,_,_,hW,hY,hsep',_⟩ := vineStart ht hU hV
    (fun z hw hy => hsep z (hu z hw) (hv z hy))
  obtain ⟨a',d',c',X,Y,hX,hY',hdis,hkeep⟩ :=
    vineStart (vineReverse ht) (vineReverse hW) (vineReverse hY)
      (fun z hz h => hsep' z (List.mem_reverse.mp hz) (List.mem_reverse.mp h))
  exact ⟨a',j,c',d',X.reverse,Y.reverse,vineReverse hX,vineReverse hY',
    fun z hz h => hdis z (List.mem_reverse.mp hz) (List.mem_reverse.mp h),
    hkeep (Or.inl rfl),Or.inl rfl⟩

section KopylovPath
variable {L R : VSet n} {P Q A B C : WalkList n} {u v i j : Fin n}

theorem kpRight (hp : pathOn G S (A ++ B)) (hn : B ≠ []) : pathOn G S B :=
  ⟨hn,(List.nodup_append.mp hp.2.1).2.1,fun _ h => hp.2.2.1 _ (List.mem_append_right _ h),
    (linkSplit hp.2.2.2).2⟩

theorem kpJoin (ha : pathOn G S A) (hb : pathOn G S B)
    (hl : A.getLast? = some u) (hr : B.head? = some v) (he : adj G u v)
    (hd : apart (verts A) (verts B)) : pathOn G S (A ++ B) := by
  refine ⟨by simp [ha.1],List.nodup_append.mpr ⟨ha.2.1,hb.2.1,?_⟩,?_,
    linkJoin ha.2.2.2 hb.2.2.2 hl hr he⟩
  · rintro z hz _ hz' rfl
    exact hd z hz hz'
  exact fun z hz => (List.mem_append.mp hz).elim (ha.2.2.1 z) (hb.2.2.1 z)

theorem kpClose (hp : pathOn G S P) (hh : P.head? = some u) (hl : P.getLast? = some v)
    (he : adj G v u) (hn : 3 ≤ P.length) : cycleOn G S P := by
  refine ⟨hn,hp.2.1,hp.2.2.1,?_⟩
  unfold cycleGraph
  rw [List.take_one,hh]
  have hu := hp.2.2.1 _ (List.mem_of_head? hh)
  exact linkJoin (P := P) (Q := [u]) hp.2.2.2 (pathSingleton G hu).2.2.2 hl rfl he

theorem kpDegree (G : Graph n) (P : WalkList n) (u : Fin n) :
    degreeIn G (verts P) u ≤ hits (neighbors G u) P := by
  apply lenSubset (distinctVertices (neighbors (induced G (verts P)) u))
  intro v hv
  obtain ⟨e,he,hg,ht⟩ := vertexMem.mp hv
  have h : v ∈ P := by
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact ht.1
    exact ht.2
  exact List.mem_filter.mpr ⟨h,decide_eq_true (show neighbors G u v from ⟨e,he,hg⟩)⟩

/-- A prefix and suffix cut out by the crossing neighbors of v and u, of total order k. -/
def kpCross (G : Graph n) (P : WalkList n) (u v : Fin n) (k : Nat) :=
  ∃ A B C i j, P = A ++ B ++ C ∧ A.getLast? = some i ∧ C.head? = some j ∧
    adj G v i ∧ adj G u j ∧ k = A.length+C.length

theorem kpNoHit (h : ∀ z ∈ P, ¬ S z) : hits S P = 0 := by
  unfold hits
  rw [List.eq_nil_iff_forall_not_mem.mpr (show ∀ v, v ∉ P.filter (fun x => decide (S x)) from
    fun v hv => h v (List.mem_filter.mp hv).1 (of_decide_eq_true (List.mem_filter.mp hv).2))]
  rfl

theorem kpSideBound (hn : P ≠ [])
    (h : (∀ z, P.head? = some z → ¬ L z) ∨ (∀ z, P.getLast? = some z → ¬ R z))
    (hnone : ∀ A B i j, P = A ++ B → A.getLast? = some i → B.head? = some j → R i → ¬L j) :
    hits L P + hits R P ≤ P.length := by
  have h1 : hits L P ≤ hits L P.tail + 1 := by
    cases P with
    | nil => contradiction
    | cons a p => by_cases ha : L a <;> simp [hits,ha]
  have h2 : hits R P ≤ hits R P.dropLast + 1 := by
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hn)
    generalize P.getLast hn = a at hp
    rw [hp,hitsAppend]
    by_cases ha : R a <;> simp [hits,ha]
  have h3 : hits L P.tail + hits R P.dropLast < P.length := by
    apply Nat.lt_of_not_le
    intro h
    obtain ⟨a,b,i,j,he,hf,hg,hi,hj⟩ := jointIndex L R P h hn
    exact hnone a b i j he hf hg hi hj
  rcases h with h|h
  · have he : hits L P = hits L P.tail := by
      cases P with
      | nil => contradiction
      | cons a p => simp [hits,h a rfl]
    omega
  have he : hits R P = hits R P.dropLast := by
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hn)
    generalize P.getLast hn = a at hp
    rw [hp] at h ⊢
    simp [hits,h a (by simp)]
  omega

-- A shortest crossing gap omits no neighbor of either endpoint.
theorem kpCrossing (hp : pathOn G S P) (hu : P.head? = some u) (hv : P.getLast? = some v)
    (hna : ¬adj G u v) (hex : ∃ k, kpCross G P u v k) :
    ∃ Q, cycleOn G S Q ∧
      min P.length (degreeIn G (verts P) u + degreeIn G (verts P) v) ≤ Q.length := by
  obtain ⟨k,⟨A,B,C,i,j,he,h1,h2,hvi,huj,rfl⟩,hmax⟩ := attain (kpCross G P u v) P.length hex (by
    rintro k ⟨A,B,C,i,j,h,_,_,_,_,rfl⟩
    simp only [h,List.length_append]
    omega)
  subst P
  have ha : A ≠ [] := by intro h; simp [h] at h1
  have hc : C ≠ [] := by intro h; simp [h] at h2
  have hu' : A.head? = some u := by
    rw [List.head?_append,List.head?_append,List.head?_eq_some_head ha] at hu
    rw [List.head?_eq_some_head ha]
    exact hu
  have hv' : C.getLast? = some v := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hc] at hv
    rw [List.getLast?_eq_some_getLast hc]
    exact hv
  have hA := vinePrefix (vinePrefix hp (by simp [ha])) ha
  have hC := kpRight hp hc
  have hdis : apart (verts A) (verts C.reverse) := by
    intro z hz hz'
    exact (List.nodup_append.mp hp.2.1).2.2 z (List.mem_append_left _ hz) z (List.mem_reverse.mp hz') rfl
  have hQ := kpJoin hA (vineReversePath hC) h1 (by rw [List.head?_reverse,hv']) (adjSym hvi) hdis
  have hlen : 3 ≤ (A ++ C.reverse).length := by
    have hL : 2 ≤ A.length := by
      obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil ha
      cases t with
      | nil => simp at hu' h1; exact False.elim (hna (by rw [← hu',h1];exact adjSym hvi))
      | cons => simp
    have hR := List.length_pos_iff.mpr hc
    rw [List.length_append,List.length_reverse]
    omega
  refine ⟨_,kpClose hQ (by simp [List.head?_append,hu'])
    (by simp [List.getLast?_append,List.getLast?_reverse,h2]) (adjSym huj) hlen,?_⟩
  simp only [List.length_append,List.length_reverse]
  by_cases hb : B = []
  · exact Nat.le_trans (Nat.min_le_left _ _) (by simp [hb])
  have hpos := List.length_pos_iff.mpr hb
  have hne : ∀ U V a b, A ++ B ++ C = U ++ V → U.getLast? = some a →
      V.head? = some b → adj G v a → ¬adj G u b := by
    intro U V a b heq hU hV ha hb
    have hh := hmax _ ⟨U,[],V,a,b,by simpa using heq,hU,hV,ha,hb,rfl⟩
    have := congrArg List.length heq
    simp only [List.length_append] at this
    omega
  have hAl : hits (neighbors G u) A + hits (neighbors G v) A ≤ A.length := by
    apply kpSideBound ha (.inl (by intro z h;rw [hu'] at h;obtain rfl := Option.some.inj h;exact fun h => adjNe h rfl))
    intro U V a b hU hV h1 ha
    exact hne U (V ++ B ++ C) a b (by simp [hU]) hV (by simp [List.head?_append,h1]) ha
  have hCl : hits (neighbors G u) C + hits (neighbors G v) C ≤ C.length := by
    apply kpSideBound hc (.inr (by intro z h;rw [hv'] at h;obtain rfl := Option.some.inj h;exact fun h => adjNe h rfl))
    intro U V a b heq hU hV ha
    exact hne (A ++ B ++ U) V a b (by simp [heq]) (by simp [List.getLast?_append,hU]) hV ha
  have hBu : hits (neighbors G u) B = 0 := by
    apply kpNoHit
    intro z hz h
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hz
    have hh := hmax _ ⟨A,s,z::t ++ C,i,z,by simp,h1,rfl,hvi,h,rfl⟩
    simp only [List.length_append,List.length_cons] at hh
    omega
  have hBv : hits (neighbors G v) B = 0 := by
    apply kpNoHit
    intro z hz h
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hz
    have hh := hmax _ ⟨A ++ s ++ [z],t,C,z,j,by simp,by simp,h2,h,huj,rfl⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hlu := kpDegree G (A ++ B ++ C) u
  have hlv := kpDegree G (A ++ B ++ C) v
  simp only [hitsAppend] at hlu hlv
  omega

theorem kpLast (L : VSet n) (h : ∃ z ∈ P, L z) :
    ∃ A z B, P = A ++ z :: B ∧ L z ∧ ∀ w ∈ B, ¬L w := by
  obtain ⟨a,z,b,h,hz,hn⟩ := vineFirst (X := L) (P := P.reverse) (by simpa using h)
  rw [List.reverse_eq_iff,List.reverse_append,List.reverse_cons,List.append_assoc] at h
  exact ⟨_,z,_,h,hz,fun _ h => hn _ (List.mem_reverse.mp h)⟩

-- Reroute the path through u, skipping only nonneighbors beyond the attachment.
theorem kpFan (hp : pathOn G S P) (hu : P.head? = some u)
    (hi : P.getLast? = some i) (hadj : adj G u i) {a : Fin n} (ha : a ∈ P) (hne : a ≠ i) :
    ∃ Q, pathOn G (verts P) Q ∧ Q.head? = some a ∧ Q.getLast? = some i ∧
      hits (neighbors G u) P + 1 ≤ Q.length := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ha
  have hB : B ≠ [] := by intro h;subst B;simp at hi;exact hne hi
  have hi' : B.getLast? = some i := by
    rw [List.getLast?_append,List.getLast?_cons_of_ne_nil hB,List.getLast?_eq_some_getLast hB] at hi
    rw [List.getLast?_eq_some_getLast hB]
    exact hi
  obtain ⟨C,j,D,rfl,hj,hC⟩ := vineFirst (X := neighbors G u) ⟨i,List.mem_of_getLast? hi',hadj⟩
  have hp' : pathOn G (verts (A ++ a::(C ++ j::D))) (A ++ [a] ++ C ++ j::D) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩
  have hA : A ++ [a] ≠ [] := by simp
  have hL := vineReversePath (vinePrefix (vinePrefix hp' (by simp)) hA)
  have hR := kpRight hp' (by simp)
  have hu' : (A ++ [a]).head? = some u := by
    cases A with
    | nil => exact hu
    | cons => exact hu
  have hj' : (j::D).getLast? = some i := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (by simp : j::D ≠ [])] at hi'
    rw [List.getLast?_eq_some_getLast (by simp)]
    exact hi'
  have hdis : apart (verts ((A ++ [a]).reverse)) (verts (j::D)) :=
    fun z hz hz' => (List.nodup_append.mp hp'.2.1).2.2 z
      (List.mem_append_left _ (List.mem_reverse.mp hz)) z hz' rfl
  refine ⟨_,kpJoin hL hR (by rw [List.getLast?_reverse,hu']) rfl hj hdis,
    by simp,by rw [List.getLast?_append,hj'];rfl,?_⟩
  have h1 : hits (neighbors G u) (A ++ [a]) < (A ++ [a]).length := by
    obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp hu'
    rw [he]
    have h : ¬neighbors G u u := fun h => adjNe h rfl
    simp [hits,h]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  have h2 : hits (neighbors G u) (j::D) ≤ (j::D).length := List.length_filter_le _ _
  have h3 := kpNoHit hC
  rw [show A ++ a::(C ++ j::D) = A ++ [a] ++ C ++ j::D by simp]
  simp only [hitsAppend,List.length_append,List.length_reverse] at *
  omega

theorem kpSplice (hp : pathOn G S P) (hq : pathOn G S Q)
    (h1 : P.head? = some u) (h2 : P.getLast? = some i)
    (h3 : Q.head? = some i) (h4 : Q.getLast? = some v)
    (hd : ∀ z ∈ P, z ∈ Q → z = i) :
    ∃ T, pathOn G S T ∧ T.head? = some u ∧ T.getLast? = some v ∧
      T.length+1 = P.length + Q.length ∧ (∀ z ∈ T, z ∈ P ∨ z ∈ Q) := by
  obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp h2
  obtain ⟨b,rfl⟩ := List.head?_eq_some_iff.mp h3
  have mem : ∀ z ∈ a ++ i::b, z ∈ a ++ [i] ∨ z ∈ i::b :=
    fun _ h => (List.mem_append.mp h).imp_left (List.mem_append_left _)
  refine ⟨a ++ i::b,⟨by simp,?_,fun _ h => (mem _ h).elim (hp.2.2.1 _) (hq.2.2.1 _),?_⟩,
    ?_,?_,by simp;omega,mem⟩
  · have hh := List.nodup_append.mp hp.2.1
    apply List.nodup_append.mpr
    refine ⟨hh.1,hq.2.1,?_⟩
    rintro z hz _ hz' rfl
    exact hh.2.2 z hz i (by simp) (hd z (List.mem_append_left _ hz) hz')
  · intro e he
    unfold pathGraph onEdges at he
    rw [vineSpliceEdges] at he
    exact (List.mem_append.mp he).elim (hp.2.2.2 e) (hq.2.2.2 e)
  · simpa [List.head?_append] using h1
  rw [List.getLast?_append,h4];rfl

theorem kpTie (hp : pathOn G S P) (hq : pathOn G S Q)
    (h1 : P.head? = some u) (h2 : P.getLast? = some v)
    (h3 : Q.head? = some u) (h4 : Q.getLast? = some v)
    (hd : ∀ z ∈ P, z ∈ Q → z = u ∨ z = v) (hn : 3 ≤ P.length) :
    ∃ T, cycleOn G S T ∧ P.length ≤ T.length := by
  have hne : u ≠ v := by
    intro h
    subst v
    rw [List.head?_eq_getElem?] at h1
    rw [List.getLast?_eq_getElem?] at h2
    have := indexUnique hp.2.1 h1 h2
    omega
  obtain ⟨b,rfl⟩ := List.head?_eq_some_iff.mp h3
  have hb : b ≠ [] := by intro h;subst b;simp at h4;exact hne h4
  obtain ⟨z,t,rfl⟩ := List.exists_cons_of_ne_nil hb
  have ha : adj G u z := indexAdj (i := 0) hq.2.2.2 hq.2.1 rfl rfl
  have hq' := kpRight (A := [u]) (B := z::t) hq (by simp)
  rw [List.getLast?_cons_of_ne_nil hb] at h4
  obtain ⟨T,hT,ht1,ht2,hl,_⟩ := kpSplice hp (vineReversePath hq') h1 h2
    (by rw [List.head?_reverse,h4]) (v := z) (by rw [List.getLast?_reverse];rfl)
    (by
      intro w hw hw'
      have h := List.mem_reverse.mp hw'
      exact (hd w hw (List.mem_cons_of_mem _ h)).resolve_left
        (fun he => (List.nodup_cons.mp hq.2.1).1 (he ▸ h)))
  rw [List.length_reverse,List.length_cons] at hl
  exact ⟨T,kpClose hT ht1 ht2 (adjSym ha) (by omega),by omega⟩

theorem kpTwo (h1 : P.head? = some u) (h2 : P.getLast? = some v) (hne : u ≠ v) :
    2 ≤ P.length := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h1
  cases t with
  | nil => simp at h2;exact False.elim (hne h2)
  | cons => simp

theorem kpFanOrient (hp : pathOn G S P) (hu : P.head? = some u)
    (hi : P.getLast? = some i) (hadj : adj G u i) {a b : Fin n}
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hor : i = a ∨ i = b) :
    ∃ Q, pathOn G (verts P) Q ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
      hits (neighbors G u) P + 1 ≤ Q.length := by
  rcases hor with rfl|rfl
  · obtain ⟨Q,hq,h1,h2,h3⟩ := kpFan hp hu hi hadj hb hne.symm
    exact ⟨Q.reverse,vineReversePath hq,by rw [List.head?_reverse,h2],
      by rw [List.getLast?_reverse,h1],by rw [List.length_reverse];exact h3⟩
  exact kpFan hp hu hi hadj ha hne

theorem kpDouble {a b c d : Fin n}
    (hl : inside L S) (hr : inside R S) (ha : apart L R)
    (hp : vineLink G S L R a b P) (hq : vineLink G S L R c d Q)
    (hdis : apart (verts P) (verts Q))
    (hA : pathOn G L A) (hB : pathOn G R B)
    (h1 : A.head? = some c) (h2 : A.getLast? = some a)
    (h3 : B.head? = some b) (h4 : B.getLast? = some d) :
    ∃ T, cycleOn G S T ∧ A.length+B.length ≤ T.length := by
  obtain ⟨hp,hp1,hp2,ha',hb,hlp,hrp⟩ := hp
  obtain ⟨hq,hq1,hq2,hc,hd,hlq,hrq⟩ := hq
  have hca : c ≠ a := fun h => hdis c (h.symm ▸ List.mem_of_head? hp1) (List.mem_of_head? hq1)
  have hbd : b ≠ d := fun h => hdis d (h ▸ List.mem_of_getLast? hp2) (List.mem_of_getLast? hq2)
  have hna := kpTwo h1 h2 hca
  have hnb := kpTwo h3 h4 hbd
  have hnp := kpTwo hp1 hp2 (fun h => ha a ha' (h.symm ▸ hb))
  obtain ⟨X,hX,hx1,hx2,hxl,hxm⟩ := kpSplice (pathWiden hA hl) hp h1 h2 hp1 hp2
    (fun z hz h => hlp z h (hA.2.2.1 _ hz))
  obtain ⟨Y,hY,hy1,hy2,hyl,hym⟩ := kpSplice hX (pathWiden hB hr) hx1 hx2 h3 h4
    (by
      intro z hz h
      have hr := hB.2.2.1 z h
      exact (hxm _ hz).elim (fun h => False.elim (ha _ (hA.2.2.1 _ h) hr)) (fun h => hrp z h hr))
  obtain ⟨T,hT,ht⟩ := kpTie hY hq hy1 hy2 hq1 hq2 (by
    intro z hz h
    rcases hym z hz with h'|h'
    · rcases hxm z h' with hh|hh
      · exact Or.inl (hlq z h (hA.2.2.1 _ hh))
      exact False.elim (hdis z hh h)
    exact Or.inr (hrq z h (hB.2.2.1 _ h'))) (by omega)
  exact ⟨T,hT,by omega⟩

theorem kpSeparate (hc : twoConnected G S)
    (hA : pathOn G S A) (hB : pathOn G S B)
    (hu : A.head? = some u) (hv : B.head? = some v)
    (hi : A.getLast? = some i) (hj : B.getLast? = some j)
    (hui : adj G u i) (hvj : adj G v j)
    (ha : apart (verts A) (verts B)) (ht : vineLink G S (verts A) (verts B) i j P) :
    ∃ T, cycleOn G S T ∧ hits (neighbors G u) A + hits (neighbors G v) B ≤ T.length := by
  have hL : 2 ≤ card (verts A) := by rw [cardList hA.2.1];exact kpTwo hu hi (adjNe hui)
  have hR : 2 ≤ card (verts B) := by rw [cardList hB.2.1];exact kpTwo hv hj (adjNe hvj)
  obtain ⟨a,b,c,d,U,V,hp,hq,hd,hor,hor'⟩ := vinePair hc hA.2.2.1 hB.2.2.1 ha hL hR ht
  have hca : c ≠ a := fun h => hd c (h.symm ▸ List.mem_of_head? hp.2.1) (List.mem_of_head? hq.2.1)
  have hbd : b ≠ d := fun h => hd d (h ▸ List.mem_of_getLast? hp.2.2.1) (List.mem_of_getLast? hq.2.2.1)
  obtain ⟨X,hX,h1,h2,hxl⟩ := kpFanOrient hA hu hi hui hq.2.2.2.1 hp.2.2.2.1 hca hor.symm
  obtain ⟨Y,hY,h3,h4,hyl⟩ := kpFanOrient hB hv hj hvj hp.2.2.2.2.1 hq.2.2.2.2.1 hbd hor'
  obtain ⟨T,hT,h⟩ := kpDouble hA.2.2.1 hB.2.2.1 ha hp hq hd hX hY h1 h2 h3 h4
  exact ⟨T,hT,by omega⟩

theorem kpTouch (hc : twoConnected G S)
    (hA : pathOn G S A) (hB : pathOn G S B)
    (hu : A.head? = some u) (hv : B.head? = some v)
    (hi : A.getLast? = some i) (hj : B.getLast? = some i)
    (hui : adj G u i) (hvi : adj G v i)
    (ha : ∀ z ∈ A, z ∈ B → z = i) :
    ∃ T, cycleOn G S T ∧ hits (neighbors G u) A + hits (neighbors G v) B ≤ T.length := by
  have hiS := hA.2.2.1 _ (List.mem_of_getLast? hi)
  have huA := List.mem_of_head? hu
  have hvB := List.mem_of_head? hv
  obtain ⟨T,hT,h1,h2⟩ := (hc.2.2 _ hiS).2 u v ⟨hA.2.2.1 _ huA,adjNe hui⟩
    ⟨hB.2.2.1 _ hvB,adjNe hvi⟩
  obtain ⟨a,b,Q,⟨hq,hq1,hq2,ha',hb,hlq,hrq⟩,_⟩ :=
    vineNormalize (L := without (verts A) i) (R := without (verts B) i)
      hT h1 h2 ⟨huA,adjNe hui⟩ ⟨hvB,adjNe hvi⟩
  obtain ⟨X,hX,hx1,hx2,hxl⟩ := kpFan hA hu hi hui ha'.1 ha'.2
  obtain ⟨Y,hY,hy1,hy2,hyl⟩ := kpFan hB hv hj hvi hb.1 hb.2
  have hy3 : Y.reverse.head? = some i := by rw [List.head?_reverse,hy2]
  have hy4 : Y.reverse.getLast? = some b := by rw [List.getLast?_reverse,hy1]
  obtain ⟨P,hp,hp1,hp2,hpl,hpm⟩ := kpSplice (pathWiden hX hA.2.2.1)
    (pathWiden (vineReversePath hY) hB.2.2.1) hx1 hx2 hy3 hy4
    (fun z hz h => ha z (hX.2.2.1 _ hz) (hY.2.2.1 _ (List.mem_reverse.mp h)))
  rw [List.length_reverse] at hpl
  have := kpTwo hx1 hx2 ha'.2
  have := kpTwo hy1 hy2 hb.2
  obtain ⟨R,hR,hr⟩ := kpTie hp (pathWiden hq (fun _ h => h.1)) hp1 hp2 hq1 hq2 (by
    intro z hz h
    have hne := (hq.2.2.1 z h).2
    rcases hpm z hz with h'|h'
    · exact Or.inl (hlq z h ⟨hX.2.2.1 _ h',hne⟩)
    exact Or.inr (hrq z h ⟨hY.2.2.1 _ (List.mem_reverse.mp h'),hne⟩)) (by omega)
  exact ⟨R,hR,by omega⟩

theorem kpTrunk (hp : pathOn G S (A ++ i::(B ++ j::C))) :
    apart (verts (A ++ [i])) (verts (j::C).reverse) ∧
      vineLink G S (verts (A ++ [i])) (verts (j::C).reverse) i j (i::(B ++ [j])) := by
  have hd := List.nodup_append.mp hp.2.1
  have hd' := List.nodup_cons.mp hd.2.1
  have hd'' := List.nodup_append.mp hd'.2
  have h : pathOn G S (i::(B ++ [j]) ++ C) := by
    simp only [List.cons_append,List.append_assoc,List.nil_append]
    exact kpRight hp (by simp)
  have he : ∀ z ∈ A, z ∉ i::(B ++ j::C) := fun z hz hw => hd.2.2 z hz z hw rfl
  have he' : ∀ z ∈ B, z ∉ j::C := fun z hz hw => hd''.2.2 z hz z hw rfl
  have hi := hd'.1
  simp only [List.mem_append,List.mem_cons,not_or] at hi he he'
  refine ⟨?_,vinePrefix h (by simp),rfl,by simp [List.getLast?_append,List.getLast?_cons],
    by simp [verts],by simp [verts],?_,?_⟩
  all_goals simp only [apart,verts,List.mem_reverse,List.mem_append,List.mem_cons]
  all_goals grind

theorem kpOrdered (hc : twoConnected G S)
    (hp : pathOn G S P) (hu : P.head? = some u) (hv : P.getLast? = some v)
    (hnu : ∃ z ∈ P, neighbors G u z) (hnv : ∃ z ∈ P, neighbors G v z)
    (hnone : ¬ ∃ k, kpCross G P u v k) :
    ∃ T, cycleOn G S T ∧ hits (neighbors G u) P + hits (neighbors G v) P ≤ T.length := by
  obtain ⟨A,i,D,rfl,hui,hD⟩ := kpLast _ hnu
  have hA : ∀ w ∈ A, ¬ neighbors G v w := by
    intro w hw h
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hw
    exact hnone ⟨_,a ++ [w],b,i::D,w,i,by simp,by simp,rfl,h,hui,rfl⟩
  obtain ⟨B,j,C,hbc,hvj,hB⟩ := vineFirst (X := neighbors G v) (P := i::D) (by
    obtain ⟨w,hw,hv⟩ := hnv
    exact ⟨w,(List.mem_append.mp hw).resolve_left (fun h => hA _ h hv),hv⟩)
  have hleft : pathOn G S (A ++ [i]) :=
    vinePrefix (Q := D) (by simpa using hp) (by simp)
  have hright : pathOn G S (j::C) := by
    rw [hbc,← List.append_assoc] at hp
    exact kpRight hp (by simp)
  have hu' : (A ++ [i]).head? = some u := by simpa [List.head?_append] using hu
  have hv' : (j::C).reverse.head? = some v := by
    rw [hbc,← List.append_assoc] at hv
    rw [List.head?_reverse]
    exact vineEnd hv
  have hL : hits (neighbors G u) (A ++ i::D) = hits (neighbors G u) (A ++ [i]) := by
    rw [show A ++ i::D = A ++ [i] ++ D by simp,hitsAppend,kpNoHit hD,Nat.add_zero]
  have hR : hits (neighbors G v) (A ++ i::D) = hits (neighbors G v) (j::C).reverse := by
    rw [hbc,hitsAppend,hitsAppend,kpNoHit hA,kpNoHit hB]
    simp only [hits,List.filter_reverse,List.length_reverse,Nat.zero_add]
  rw [hL,hR]
  cases B with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hbc
    apply kpTouch hc hleft (vineReversePath hright) hu' hv' (by simp)
      (by rw [List.getLast?_reverse];rfl) hui hvj
    intro z hz hz'
    exact List.mem_singleton.mp ((List.mem_append.mp hz).resolve_left
      (fun h => (List.nodup_append.mp hp.2.1).2.2 z h z (List.mem_reverse.mp hz') rfl))
  | cons w B =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hbc
    obtain ⟨ha,ht⟩ := kpTrunk hp
    exact kpSeparate hc hleft (vineReversePath hright) hu' hv' (by simp)
      (by rw [List.getLast?_reverse];rfl) hui hvj ha ht

theorem kpNext (hp : pathOn G S P) (hu : P.head? = some u)
    (hl : 2 ≤ P.length) : ∃ z ∈ P, neighbors G u z := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hu
  obtain ⟨z,r,rfl⟩ := List.exists_cons_of_length_pos (l := t) (by simp at hl;omega)
  exact ⟨z,by simp,indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl⟩

theorem kpAdjacent (hc : twoConnected G S) (hu : S u) (hv : S v) (ha : adj G u v) :
    ∃ Q, cycleOn G S Q := by
  have hne := adjNe ha
  have h2 : 2 ≤ card (without S v) := by
    have h := hc.1
    have hle : card S ≤ card (without S v) + 1 := by
      apply lenSubset (distinctVertices S) (r := v :: vertices (without S v))
      intro i hi
      by_cases he : i = v
      · exact List.mem_cons.mpr (.inl he)
      exact List.mem_cons_of_mem _ (vertexMem.mpr ⟨vertexMem.mp hi,he⟩)
    omega
  obtain ⟨w,hw,hw'⟩ := vineOther h2 u
  obtain ⟨P,hp,h1,h2⟩ := (hc.2.2 v hv).2 u w ⟨hu,hne⟩ hw
  obtain ⟨z,hz,huz⟩ := kpNext hp h1 (kpTwo h1 h2 hw'.symm)
  have hzS := hp.2.2.1 _ hz
  obtain ⟨Q,hq,h3,h4⟩ := (hc.2.2 u hu).2 z v ⟨hzS.1,(adjNe huz).symm⟩ ⟨hv,hne.symm⟩
  have hl := kpTwo h3 h4 hzS.2
  have hU := pathPrepend (pathWiden hq (T := S) (fun _ h => h.1)) h3 huz hu
    (fun h => (hq.2.2.1 _ h).2 rfl)
  exact ⟨_,kpClose hU rfl (by rw [List.getLast?_cons_of_ne_nil hq.1,h4]) (adjSym ha)
    (by rw [List.length_cons];omega)⟩

theorem kopylovPathCycle (hc : twoConnected G S) (hp : pathOn G S P)
    (hu : P.head? = some u) (hv : P.getLast? = some v) (hne : u ≠ v) :
    ∃ Q, cycleOn G S Q ∧
      min P.length (degreeIn G (verts P) u + degreeIn G (verts P) v) ≤ Q.length := by
  have hl := kpTwo hu hv hne
  by_cases ha : adj G u v
  · by_cases h3 : 3 ≤ P.length
    · exact ⟨P,kpClose hp hu hv (adjSym ha) h3,Nat.min_le_left _ _⟩
    obtain ⟨Q,hq⟩ := kpAdjacent hc (hp.2.2.1 _ (List.mem_of_head? hu))
      (hp.2.2.1 _ (List.mem_of_getLast? hv)) ha
    exact ⟨Q,hq,Nat.le_trans (Nat.min_le_left _ _) (by have := hq.1;omega)⟩
  by_cases hcross : ∃ k, kpCross G P u v k
  · exact kpCrossing hp hu hv ha hcross
  obtain ⟨z,hz,hvz⟩ := kpNext (vineReversePath hp) (by rw [List.head?_reverse,hv])
    (by rw [List.length_reverse];exact hl)
  obtain ⟨T,hT,h⟩ := kpOrdered hc hp hu hv (kpNext hp hu hl)
    ⟨z,List.mem_reverse.mp hz,hvz⟩ hcross
  have hu' := kpDegree G P u
  have hv' := kpDegree G P v
  exact ⟨T,hT,by omega⟩

end KopylovPath

end
end Papers.arxiv_2612_35802
