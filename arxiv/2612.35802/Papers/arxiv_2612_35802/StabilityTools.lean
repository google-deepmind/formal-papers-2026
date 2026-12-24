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

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n k t : Nat} {G : Graph n} {S : VSet n}

/- Auxiliary results for the odd case of FKLV Theorem 2.3.
   We retain the edge count outside a dense subset through contractions. -/
variable {x y : Fin n} {A B X Y : VSet n}

-- FKLV Lemma 4.4. Among all neighbors y of x, maximize the size of
-- one component of S minus x,y. Any other component gives a better choice.
theorem contractNoncut {x : Fin n} (hc : twoConnected G S)
    (hn : 4 ≤ card S) (hx : S x) :
    ∃ y, S y ∧ adj G x y ∧ connected G (without (without S x) y) := by
  let H := without S x
  have hH : connected G H := hc.2.2 x hx
  have hsize : card H + 1 = card S := removeOneCard hx
  let p := fun a => ∃ y B, H y ∧ adj G x y ∧ component G (without H y) B ∧ card B = a
  have hex : ∃ i, p i := by
    obtain ⟨y,hy,hxy⟩ : ∃ y, H y ∧ adj G x y := by
      apply Classical.byContradiction
      intro h
      have hi : inside S (fun z => z = x) := by
        refine propagate (T := fun z => z = x) hc.2.1 hx rfl ?_
        rintro _ j rfl _ hj ha
        exact False.elim (h ⟨j,⟨hj,(adjNe ha).symm⟩,ha⟩)
      obtain ⟨z,hz⟩ := hH.1
      exact hz.2 (hi _ hz.1)
    obtain ⟨z,hz⟩ := cardPos (S := without H y) (by have := removeOneCard hy;omega)
    obtain ⟨B,hb,_⟩ := componentAt G hz
    exact ⟨_,y,B,hy,hxy,hb,rfl⟩
  obtain ⟨_,⟨y,B,hy,hxy,hb,rfl⟩,hmax⟩ := attain p n hex
    (by rintro _ ⟨_,B,_,_,_,rfl⟩; exact cardLe B)
  refine ⟨y,hy.1,hxy,?_⟩
  suffices without H y = B by
    change connected G (without H y)
    rw [this]
    exact hb.2.1
  funext z
  apply propext
  refine ⟨fun hz => ?_,hb.1 _⟩
  apply Classical.byContradiction
  intro hz'
  obtain ⟨w,hw,hw',hxw⟩ : ∃ w, without H y w ∧ ¬ B w ∧ adj G x w := by
    apply Classical.byContradiction
    intro h
    have hi : inside (without S y) (fun i => i = x ∨ B i) := by
      refine propagate (T := fun i => i = x ∨ B i) (hc.2.2 y hy.1)
        (x := x) ⟨hx,adjNe hxy⟩ (Or.inl rfl) ?_
      intro i j hi _ hj ha
      by_cases he : j = x
      · exact .inl he
      have hj' : without H y j := ⟨⟨hj.1,he⟩,hj.2⟩
      right
      rcases hi with rfl|hi
      · exact Classical.byContradiction fun hn => h ⟨j,hj',hn,ha⟩
      exact hb.2.2 _ _ hi hj' ha
    exact hz' ((hi z ⟨hz.1.1,hz.2⟩).resolve_left hz.1.2)
  obtain ⟨D,hD,hDy⟩ := componentAt G (S := without H w) (x := y) ⟨hy,hw.2.symm⟩
  have hBD : inside B D := by
    have hi : inside H (fun i => B i → D i) := by
      refine propagate (T := fun i => B i → D i) hH hy (fun _ => hDy) ?_
      intro i j hi hi' hj ha hbj
      have hdi : D i := by
        by_cases he : i = y
        · exact he.symm ▸ hDy
        exact hi (hb.2.2 _ _ hbj ⟨hi',he⟩ (adjSym ha))
      exact hD.2.2 _ _ hdi ⟨hj,fun he => hw' (he ▸ hbj)⟩ ha
    exact fun i h => hi i (hb.1 _ h).1 h
  have hlt := cardStrict hBD hDy (fun h => (hb.1 _ h).2 rfl)
  exact Nat.not_lt_of_ge (hmax _ ⟨_,D,hw.1,hxw,hD,rfl⟩) hlt

theorem contractConnectedOn {x y : Fin n} (hc : connected G S)
    (hx : S x) (hy : S y) (hne : x ≠ y) :
    connected (contract G y x) (without S x) := by
  let R := contract G y x
  obtain ⟨B,hb,hby⟩ := componentAt R (S := without S x) (x := y) ⟨hy,hne.symm⟩
  have hi : inside S (fun i => i = x ∨ B i) := by
    refine propagate (T := fun i => i = x ∨ B i) hc hx (Or.inl rfl) ?_
    intro i j hi _ hj ha
    by_cases he : j = x
    · exact .inl he
    right
    rcases hi with rfl|hi
    · by_cases h : j = y
      · exact h.symm ▸ hby
      apply hb.2.2 _ _ hby ⟨hj,he⟩
      obtain ⟨e,he'⟩ := pairExists (Ne.symm h)
      have hm : e ∈ edgeBetween y j := by simp [he']
      have hv := pairVertices hm
      have ha' := adjSym ha
      exact ⟨e,hm,by unfold R contract incident; grind⟩
    apply hb.2.2 _ _ hi ⟨hj,he⟩
    obtain ⟨e,he',hg⟩ := ha
    have hv := pairVertices he'
    have hn := (hb.1 i hi).2
    exact ⟨e,he',by unfold R contract incident; grind⟩
  have hB : without S x = B := by
    funext i
    exact propext ⟨fun h => (hi i h.1).resolve_left h.2,hb.1 i⟩
  rw [hB]
  exact hb.2.1

theorem contractChoice {x : Fin n} (hc : twoConnected G S) (hn : 4 ≤ card S) (hx : S x) :
    ∃ y, S y ∧ adj G x y ∧ twoConnected (contract G y x) (without S x) := by
  obtain ⟨y,hy,ha,hd⟩ := contractNoncut hc hn hx
  refine ⟨y,hy,ha,⟨by have := removeOneCard hx; omega,
    contractConnectedOn hc.2.1 hx hy (adjNe ha),?_⟩⟩
  rintro z ⟨hz,hzx⟩
  by_cases h : z = y
  · subst z
    refine ⟨hd.1,?_⟩
    intro i j hi hj
    obtain ⟨P,hp,hh,ht⟩ := hd.2 i j hi hj
    refine ⟨P,⟨hp.1,hp.2.1,hp.2.2.1,?_⟩,hh,ht⟩
    intro e he
    exact ⟨fun h => (hp.2.2.1 _ (pathEnds he _ h)).1.2 rfl,.inl (hp.2.2.2 _ he)⟩
  have hcomm : without (without S x) z = without (without S z) x := by
    funext i
    unfold without
    apply propext
    grind
  rw [hcomm]
  exact contractConnectedOn (hc.2.2 z hz) ⟨hx,hzx.symm⟩ ⟨hy,Ne.symm h⟩ (adjNe ha)

-- Rotate a cycle so that we can read off both neighbors of y.
theorem contractCycleCut {P : WalkList n} (hp : cycleOn G S P) (h : y ∈ P) :
    ∃ T b, pathOn G (allV n) (y::T) ∧ P.Perm (y::T) ∧
      (y::T).getLast? = some b ∧ adj G b y := by
  have hc : cycleOn G (allV n) P := ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp h
  by_cases he : U = []
  · subst U
    obtain ⟨hq,hclose⟩ := openCycle hc
    have hl := List.getLast?_eq_some_getLast hq.1
    exact ⟨V,_,hq,List.Perm.refl _,hl,hclose _ _ rfl hl⟩
  have hu := List.getLast?_eq_some_getLast he
  obtain ⟨hq,_,hl⟩ := rotateCut (U := U) (V := y::V) (y := y) hc hu rfl
  have had : adj G (U.getLast he) y := by
    have hn := hp.2.1
    have hne : U.getLast he ≠ y := (List.nodup_append.mp hn).2.2 _ (List.mem_of_getLast? hu)
      y (List.mem_cons_self ..)
    obtain ⟨e,he⟩ := pairExists hne
    have hlink : linked G ((U ++ [y]) ++ V) := by rw [List.append_assoc];exact (openCycle hc).1.2.2.2
    refine ⟨e,by simp [he],(linkSplit hlink).1 e ?_⟩
    rw [pathGraph,onEdges,appendEdges _ hu,he]
    simp
  exact ⟨V ++ U,_,hq,List.perm_append_comm,hl,had⟩

theorem contractCirc (hx : S x) (hy : S y) (ha : adj G x y) (hf : circBelow G S k) :
    circBelow (contract G y x) (without S x) k := by
  have hrestore {Q : WalkList n} (h : y ∉ Q) (hl : linked (contract G y x) Q) :
      linked G Q := by
    intro e he
    rcases (hl e he).2 with hg|h'|h'
    · exact hg
    · exact (h (pathEnds he y (.inl h'.1.symm))).elim
    exact (h (pathEnds he y (.inr h'.1.symm))).elim
  intro P hp
  by_cases h : y ∈ P
  case neg =>
    have h' : y ∉ P ++ P.take 1 := fun h' =>
      (List.mem_append.mp h').elim h (fun hm => h (List.mem_of_mem_take hm))
    exact hf P ⟨hp.1,hp.2.1,fun _ hz => (hp.2.2.1 _ hz).1,hrestore h' hp.2.2.2⟩
  obtain ⟨T,b,hq,hperm,hend,hby⟩ := contractCycleCut hp h
  have hlen := hp.1
  have hlength := hperm.length_eq
  have hne : T ≠ [] := by intro h;rw [h] at hlength;simp at hlength;omega
  have hh := List.head?_eq_some_head hne
  generalize T.head hne = a at hh
  have hay : adj (contract G y x) y a := indexAdj (P := y::T) (i := 0)
    hq.2.2.2 hq.2.1 rfl (by rw [List.head?_eq_getElem?] at hh;exact hh)
  have hlast : T.getLast? = some b := by
    rw [List.getLast?_cons,List.getLast?_eq_some_getLast hne] at hend
    rw [List.getLast?_eq_some_getLast hne];exact hend
  obtain ⟨hyt,hd⟩ := List.nodup_cons.mp hq.2.1
  have hi (z : Fin n) (hz : z ∈ T) : without S x z :=
    hp.2.2.1 z (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hz))
  have ht : pathOn G S T := ⟨hne,hd,fun z hz => (hi z hz).1,
    hrestore hyt (linkSplit (G := contract G y x) (P := [y]) (Q := T) hq.2.2.2).2⟩
  have hchoice (z : Fin n) (hz : adj (contract G y x) y z) :
      ∃ u, (u = x ∨ u = y) ∧ adj G u z := by
    rcases fklvNeighbor hz with h'|h'
    · exact ⟨y,.inr rfl,h'⟩
    exact ⟨x,.inl rfl,h'⟩
  obtain ⟨l,hl,hla⟩ := hchoice a hay
  obtain ⟨r,hr,hrb⟩ := hchoice b (adjSym hby)
  have hgood (z : Fin n) (hz : z = x ∨ z = y) : S z ∧ z ∉ T := by
    rcases hz with rfl|rfl
    · exact ⟨hx,fun h' => (hi _ h').2 rfl⟩
    exact ⟨hy,hyt⟩
  have hlq := pathPrepend ht hh hla (hgood _ hl).1 (hgood _ hl).2
  have hlb : (l::T).getLast? = some b := by rw [List.getLast?_cons,hlast];rfl
  have hsingle : linked G [r] := by simp [linked,subgraph,pathGraph,onEdges,pathEdges]
  rw [hlength,List.length_cons] at hlen ⊢
  by_cases hrl : r = l
  · subst l
    exact hf (r::T) ⟨hlen,hlq.2.1,hlq.2.2.1,
      linkJoin (P := r::T) (Q := [r]) hlq.2.2.2 hsingle hlb rfl (adjSym hrb)⟩
  have had : adj G r l := by have := adjSym ha;grind
  have hrq := pathPrepend hlq rfl had (hgood _ hr).1
    (fun h' => (List.mem_cons.mp h').elim hrl (hgood _ hr).2)
  have hrb' : (r::l::T).getLast? = some b := by rw [List.getLast?_cons,hlb];rfl
  have hcycle := hf (r::l::T) ⟨by simp;omega,hrq.2.1,hrq.2.2.1,
    linkJoin (P := r::l::T) (Q := [r]) hrq.2.2.2 hsingle hrb' rfl (adjSym hrb)⟩
  simp at hcycle
  omega

-- On S minus x every old edge is retained. Compare the two induced graphs
-- outside U separately, so any new edges inside U cancel in the estimate.
theorem contractLossCompare {x y : Fin n} {U : VSet n} (G : Graph n)
    (hi : inside U (without S x)) :
    countIn G (without S x) + countIn (contract G y x) U ≤
      countIn G U + countIn (contract G y x) (without S x) := by
  let T := without S x
  let H := contract G y x
  let rest (R : Graph n) : Graph n := fun e => induced R T e ∧ ¬ endsIn U e
  have split (R : Graph n) : countIn R T = countIn R U + size (rest R) := by
    apply splitSize
    · intro e
      constructor
      · intro h
        by_cases he : endsIn U e
        · exact .inl ⟨h.1,he⟩
        exact .inr ⟨h,he⟩
      rintro (h|h)
      · exact ⟨h.1,hi _ h.2.1,hi _ h.2.2⟩
      exact h.1
    exact fun _ h h' => h'.2 h.2
  have hle : size (rest G) ≤ size (rest H) := by
    apply lenSubset (edgeListNodup (rest G)) (r := edges (rest H))
    intro e he
    obtain ⟨⟨hg,h1,h2⟩,hn⟩ := (memEdges _).mp he
    have hne : ¬ incident e x :=
      fun h => h.elim (fun h => h1.2 h.symm) (fun h => h2.2 h.symm)
    exact (memEdges _).mpr ⟨⟨⟨hne,Or.inl hg⟩,h1,h2⟩,hn⟩
  change countIn G T + countIn H U ≤ countIn G U + countIn H T
  rw [split G,split H]
  omega

theorem contractLoss {x y : Fin n} {U : VSet n} (_hx : S x) (_hy : S y)
    (_ha : adj G y x) (hi : inside U (without S x)) :
    countIn G S + countIn (contract G y x) U ≤
      countIn G U + countIn (contract G y x) (without S x) + degreeIn G S x := by
  have := contractLossCompare (y := y) G hi
  have := egVertexDelete G S x
  omega

theorem contractDelete {x y : Fin n} (hx : S x) (hy : S y) (ha : adj G y x) :
    countIn G S ≤ countIn (contract G y x) (without S x) + degreeIn G S x := by
  let U : VSet n := fun _ => False
  have h := contractLoss hx hy ha (U := U) (fun _ h => h.elim)
  have he : countIn G U = countIn (contract G y x) U := by
    have heq : induced G U = induced (contract G y x) U := by
      funext e
      simp [induced,endsIn,U]
    rw [countIn,heq,countIn]
  omega

theorem stableDenseMixed {t : Nat} {X Y : VSet n} {x y : Fin n}
    (ht : 4 ≤ t) (ha : apart X Y) (hX : card X = t+1) (hY : card Y = t)
    (hd : card X * card Y ≤ size (bipart G X Y) + (t-3))
    (hx : X x) (hy : Y y) :
    ∃ P, pathOn G (unionV X Y) P ∧ P.head? = some x ∧ P.getLast? = some y ∧
      P.length = 2*t := by
  obtain ⟨hd',hm,_⟩ := fklvCol ha hy hd
  obtain ⟨z,⟨hz,hzy⟩,hne⟩ :=
    vineOther (L := fun v => X v ∧ adj G y v) (by omega) x
  have hY' := removeOneCard hy
  obtain ⟨P,hp,h1,h2,h3⟩ := fklvBetween ht
    (Y := without Y y) (fun a hu hv => ha a hu hv.1) hx hz hne.symm
    (.inl ⟨hX,by omega⟩) hm
  have hw : pathOn G (unionV X Y) P :=
    pathWiden hp (fun _ h => h.imp_right And.left)
  have hny : y ∉ P := by
    intro h
    exact (hp.2.2.1 _ h).elim (fun h' => ha _ h' hy) (fun h' => h'.2 rfl)
  exact ⟨P ++ [y],pathSnoc hw h2 (adjSym hzy) (.inr hy) hny,
    by simp [List.head?_append,h1],by simp,by simp; omega⟩

theorem stableDensePath {t : Nat} {X Y : VSet n} {x y : Fin n}
    (ht : 4 ≤ t) (ha : apart X Y) (hX : card X = t+1) (hY : card Y = t)
    (hd : card X * card Y ≤ size (bipart G X Y) + (t-3))
    (hx : unionV X Y x) (hy : unionV X Y y) (hne : x ≠ y) :
    ∃ P, pathOn G (unionV X Y) P ∧ P.head? = some x ∧ P.getLast? = some y ∧
      2*t+1 ≤ P.length + (if Y x then 1 else 0) + (if Y y then 1 else 0) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨P,hp,h1,h2,h3⟩ := fklvPath (G := G) ha hx hy hne hX hY (by omega)
    exact ⟨P,hp,h1,h2,by omega⟩
  · obtain ⟨P,hp,h1,h2,h3⟩ := stableDenseMixed ht ha hX hY hd hx hy
    exact ⟨P,hp,h1,h2,by rw [ite_eq_left hy]; omega⟩
  · obtain ⟨P,hp,h1,h2,h3⟩ := stableDenseMixed ht ha hX hY hd hy hx
    exact ⟨P.reverse,vineReversePath hp,by rw [List.head?_reverse,h2],
      by rw [List.getLast?_reverse,h1],by rw [List.length_reverse,ite_eq_left hx]; omega⟩
  obtain ⟨z,hz⟩ := cardPos (S := X) (by omega)
  have hc := removeOneCard hz
  have hm := (fklvRow ha hz hd).2.1
  rw [Nat.mul_comm,bipartFlip] at hm
  obtain ⟨P,hp,h1,h2,h3⟩ := fklvBetween ht
    (Y := without X z) (fun a hu hv => ha a hv.1 hu) hx hy hne
    (.inr ⟨hY,by omega⟩) hm
  exact ⟨P,pathWiden hp (fun _ h => h.elim Or.inr (fun h' => Or.inl h'.1)),h1,h2,
    by rw [ite_eq_left hx,ite_eq_left hy]; omega⟩

theorem stableDenseArms {R Y : VSet n} {x y : Fin n}
    (hc : twoConnected G S) (hr : inside R S) (hR : 2 ≤ card R)
    (hx : S x) (hy : S y) (hxo : ¬ Y x) (hyo : ¬ Y y) (he : adj G x y) :
    ∃ u v a b P Q, adj G u v ∧ ¬ Y u ∧ ¬ Y v ∧
      pathOn G S P ∧ P.head? = some u ∧ P.getLast? = some a ∧ R a ∧
      (∀ z ∈ P, R z → z = a) ∧
      pathOn G S Q ∧ Q.head? = some v ∧ Q.getLast? = some b ∧ R b ∧
      (∀ z ∈ Q, R z → z = b) ∧ apart (verts P) (verts Q) := by
  have single {u v : Fin n} (hu : S u) (hv : S v) (hne : v ≠ u) :
      ∃ b Q, pathOn G S Q ∧ Q.head? = some v ∧ Q.getLast? = some b ∧ R b ∧
        (∀ z ∈ Q, R z → z = b) ∧ apart (verts [u]) (verts Q) := by
    obtain ⟨w,hw,hwu⟩ := vineOther hR u
    obtain ⟨P,hp,h1,h2⟩ := (hc.2.2 _ hu).2 v w ⟨hv,hne⟩ ⟨hr _ hw,hwu⟩
    obtain ⟨Q,b,hq,h3,h4,hb,hf,_⟩ :=
      vineCut (X := R) hp h1 ⟨w,List.mem_of_getLast? h2,hw⟩
    refine ⟨b,Q,pathWiden hq (fun _ h => h.1),h3,h4,hb,hf,?_⟩
    intro z hz hz'
    exact (hq.2.2.1 z hz').2 (by simpa [verts] using hz)
  by_cases h : R x
  · obtain ⟨b,Q,hq⟩ := single hx hy (adjNe he).symm
    exact ⟨x,y,x,b,[x],Q,he,hxo,hyo,pathSingleton G hx,rfl,rfl,h,
      fun z hz _ => by simpa using hz,hq⟩
  by_cases h' : R y
  · obtain ⟨b,Q,hq⟩ := single hy hx (adjNe he)
    exact ⟨y,x,y,b,[y],Q,adjSym he,hyo,hxo,pathSingleton G hy,rfl,rfl,h',
      fun z hz _ => by simpa using hz,hq⟩
  let L := verts [x,y]
  have hL : 2 ≤ card L := by
    rw [show L = verts [x,y] from rfl,cardList (by simp [adjNe he])]
    exact Nat.le_refl _
  have hl : inside L S := by intro z hz; simp [L,verts] at hz; grind
  have ha : apart L R := by intro z hz; simp [L,verts] at hz; grind
  obtain ⟨u,i,v,j,P,Q,hp,h1,h2,h3,h4,hq,h5,h6,h7,h8,hsep⟩ :=
    twoVines hc hl hr ha hL hR
  have hne : u ≠ v := fun e =>
    hsep u (List.mem_of_head? h1) (e.symm ▸ List.mem_of_head? h5)
  simp [L,verts] at h3 h7
  have huv : adj G u v := by have := adjSym he; grind
  obtain ⟨P',a,hp',hh,ht,ha',hf,hpL⟩ :=
    vineCut (X := R) hp h1 ⟨i,List.mem_of_getLast? h2,h4⟩
  obtain ⟨Q',b,hq',hh',ht',hb',hf',hqL⟩ :=
    vineCut (X := R) hq h5 ⟨j,List.mem_of_getLast? h6,h8⟩
  exact ⟨u,v,a,b,P',Q',huv,by grind,by grind,hp',hh,ht,ha',hf,hq',hh',ht',hb',hf',
    fun z hz hz' => hsep z (hpL _ hz) (hqL _ hz')⟩

/-- Odd case of FKLV Lemma 3.2. Two disjoint paths from an edge missing the
smaller side to the dense subgraph close a cycle of order at least 2t+1. -/
theorem stableDense (ht : 4 ≤ t) (hc : twoConnected G S) (hn : 2*t+1 ≤ card S)
    (hf : circBelow G S (2*t+1)) (he : h (card S) (2*t+1) (t-1) < countIn G S)
    (hD : nearBipartite G S t (t+1) (t-3)) : inH G S (2*t+1) t := by
  -- The density and order bounds are only needed to produce hD in the application.
  have _ := hn
  have _ := he
  obtain ⟨Y,X,hiY,hiX,ha,hY,hX,hm⟩ := hD
  have hap : apart X Y := fun z hz hz' => ha z hz' hz
  have hd : card X * card Y ≤ size (bipart G X Y) + (t-3) := by
    rw [hX,hY,Nat.mul_comm,bipartFlip]
    exact hm
  have hr : inside (unionV X Y) S := fun z hz => hz.elim (hiX z) (hiY z)
  have hR : 2 ≤ card (unionV X Y) := by
    have hle := cardMono (S := X) (T := unionV X Y) (fun _ h => .inl h)
    omega
  obtain ⟨w,hw⟩ := cardPos (S := X) (by omega)
  let B : VSet n := fun z => z = w ∨ Y z
  have hb : card B = 2*t+1-t := by
    have hB : B = verts (w :: vertices Y) := by funext z; simp [B,verts,vertexMem]
    rw [hB,cardList (List.nodup_cons.mpr ⟨fun h => hap _ hw (vertexMem.mp h),distinctVertices _⟩)]
    change card Y + 1 = _
    omega
  refine ⟨Y,B,fun _ h => .inr h,fun z hz =>
    hz.elim (fun e => e.symm ▸ hiX _ hw) (hiY z),hY,hb,?_⟩
  intro e hE
  right
  apply Classical.byContradiction
  intro hnone
  have hxo : ¬ Y e.val.1 := fun h => hnone (.inl h)
  have hyo : ¬ Y e.val.2 := fun h => hnone (.inr h)
  obtain ⟨u,v,a,b,P,Q,huv,hu,hv,hp,h1,h2,ha',hfP,hq,h3,h4,hb',hfQ,hsep⟩ :=
    stableDenseArms hc hr hR hE.2.1 hE.2.2 hxo hyo (edgeAdj hE.1)
  have hne : a ≠ b := fun eq =>
    hsep a (List.mem_of_getLast? h2) (eq.symm ▸ List.mem_of_getLast? h4)
  obtain ⟨T,hpT,hh,hl,hlen⟩ := stableDensePath ht hap hX hY hd ha' hb' hne
  obtain ⟨U,hpU,hhU,hlU,hU,hmU⟩ :=
    kpSplice hp (pathWiden hpT hr) h1 h2 hh hl (fun z hz hz' => hfP z hz (hpT.2.2.1 z hz'))
  obtain ⟨V,hpV,hhV,hlV,hV,_⟩ :=
    kpSplice hpU (vineReversePath hq) hhU hlU (by rw [List.head?_reverse,h4])
      (v := v) (by rw [List.getLast?_reverse,h3]) (fun z hz hz' =>
        (hmU z hz).elim (fun h => False.elim (hsep z h (List.mem_reverse.mp hz')))
          (fun h => hfQ z (List.mem_reverse.mp hz') (hpT.2.2.1 z h)))
  have arm {A : WalkList n} {i j : Fin n} (hh : A.head? = some i)
      (hl : A.getLast? = some j) (hi : ¬ Y i) :
      (if Y j then 1 else 0) + 1 ≤ A.length := by
    split
    · rename_i h
      exact kpTwo hh hl (fun e => hi (e.symm ▸ h))
    cases A with
    | nil => contradiction
    | cons => exact Nat.succ_pos _
  have hpL := arm h1 h2 hu
  have hqL := arm h3 h4 hv
  rw [List.length_reverse] at hV
  have hvL : 2*t+1 ≤ V.length := by omega
  exact Nat.not_lt_of_ge hvL (hf V (kpClose hpV hhV hlV (adjSym huv) (by omega)))

theorem stableCliqueAdj {B : VSet n} {x y : Fin n} (hb : clique G B)
    (hx : B x) (hy : B y) (hn : x ≠ y) : adj G x y := by
  obtain ⟨e,he⟩ := pairExists hn
  have h : e ∈ edgeBetween x y := by simp [he]
  exact ⟨e,h,hb e (by have := pairVertices h;unfold endsIn;grind)⟩

-- A path returning to B after visiting two distinct outside vertices
-- can be extended through all unused clique vertices and closed.
theorem stableCliqueReturn {B : VSet n} {x y u v : Fin n} {P : WalkList n}
    (hk : 9 ≤ k) (hcirc : circBelow G S k) (hi : inside B S)
    (hb : clique G B) (hs : card B = k-2) (hp : pathOn G S P)
    (hu : P.head? = some u) (hv : P.getLast? = some v) (h1 : B u) (h2 : B v)
    (hx : x ∈ P) (hy : y ∈ P) (ho : ¬ B x) (ho' : ¬ B y) (hne : x ≠ y) : False := by
  let F := fun i => ∃ (Q : WalkList n) (w : Fin n), pathOn G S Q ∧ Q.head? = some w ∧
    Q.getLast? = some v ∧ B w ∧ x ∈ Q ∧ y ∈ Q ∧ Q.length = i
  obtain ⟨_,⟨Q,w,hq,hw,hv',hw',hx',hy',rfl⟩,hmax⟩ := attain F n
    ⟨_,P,u,hp,hu,hv,h1,hx,hy,rfl⟩ (by
      rintro _ ⟨Q,_,hq,_,_,_,_,_,rfl⟩
      rw [← cardList hq.2.1];exact cardLe _)
  have hall : inside B (verts Q) := by
    intro z hz
    apply Classical.byContradiction
    intro h
    have ha := stableCliqueAdj hb hz hw' (fun h' => h (h'.symm ▸ List.mem_of_head? hw))
    have h' := pathPrepend hq hw ha (hi _ hz) h
    have hh := hmax _ ⟨_,z,h',rfl,by rw [List.getLast?_cons_of_ne_nil hq.1,hv'],hz,
      List.mem_cons_of_mem _ hx',List.mem_cons_of_mem _ hy',rfl⟩
    rw [List.length_cons] at hh
    omega
  have hl : k ≤ Q.length := by
    have hle : card B + 1 + 1 ≤ Q.length :=
      lenSubset (l := x::y::vertices B) (List.nodup_cons.mpr ⟨by simp [hne,ho],List.nodup_cons.mpr
        ⟨fun hh => ho' (vertexMem.mp hh),distinctVertices B⟩⟩)
        (r := Q) (by
          intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact hx'
          rcases List.mem_cons.mp ha with rfl|ha
          · exact hy'
          exact hall _ (vertexMem.mp ha))
    omega
  have hvw : v ≠ w := by
    intro h
    subst v
    rw [List.head?_eq_getElem?] at hw
    rw [List.getLast?_eq_getElem?] at hv'
    have := indexUnique hq.2.1 hw hv'
    omega
  exact Nat.not_lt_of_ge hl (hcirc _ (kpClose hq hw hv' (stableCliqueAdj hb h2 hw' hvw)
    (by omega)))

theorem stableCliqueIndependent {B : VSet n} (hc : twoConnected G S) (hk : 9 ≤ k)
    (hcirc : circBelow G S k) (hi : inside B S) (hb : clique G B) (hs : card B = k-2)
    {x y : Fin n} (hx : S x) (ho : ¬B x) (hy : S y) (he : adj G x y) : B y := by
  apply Classical.byContradiction
  intro ho'
  let L := verts [x,y]
  have hL : 2 ≤ card L := by rw [show L = verts [x,y] from rfl,cardList (by simp [adjNe he])];exact Nat.le_refl _
  have hl : inside L S := by intro z hz; simp [L,verts] at hz;grind
  have ha : apart L B := by intro z hz; simp [L,verts] at hz;grind
  obtain ⟨a,b,c,d,P,Q,hp,h1,h2,h3,h4,hq,h5,h6,h7,h8,hd⟩ :=
    twoVines hc hl hi ha hL (by omega)
  have hne : a ≠ c := fun h =>
    hd a (List.mem_of_head? h1) (h.symm ▸ List.mem_of_head? h5)
  have hac : adj G a c := by
    simp [L,verts] at h3 h7
    have := adjSym he
    grind
  have hw := kpJoin (vineReversePath hp) hq (by rw [List.getLast?_reverse,h1]) h5
    hac (fun z hz => hd z (List.mem_reverse.mp hz))
  have hh : (P.reverse++Q).head? = some b := by simp [List.head?_append,h2]
  have ht : (P.reverse++Q).getLast? = some d := by simp [List.getLast?_append,h6]
  exact stableCliqueReturn hk hcirc hi hb hs hw hh ht h4 h8
    (List.mem_append.mpr (.inl (List.mem_reverse.mpr (List.mem_of_head? h1))))
    (List.mem_append.mpr (.inr (List.mem_of_head? h5))) (ha _ h3) (ha _ h7) hne

theorem stableCliqueNeighbors {B : VSet n} (hc : twoConnected G S) (hk : 9 ≤ k)
    (hcirc : circBelow G S k) (hi : inside B S) (hb : clique G B) (hs : card B = k-2)
    {x : Fin n} (hx : S x) (ho : ¬B x) :
    ∃ a b, B a ∧ B b ∧ a ≠ b ∧ adj G x a ∧ adj G x b := by
  obtain ⟨u,hu,hne⟩ := vineOther (L := S) (by have := hc.1;omega) x
  obtain ⟨P,hp,h1,h2⟩ := hc.2.1.2 _ _ hx hu
  obtain ⟨a,ha,hxa⟩ := kpNext hp h1 (kpTwo h1 h2 hne.symm)
  have haS := hp.2.2.1 a ha
  have hA := stableCliqueIndependent hc hk hcirc hi hb hs hx ho haS hxa
  have hcard := removeOneCard haS
  obtain ⟨v,hv,hv'⟩ := vineOther (L := without S a) (by have := hc.1;omega) x
  obtain ⟨Q,hq,h3,h4⟩ := (hc.2.2 _ haS).2 x v ⟨hx,adjNe hxa⟩ hv
  obtain ⟨b,hb',hxb⟩ := kpNext hq h3 (kpTwo h3 h4 hv'.symm)
  have hBS := hq.2.2.1 _ hb'
  exact ⟨a,b,hA,stableCliqueIndependent hc hk hcirc hi hb hs hx ho hBS.1 hxb,
    hBS.2.symm,hxa,hxb⟩

theorem stableCliquePair {B : VSet n} (hc : twoConnected G S) (hk : 9 ≤ k)
    (hcirc : circBelow G S k) (hi : inside B S) (hb : clique G B) (hs : card B = k-2)
    {x y a b d : Fin n} (hx : S x) (ho : ¬B x) (hy : S y) (ho' : ¬B y)
    (hne : x ≠ y) (ha : B a) (hb' : B b) (hab : a ≠ b)
    (hxa : adj G x a) (hxb : adj G x b) (hd : B d) (hyd : adj G y d) :
    d = a ∨ d = b := by
  apply Classical.byContradiction
  intro h
  have hC : ∃ c, B c ∧ c ≠ d ∧ adj G y c := by
    obtain ⟨u,v,hu,hv,huv,hyu,hyv⟩ := stableCliqueNeighbors hc hk hcirc hi hb hs hy ho'
    by_cases h : u = d
    · exact ⟨v,hv,h ▸ huv.symm,hyv⟩
    exact ⟨u,hu,h,hyu⟩
  obtain ⟨c,hc',hcd,hyc⟩ := hC
  have short (i j : Fin n) (hij : i ≠ j)
      (hi : adj G x i) (hj : adj G x j)
      (si : S i) (sj : S j) : pathOn G S [i,x,j] := by
    have hp := pathPrepend (pathSingleton G sj) rfl hj hx (by simp [adjNe hj])
    exact pathPrepend hp rfl (adjSym hi) si (by simp [hij,(adjNe hi).symm])
  have hp : ∃ P u, pathOn G S P ∧ P.head? = some u ∧ P.getLast? = some c ∧ B u ∧
      x ∈ P ∧ y ∉ P ∧ d ∉ P := by
    by_cases h1 : c = a
    · subst c
      exact ⟨[b,x,a],b,short b a hab.symm hxb hxa (hi _ hb') (hi _ ha),rfl,rfl,hb',
        by simp,by simp;grind,by simp;grind⟩
    have hp := short a b hab hxa hxb (hi _ ha) (hi _ hb')
    by_cases h2 : c = b
    · subst c
      exact ⟨[a,x,b],a,hp,rfl,rfl,ha,by simp,by simp;grind,by simp;grind⟩
    have hh := pathSnoc hp rfl (stableCliqueAdj hb hb' hc' (Ne.symm h2)) (hi _ hc') (by simp;grind)
    exact ⟨[a,x,b,c],a,hh,rfl,rfl,ha,by simp,by simp;grind,by simp;grind⟩
  obtain ⟨P,u,hp,hh,ht,hu,hx',hy',hd'⟩ := hp
  have hQ := pathSnoc hp ht (adjSym hyc) hy hy'
  have hR := pathSnoc hQ (by simp) hyd (hi _ hd) (by simp [hd',(adjNe hyd).symm])
  exact stableCliqueReturn hk hcirc hi hb hs hR (by simp [List.head?_append,hh])
    (by simp) hu hd (by simp [hx']) (by simp) ho ho' hne

theorem stableLargeClique (hc : twoConnected G S) (hn : k ≤ card S)
    (hk : 9 ≤ k) (hcirc : circBelow G S k) {B : VSet n} (hi : inside B S)
    (hb : clique G B) (hs : card B = k-2) : inH G S k 2 := by
  have hX : ∃ x, S x ∧ ¬ B x := by
    apply Classical.byContradiction
    intro h
    have hl := cardMono (S := S) (T := B) (fun z hz =>
      Classical.byContradiction (fun h' => h ⟨z,hz,h'⟩))
    omega
  obtain ⟨x,hx,ho⟩ := hX
  have hY : ∃ y, S y ∧ ¬ B y ∧ x ≠ y := by
    apply Classical.byContradiction
    intro h
    have hl : card S ≤ card B + 1 := lenSubset (distinctVertices S) (r := x :: vertices B) (by
      intro z hz
      have := vertexMem.mp hz
      rw [List.mem_cons,vertexMem]
      grind)
    omega
  obtain ⟨y,hy,ho',hne⟩ := hY
  obtain ⟨a,b,ha,hb',hab,hxa,hxb⟩ := stableCliqueNeighbors hc hk hcirc hi hb hs hx ho
  obtain ⟨u,v,hu,hv,huv,hyu,hyv⟩ := stableCliqueNeighbors hc hk hcirc hi hb hs hy ho'
  have hpair (z w : Fin n) (hz : S z) (hz' : ¬ B z) (hw : S w)
      (h : adj G z w) : w = a ∨ w = b := by
    have ht := stableCliqueIndependent hc hk hcirc hi hb hs hz hz' hw h
    have hf {d : Fin n} := stableCliquePair (d := d) hc hk hcirc hi hb hs hx ho hy ho' hne ha hb' hab hxa hxb
    by_cases hxz : x = z
    · subst z
      have h1 := hf hu hyu
      have h2 := hf hv hyv
      have h3 := stableCliquePair hc hk hcirc hi hb hs hy ho' hx ho hne.symm hu hv huv hyu hyv ht h
      grind
    exact stableCliquePair hc hk hcirc hi hb hs hx ho hz hz' hxz ha hb' hab hxa hxb ht h
  refine ⟨verts [a,b],B,?_,hi,by rw [cardList (by simp [hab])];rfl,hs,?_⟩
  · intro z hz
    simp [verts] at hz
    grind
  rintro e ⟨he,h1,h2⟩
  have ha := edgeAdj he
  by_cases h : B e.val.1
  · by_cases h' : B e.val.2
    · exact .inl ⟨h,h'⟩
    exact .inr (.inl (by simpa [verts] using hpair _ _ h2 h' h1 (adjSym ha)))
  exact .inr (.inr (by simpa [verts] using hpair _ _ h1 h h2 ha))

theorem sixCountStep {R : Graph n} {B : VSet n} {x : Fin n} (hx : B x) :
    countIn R B + countIn R (outside (without B x)) ≤
      countIn R (without B x) + countIn R (outside B) + deg R x := by
  let D := without B x
  let L : Graph n := fun e => R e ∧ incident e x ∧ endsIn B e
  let M : Graph n := fun e => R e ∧ incident e x ∧ endsIn (outside D) e
  have hl := splitSize (induced R B) (induced R D) L
    (by unfold D L induced endsIn incident without; grind)
    (by unfold D L induced endsIn incident without; grind)
  have hm := splitSize (induced R (outside D)) (induced R (outside B)) M
    (by unfold M D induced endsIn incident outside without; grind)
    (by unfold M D induced endsIn incident outside without; grind)
  have he := splitSize (fun e => R e ∧ incident e x) L M
    (by unfold L M D endsIn incident outside without; grind)
    (by
      intro e
      have h : e.val.1 ≠ e.val.2 := by have := e.property; omega
      unfold L M D endsIn incident outside without
      grind)
  have hv := incidentBound R x
  unfold countIn
  unfold D at *
  omega

theorem sixCliqueCap (R : Graph n) (B : VSet n) :
    countIn R B ≤ chooseTwo (card B) := by
  rw [← cliqueCount]
  apply lenSubset (edgeListNodup (induced R B)) (r := edges (endsIn B))
  intro e he
  exact (memEdges _).2 ((memEdges _).1 he).2

theorem sixCount {R : Graph n} {B : VSet n} {k : Nat}
    (hl : ∀ v, B v → deg R v ≤ k) :
    size R + countIn R B ≤ countIn R (outside B) + k * card B := by
  by_cases h : 0 < card B
  · obtain ⟨x,hx⟩ := cardPos h
    have hd := removeOneCard hx
    have hst := sixCountStep (R := R) hx
    have hi := sixCount (R := R) (B := without B x) (k := k) (fun v hv => hl v hv.1)
    rw [← hd, Nat.mul_add, Nat.mul_one]
    have := hl x hx
    omega
  · have hc : card B = 0 := by omega
    have hz := sixCliqueCap R B
    rw [hc] at hz
    have h0 : chooseTwo 0 = 0 := by decide
    have hm : induced R (outside B) = R := by
      have hx : ∀ v, ¬ B v := by
        intro v hv
        have := removeOneCard hv
        omega
      funext e
      simp [induced, outside, endsIn, hx]
    unfold countIn at *
    rw [hm]
    omega
termination_by card B
decreasing_by omega

theorem stableSplit {A : VSet n} (ha : inside A S) :
    card A + card (fun x => S x ∧ ¬ A x) = card S := by
  let B : VSet n := fun x => S x ∧ ¬ A x
  refine Nat.le_antisymm (disjointCard (T := B) (fun _ h h' => h'.2 h) ha (fun _ h => h.1)) ?_
  have hs := lenSubset (distinctVertices S) (r := vertices A ++ vertices B) (by
    intro v hv
    by_cases h : A v
    · exact List.mem_append_left _ (vertexMem.mpr h)
    exact List.mem_append_right _ (vertexMem.mpr ⟨vertexMem.mp hv,h⟩))
  rw [List.length_append] at hs
  exact hs

theorem stableEdgeSplit {A : VSet n} (ha : inside A S) (G : Graph n) :
    countIn G S = countIn G A + countIn G (fun x => S x ∧ ¬ A x) +
      size (bipart G A (fun x => S x ∧ ¬ A x)) := by
  let B : VSet n := fun x => S x ∧ ¬ A x
  let R : Graph n := fun e => induced G A e ∨ induced G B e
  have hh := splitSize R (induced G A) (induced G B) (fun _ => Iff.rfl)
    (by unfold induced endsIn B; grind)
  have hs := splitSize (induced G S) R (bipart G A B)
    (by unfold R induced endsIn bipart B; unfold inside at ha; grind)
    (by unfold R induced endsIn bipart B; grind)
  unfold countIn
  rw [hs,hh]

theorem stableCliques (G : Graph n) (A : VSet n) : countIn G A ≤ chooseTwo (card A) := by
  rw [← cliqueCount]
  exact lenSubset (edgeListNodup (induced G A)) (r := edges (endsIn A))
    (fun e he => (memEdges _).mpr ((memEdges _).mp he).2)

theorem stableResidual {A : VSet n} (ht : 4 ≤ t) (ha : inside A S)
    (hs : card S = 2*t+1) (hc : card A = t-1)
    (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    4 ≤ countIn G (fun x => S x ∧ ¬ A x) := by
  let B : VSet n := fun x => S x ∧ ¬ A x
  have hb : card B = t+2 := by
    have := stableSplit ha
    unfold B
    omega
  have he' := stableEdgeSplit ha G
  have hu := stableCliques G A
  have hv := bipartMax (X := A) (Y := B) G (fun _ h h' => h'.2 h)
  rw [hc] at hu
  rw [hc,hb,show t+2 = t-1+3 by omega,Nat.mul_add,Nat.mul_succ] at hv
  unfold h at he
  rw [hs,show 2*t+1-(t-1) = t-1+1+1+1 by omega, Nat.add_sub_cancel_left,
    nextChoose,nextChoose,nextChoose] at he
  unfold B at hv
  omega

/-- Distinct edges internal to B have no common endpoint. -/
def stableMatching (G : Graph n) (B : VSet n) :=
  ∀ e f, induced G B e → induced G B f → ∀ v, incident e v → incident f v → e = f

-- Each low vertex is adjacent to the t−1 universal vertices, so at most
-- one of its neighbors can be low.
theorem stableLowMatching (ht : 4 ≤ t) (ha : inside A S) (hc : card A = t-1)
    (hu : ∀ x y, A x → S y → x ≠ y → adj G x y)
    (hd : ∀ x, S x → ¬ A x → degreeIn G S x ≤ t) :
    stableMatching G (fun x => S x ∧ ¬ A x) := by
  intro e f he hf v hve hvf
  have hv : S v ∧ ¬ A v := hve.elim (fun h => h.symm ▸ he.2.1) (fun h => h.symm ▸ he.2.2)
  have hneigh (d : Edge n) (h : induced G (fun x => S x ∧ ¬ A x) d) (hi : incident d v) :
      ¬ A (other v d) ∧ neighbors (induced G S) v (other v d) := by
    refine ⟨?_,d,by simp [recover hi],h.1,h.2.1.1,h.2.2.1⟩
    unfold other
    split
    · exact h.2.2.2
    exact h.2.1.2
  obtain ⟨hx,hvx⟩ := hneigh e he hve
  obtain ⟨hy,hvy⟩ := hneigh f hf hvf
  have heq : other v e = other v f := by
    apply Classical.byContradiction
    intro h
    have hnd : (other v e::other v f::vertices A).Nodup := by
      simp [h,hx,hy,distinctVertices]
    have hle : card A+2 ≤ degreeIn G S v := by
      apply lenSubset hnd
      intro z hz
      apply vertexMem.mpr
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hvx
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hvy
      have haz := vertexMem.mp hz
      have hsz := ha _ haz
      obtain ⟨d,hd',hg⟩ := adjSym (hu z v haz hv.1 (fun h => hv.2 (h ▸ haz)))
      exact ⟨d,hd',hg,by have := pairVertices hd';unfold endsIn;grind⟩
    have := hd v hv.1 hv.2
    omega
  have h := recover hve
  rw [heq,recover hvf] at h
  exact (List.cons.inj h).1.symm

theorem stableTakePiece {B : VSet n} {a d : Nat}
    (hm : stableMatching G B) (hb : card B = a+1+d)
    (hd : d ≤ a+1) (he : d ≤ countIn G B) :
    ∃ P D r, pathOn G B P ∧ inside D B ∧ apart (verts P) D ∧
      card D + P.length = card B ∧ card D = a+r ∧ r ≤ a ∧ r ≤ countIn G D := by
  by_cases h : d = 0
  · obtain ⟨x,hx⟩ := cardPos (S := B) (by omega)
    have := removeOneCard hx
    refine ⟨[x],without B x,0,pathSingleton G hx,fun _ h => h.1,
      fun _ h h' => h'.2 (List.mem_singleton.mp h),?_,by omega,Nat.zero_le _,Nat.zero_le _⟩
    rw [List.length_singleton];omega
  obtain ⟨e,he'⟩ := List.exists_mem_of_length_pos (l := edges (induced G B))
    (Nat.lt_of_lt_of_le (show 0 < d by omega) he)
  have hg := (memEdges _).mp he'
  have hx := hg.2.1
  have hy := hg.2.2
  have hxy := edgeAdj hg.1
  have hne := adjNe hxy
  let D := without (without B e.val.1) e.val.2
  have hsize : card D+2 = card B := by
    have := removeOneCard hx
    have := removeOneCard (X := without B e.val.1) (x := e.val.2) ⟨hy,hne.symm⟩
    unfold D;omega
  have hrem : countIn G B ≤ countIn G D+1 := by
    apply lenSubset (edgeListNodup _) (r := e::edges (induced G D))
    intro f hf
    have hgf := (memEdges _).mp hf
    by_cases eq : f = e
    · exact List.mem_cons.mpr (.inl eq)
    have h1 : ¬ incident f e.val.1 := fun h' => eq (hm f e hgf hg _ h' (.inl rfl))
    have h2 : ¬ incident f e.val.2 := fun h' => eq (hm f e hgf hg _ h' (.inr rfl))
    have hb' := hgf.2
    refine List.mem_cons.mpr (.inr ((memEdges _).mpr ⟨hgf.1,?_⟩))
    unfold D endsIn without
    unfold incident at h1 h2
    unfold endsIn at hb'
    grind
  refine ⟨[e.val.1,e.val.2],D,d-1,pathPrepend (pathSingleton G hy) rfl hxy hx (by simp [hne]),
    fun _ h => h.1.1,?_,?_,by omega,by omega,by omega⟩
  · intro w hw hw'
    exact (List.mem_cons.mp hw).elim hw'.1.2 (fun h => hw'.2 (List.mem_singleton.mp h))
  · exact hsize

-- Alternate universal vertices with paths on B. Use d two-vertex paths,
-- followed by singletons, to account for the d extra vertices in B.
theorem stableWeavePath {A B : VSet n} {d : Nat}
    (ha : inside A S) (hb : inside B S) (hdis : apart A B)
    (hu : ∀ x y, A x → S y → x ≠ y → adj G x y) (hm : stableMatching G B)
    (hc : card B = card A+d) (hn : 0 < card A) (hd : d ≤ card A) (he : d ≤ countIn G B) :
    ∃ P x, pathOn G S P ∧ P.head? = some x ∧ A x ∧
      inside (verts P) (unionV A B) ∧ P.length = card A + card B := by
  generalize hk : card A = k
  induction k using Nat.strongRecOn generalizing A B d with
  | ind k ih =>
    obtain ⟨x,hx⟩ := cardPos hn
    let C := without A x
    have hC : card C+1 = card A := removeOneCard hx
    obtain ⟨P,D,r,hp,hi,hpd,hsize,hD,hr,he'⟩ :=
      stableTakePiece (a := card C) hm (by omega) (by omega) he
    have hfirst := List.head?_eq_some_head hp.1
    generalize P.head hp.1 = y at hfirst
    have hy := hp.2.2.1 y (List.mem_of_head? hfirst)
    have hxy := hu x y hx (hb _ hy) (fun h => hdis _ hx (h.symm ▸ hy))
    have hxp := pathPrepend (pathWiden hp hb) hfirst hxy (ha x hx)
      (fun hx' => hdis _ hx (hp.2.2.1 _ hx'))
    have hsub : inside (verts (x::P)) (unionV A B) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inl hx
      exact Or.inr (hp.2.2.1 _ hz)
    by_cases h0 : card C = 0
    · exact ⟨x::P,x,hxp,rfl,hx,hsub,by rw [List.length_cons];omega⟩
    have hm' : stableMatching G D :=
      fun e f h g => hm e f ⟨h.1,hi _ h.2.1,hi _ h.2.2⟩ ⟨g.1,hi _ g.2.1,hi _ g.2.2⟩
    obtain ⟨Q,w,hq,hw,hw',hqs,hql⟩ := ih (card C) (by omega) (A := C) (B := D)
      (fun _ h => ha _ h.1) (fun _ h => hb _ (hi _ h)) (fun _ h h' => hdis _ h.1 (hi _ h'))
      (fun i j h => hu i j h.1) hm' hD (by omega) hr he' rfl
    have hap : apart (verts (x::P)) (verts Q) := by
      intro z hz hz'
      rcases hqs z hz' with h|h
      · exact (List.mem_cons.mp hz).elim h.2 (fun h' => hdis z h.1 (hp.2.2.1 _ h'))
      exact (List.mem_cons.mp hz).elim (fun eq => hdis x hx (eq ▸ hi _ h)) (fun h' => hpd z h' h)
    have hlast := List.getLast?_eq_some_getLast hxp.1
    generalize (x::P).getLast hxp.1 = z at hlast
    have hz := List.mem_of_getLast? hlast
    have hwz := hu w z hw'.1 (hxp.2.2.1 z hz)
      (fun h => hap z hz (h ▸ List.mem_of_head? hw))
    refine ⟨_,x,kpJoin hxp hq hlast hw (adjSym hwz) hap,rfl,hx,?_,?_⟩
    · intro i hh
      rcases List.mem_append.mp hh with h|h
      · exact hsub _ h
      exact (hqs _ h).imp (fun h' => h'.1) (hi i)
    rw [List.length_append,List.length_cons]
    omega

theorem stableWeave (ht : 4 ≤ t) (ha : inside A S) (hs : card S = 2*t+1) (hc : card A = t-1)
    (hu : ∀ x y, A x → S y → x ≠ y → adj G x y)
    (hd : ∀ x, S x → ¬ A x → degreeIn G S x ≤ t)
    (he : h (card S) (2*t+1) (t-1) < countIn G S) : hasCycle G S (card S) := by
  have hm := stableLowMatching ht ha hc hu hd
  have hsplit := stableSplit ha
  have hcount := stableResidual ht ha hs hc he
  obtain ⟨P,x,hp,hx,hax,_,hl⟩ := stableWeavePath (d := 3) ha (fun _ h => h.1)
    (fun _ h h' => h'.2 h) hu hm (by omega) (by omega) (by omega) (by omega)
  have hy := List.getLast?_eq_some_getLast hp.1
  generalize P.getLast hp.1 = y at hy
  have hne : x ≠ y := by
    intro h
    subst y
    rw [List.head?_eq_getElem?] at hx
    rw [List.getLast?_eq_getElem?] at hy
    have := indexUnique hp.2.1 hx hy
    omega
  have hxy := hu x y hax (hp.2.2.1 _ (List.mem_of_getLast? hy)) hne
  exact ⟨P,kpClose hp hx hy (adjSym hxy) (by omega),hl.trans hsplit⟩

theorem stableLowCount {d : Nat} (hi : inside X S)
    (hl : ∀ x, X x → degreeIn G S x ≤ d) :
    countIn G S + countIn G X ≤ countIn G (fun x => S x ∧ ¬X x) + d * card X := by
  have h := sixCount (B := X) (R := induced G S) hl
  have h1 : induced (induced G S) X = induced G X := by
    funext e
    apply propext
    unfold induced endsIn
    unfold inside at hi
    grind
  have h2 : induced (induced G S) (outside X) = induced G (fun x => S x ∧ ¬X x) := by
    funext e
    apply propext
    unfold induced endsIn outside
    grind
  unfold countIn at *
  rw [h1,h2] at h
  exact h

theorem stableCutGap {r : Nat} (ht : 4 ≤ t) (hr : r < t)
    (he : h (2*t+1) (2*t+1) (t-1) < chooseTwo (2*t+1-r) + r*r) :
    3*r < t+4 := by
  apply Nat.lt_of_not_ge
  intro hbad
  unfold h at he
  rw [show 2*t+1-(t-1) = t+2 by omega,Nat.add_sub_cancel_left] at he
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ t by omega)
  rw [show 2*(r+1+d)+1-r = r+2*d+3 by omega, show r+1+d-1 = r+d by omega] at he
  have := twiceChoose (r+1+d+2)
  have := twiceChoose (r+2*d+3)
  have := Nat.mul_le_mul_left d hbad
  grind

theorem stableFew {a b : Nat} (ht : 4 ≤ t) (hs : a + b = 2*t+1)
    (he : 2*h (2*t+1) (2*t+1) (t-1) < 2*chooseTwo a + a*b + t*b) :
    t-1 ≤ a := by
  apply Nat.le_of_not_gt
  intro hbad
  unfold h at he
  rw [show 2*t+1-(t-1) = t+2 by omega,Nat.add_sub_cancel_left] at he
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show a+2 ≤ t by omega)
  rw [show a+2+d-1 = a+1+d by omega,show b = a+5+2*d by omega] at he
  have := twiceChoose a
  have := twiceChoose (a+2+d+2)
  have : 0 ≤ d*a := Nat.zero_le _
  have : 0 ≤ d*d := Nat.zero_le _
  grind

theorem stableMany {A : VSet n} (ht : 4 ≤ t) (ha : inside A S)
    (hs : card S = 2*t+1) (hd : ∀ x, S x → ¬ A x → degreeIn G S x ≤ t)
    (he : h (card S) (2*t+1) (t-1) < countIn G S) : t-1 ≤ card A := by
  let B : VSet n := fun x => S x ∧ ¬A x
  have hs' : card A + card B = 2*t+1 := (stableSplit ha).trans hs
  have h1 : countIn G S = countIn G A + countIn G B + size (bipart G A B) :=
    stableEdgeSplit ha G
  have h2 := stableCliques G A
  have h3 := bipartMax (X := A) (Y := B) G (fun _ h h' => h'.2 h)
  have h4 := stableLowCount (G := G) (S := S) (X := B) (d := t)
    (fun _ h => h.1) (fun x h => hd x h.1 h.2)
  have h5 : (fun x => S x ∧ ¬ B x) = A := by
    funext x
    apply propext
    unfold B
    unfold inside at ha
    grind
  rw [h5] at h4
  rw [hs] at he
  exact stableFew ht hs' (by omega)

theorem stableFirstNeighbor (hc : connected G S) (hs : 2 ≤ card S)
    (hx : S x) : ∃ y, S y ∧ adj G x y := by
  apply Classical.byContradiction
  intro hn
  have hs' := propagate (x := x) (T := fun y => y = x) hc hx rfl
    (by rintro i j rfl _ hj h; exact (hn ⟨j,hj,h⟩).elim)
  have hu : card S ≤ 1 := lenSubset (distinctVertices S) (r := [x])
    (fun y hy => List.mem_singleton.mpr (hs' _ (vertexMem.mp hy)))
  omega

theorem stableNeigh (hx : S x) (hy : S y) (ha : adj G x y) :
    neighbors (induced G S) x y := by
  obtain ⟨e,he,hg⟩ := ha
  have := pairVertices he
  exact ⟨e,he,hg,by unfold endsIn; grind⟩

theorem stableMin (hc : twoConnected G S) (hx : S x) : 2 ≤ degreeIn G S x := by
  obtain ⟨y,hy,ha⟩ := stableFirstNeighbor hc.2.1 (by have := hc.1; omega) hx
  obtain ⟨z,hz,hb⟩ := stableFirstNeighbor (hc.2.2 _ hy)
    (by have := removeOneCard hy; have := hc.1; omega) ⟨hx,adjNe ha⟩
  have hn : [z,y].Nodup := by simp [hz.2]
  apply lenSubset hn (r := vertices (neighbors (induced G S) x))
  intro v hv
  apply vertexMem.mpr
  rcases List.mem_cons.mp hv with rfl|hv
  · exact stableNeigh hx hz.1 hb
  obtain rfl := List.mem_singleton.mp hv
  exact stableNeigh hx hy ha

theorem stableSum (hc : twoConnected G S) (hf : circBelow G S k) (hs : card S = k)
    (hl : longNonedges G S k) (hx : S x) (hy : S y) (hn : x ≠ y) (ha : ¬ adj G x y) :
    degreeIn G S x + degreeIn G S y < k := by
  obtain ⟨P,hp,h1,h2,hlen⟩ := hl x y hx hy hn ha
  have he : verts P = S := by
    funext u
    apply propext
    refine ⟨hp.2.2.1 u,fun hu => ?_⟩
    apply Classical.byContradiction
    intro hn'
    have := cardStrict hp.2.2.1 hu hn'
    rw [cardList hp.2.1] at this
    omega
  obtain ⟨Q,hq,hb⟩ := kopylovPathCycle hc hp h1 h2 hn
  rw [he] at hb
  have := hf _ hq
  omega

theorem stableHigh (ht : 4 ≤ t) (hs : card S = 2*t+1) (hc : twoConnected G S)
    (hf : circBelow G S (2*t+1)) (hl : longNonedges G S (2*t+1))
    (he : h (card S) (2*t+1) (t-1) < countIn G S)
    (hx : S x) (hd : t < degreeIn G S x) (hy : S y) (hne : x ≠ y) (ha : ¬adj G x y) :
    ∃ r, 2 ≤ r ∧ 3*r < t+4 ∧ ∃ X, inside X S ∧ card X = r ∧
      ∀ u, X u → degreeIn G S u ≤ r := by
  let D := neighbors (induced G S) x
  let X : VSet n := fun v => without S x v ∧ ¬ D v
  have hD : inside D (without S x) := by
    intro v hv
    refine ⟨?_,(adjNe hv).symm⟩
    obtain ⟨e,hm,_,hg⟩ := hv
    have := pairVertices hm
    unfold endsIn at hg
    grind
  have hS : degreeIn G S x + card X = card (without S x) := stableSplit hD
  have hr : card X < t := by have := removeOneCard hx; omega
  have hb : 2 ≤ card X := by
    have := stableMin hc hy
    have := stableSum hc hf hs hl hx hy hne ha
    have := removeOneCard hx
    omega
  have hi : inside X S := fun _ h => h.1.1
  have hu : ∀ u, X u → degreeIn G S u ≤ card X := by
    intro v hv
    have := stableSum hc hf hs hl hx hv.1.1 hv.1.2.symm
      (fun h => hv.2 (stableNeigh hx hv.1.1 h))
    have := removeOneCard hx
    omega
  refine ⟨card X,hb,stableCutGap ht hr ?_,X,hi,rfl,hu⟩
  have h1 := stableLowCount hi hu
  have h2 := stableCliques G (fun u => S u ∧ ¬X u)
  have h3 := stableSplit hi
  rw [show card (fun u => S u ∧ ¬ X u) = 2*t+1-card X by omega] at h2
  rw [hs] at he
  omega

theorem stableBoundary {A : VSet n} (ht : 4 ≤ t) (ha : inside A S)
    (hs : card S = 2*t+1) (hc : twoConnected G S)
    (hf : circBelow G S (2*t+1))
    (hu : ∀ x y, A x → S y → x ≠ y → adj G x y)
    (hd : ∀ x, S x → ¬ A x → degreeIn G S x ≤ t)
    (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    inH G S (2*t+1) t := by
  have hlo := stableMany ht ha hs hd he
  have hc' := coreComplete (X := A) (G := G) (fun x y hx hy => hu _ _ hx (ha _ hy))
  have hA := saturatedCliqueBound (by omega) (by omega) hc hf ha hc'
  have hb := stableSplit ha
  obtain ⟨x,hx,hxn⟩ := cardPos (S := fun u => S u ∧ ¬ A u) (by omega)
  have hsub : ∀ v, S v → ¬ A v → inside A (neighbors (induced G S) v) := by
    intro v hv hv' u hu'
    exact stableNeigh hv (ha _ hu') (adjSym (hu u v hu' hv (fun h => hv' (h ▸ hu'))))
  have hhi : card A ≤ t := Nat.le_trans (cardMono (hsub x hx hxn)) (hd x hx hxn)
  have heq : card A = t := by
    by_cases ht' : card A = t-1
    · obtain ⟨P,hp,hl⟩ := stableWeave ht ha hs ht' hu hd he
      have := hf P hp
      omega
    omega
  let B : VSet n := fun u => A u ∨ u = x
  have hB : card B = t+1 := by
    have hh := removeOneCard (X := B) (x := x) (Or.inr rfl)
    have hba : without B x = A := by
      funext v
      apply propext
      unfold B without
      grind
    rw [hba] at hh
    omega
  refine ⟨A,B,fun _ h => Or.inl h,?_,heq,by omega,?_⟩
  · intro u hv
    rcases hv with hv|rfl
    · exact ha _ hv
    exact hx
  intro e he'
  apply Or.inr
  apply Classical.byContradiction
  intro h
  have h1 : ¬ A e.val.1 := fun ha => h (Or.inl ha)
  have h2 : ¬ A e.val.2 := fun ha => h (Or.inr ha)
  have h3 := cardStrict (hsub _ he'.2.1 h1) (edgeAdj he') h2
  change card A < degreeIn G S e.val.1 at h3
  have := hd _ he'.2.1 h1
  omega

theorem stableDegree (ht : 4 ≤ t) (hs : card S = 2*t+1) (hc : twoConnected G S)
    (hf : circBelow G S (2*t+1))
    (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    inH G S (2*t+1) t ∨ ∃ r, 2 ≤ r ∧ 3*r < t+4 ∧ ∃ X, inside X S ∧ card X = r ∧
      ∀ x, X x → degreeIn G S x ≤ r := by
  obtain ⟨H,hr,hc',hf',hl⟩ := saturate hc hf
  have he' : h (card S) (2*t+1) (t-1) < countIn H S := by
    apply Nat.lt_of_lt_of_le he
    apply lenSubset (edgeListNodup (induced G S)) (r := edges (induced H S))
    intro e hm
    obtain ⟨hg,hv⟩ := (memEdges e).mp hm
    exact (memEdges e).mpr ⟨hr _ hg,hv⟩
  by_cases hk : ∃ x y, S x ∧ S y ∧ t < degreeIn H S x ∧ x ≠ y ∧ ¬ adj H x y
  · right
    obtain ⟨x,y,hx,hy,hd,hne,ha⟩ := hk
    obtain ⟨r,h1,h2,X,hi,hcard,hu⟩ := stableHigh ht hs hc' hf' hl he' hx hd hy hne ha
    refine ⟨r,h1,h2,X,hi,hcard,fun u hv => Nat.le_trans ?_ (hu u hv)⟩
    apply cardMono
    rintro v ⟨e,hm,hg,hv⟩
    exact ⟨e,hm,hr e hg,hv⟩
  left
  let A : VSet n := fun x => S x ∧ ∀ y, S y → x ≠ y → adj H x y
  have hd : ∀ x, S x → ¬A x → degreeIn H S x ≤ t := by
    intro x hx hn
    apply Nat.le_of_not_gt
    intro hh
    apply hn
    exact ⟨hx,fun y hy hne => Classical.byContradiction (fun ha => hk ⟨x,y,hx,hy,hh,hne,ha⟩)⟩
  obtain ⟨U,V,hi,hj,hu,hv,hg⟩ := stableBoundary ht (A := A) (fun _ h => h.1) hs hc' hf'
    (fun _ _ h hy => h.2 _ hy) hd he'
  exact ⟨U,V,hi,hj,hu,hv,fun e h => hg _ ⟨hr _ h.1,h.2⟩⟩

end
end Papers.arxiv_2612_35802
