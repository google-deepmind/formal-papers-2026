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

public import Papers.arxiv_2612_35802.Outside
public import Papers.arxiv_2612_35802.Bounds

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n k t : Nat} {G : Graph n} {S : VSet n}

/- Equality in the longest-path bound for minimum degree t and
   circumference at most 2t. -/
section DiracSeparate
variable {L R : VSet n} {P Q A B C : WalkList n} {u v i j : Fin n}

theorem diracSeparate (hc : twoConnected G S)
    (hA : pathOn G S A) (hB : pathOn G S B)
    (hu : A.head? = some u) (hv : B.head? = some v)
    (hi : A.getLast? = some i) (hj : B.getLast? = some j)
    (hui : adj G u i) (hvj : adj G v j)
    (ha : apart (verts A) (verts B)) (ht : vineLink G S (verts A) (verts B) i j P) :
    ∃ T, cycleOn G S T ∧ hits (neighbors G u) A + hits (neighbors G v) B + 1 ≤ T.length := by
  have hL : 2 ≤ card (verts A) := by rw [cardList hA.2.1];exact kpTwo hu hi (adjNe hui)
  have hR : 2 ≤ card (verts B) := by rw [cardList hB.2.1];exact kpTwo hv hj (adjNe hvj)
  obtain ⟨a,b,c,d,U,V,hp,hq,hd,hor,hor'⟩ := vinePair hc hA.2.2.1 hB.2.2.1 ha hL hR ht
  have hca : c ≠ a := fun h => hd c (h.symm ▸ List.mem_of_head? hp.2.1) (List.mem_of_head? hq.2.1)
  have hbd : b ≠ d := fun h => hd d (h ▸ List.mem_of_getLast? hp.2.2.1) (List.mem_of_getLast? hq.2.2.1)
  obtain ⟨X,hX,h1,h2,hxl⟩ := kpFanOrient hA hu hi hui hq.2.2.2.1 hp.2.2.2.1 hca hor.symm
  obtain ⟨Y,hY,h3,h4,hyl⟩ := kpFanOrient hB hv hj hvj hp.2.2.2.2.1 hq.2.2.2.2.1 hbd hor'
  obtain ⟨T,hT,h⟩ := kpDouble hA.2.2.1 hB.2.2.1 ha hp hq hd hX hY h1 h2 h3 h4
  exact ⟨T,hT,by omega⟩

theorem diracTouch (hc : twoConnected G S)
    (hA : pathOn G S A) (hB : pathOn G S B)
    (hu : A.head? = some u) (hv : B.head? = some v)
    (hi : A.getLast? = some i) (hj : B.getLast? = some i)
    (hui : adj G u i) (hvi : adj G v i)
    (ha : ∀ z ∈ A, z ∈ B → z = i) :
    ∃ T, cycleOn G S T ∧ hits (neighbors G u) A + hits (neighbors G v) B + 1 ≤ T.length := by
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

theorem diracOrdered (hc : twoConnected G S)
    (hp : pathOn G S P) (hu : P.head? = some u) (hv : P.getLast? = some v)
    (hnu : ∃ z ∈ P, neighbors G u z) (hnv : ∃ z ∈ P, neighbors G v z)
    (hnone : ¬ ∃ k, kpCross G P u v k) :
    ∃ T, cycleOn G S T ∧ hits (neighbors G u) P + hits (neighbors G v) P + 1 ≤ T.length := by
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
    apply diracTouch hc hleft (vineReversePath hright) hu' hv' (by simp)
      (by rw [List.getLast?_reverse];rfl) hui hvj
    intro z hz hz'
    exact List.mem_singleton.mp ((List.mem_append.mp hz).resolve_left
      (fun h => (List.nodup_append.mp hp.2.1).2.2 z h z (List.mem_reverse.mp hz') rfl))
  | cons w B =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hbc
    obtain ⟨ha,ht⟩ := kpTrunk hp
    exact diracSeparate hc hleft (vineReversePath hright) hu' hv' (by simp)
      (by rw [List.getLast?_reverse];rfl) hui hvj ha ht

theorem diracCross (hc : twoConnected G S) (ht : 4 ≤ t)
    (hcirc : circBelow G S (2*t+1)) (hd : ∀ z, S z → t ≤ degreeIn G S z)
    (hp : longest G S P) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    ∃ k, kpCross G P u v k := by
  apply Classical.byContradiction
  intro hnone
  have ha {i j : Fin n} (h : neighbors (induced G S) i j) : adj G i j ∧ S j := by
    obtain ⟨e,he,hg,h1,h2⟩ := h
    exact ⟨⟨e,he,hg⟩,by rcases (pairEnds he).2.1 with rfl|rfl <;> assumption⟩
  have hl {i : Fin n} (hi : P.head? = some i ∨ P.getLast? = some i) :
      t ≤ hits (neighbors G i) P ∧ ∃ z ∈ P, neighbors G i z := by
    have hi' : i ∈ P := hi.elim List.mem_of_head? List.mem_of_getLast?
    have hdeg := hd i (hp.1.2.2.1 _ hi')
    have hmem (j : Fin n) (h : neighbors (induced G S) i j) : j ∈ P := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨he,hj⟩ := ha h
      rcases hi with h1|h1
      · have := hp.2 _ (pathPrepend hp.1 h1 (adjSym he) hj hn)
        simp at this
        omega
      have := hp.2 _ (pathSnoc hp.1 h1 he hj hn)
      simp at this
      omega
    constructor
    · apply Nat.le_trans hdeg
      apply lenSubset (distinctVertices (neighbors (induced G S) i))
      intro j hj
      have h := vertexMem.mp hj
      exact List.mem_filter.mpr ⟨hmem _ h,decide_eq_true (show neighbors G i j from (ha h).1)⟩
    unfold degreeIn deg at hdeg
    obtain ⟨z,hz⟩ := cardPos (S := neighbors (induced G S) i) (by omega)
    exact ⟨z,hmem _ hz,(ha hz).1⟩
  obtain ⟨h1,h2⟩ := hl (.inl hu)
  obtain ⟨h3,h4⟩ := hl (.inr hv)
  obtain ⟨Q,hq,hQ⟩ := diracOrdered hc hp.1 hu hv h2 h4 hnone
  have := hcirc Q hq
  omega

end DiracSeparate

-- A neighbor pair consecutive on the cycle would allow insertion of x.
theorem diracRimSpace {t : Nat} {Q C : WalkList n} {x : Fin n}
    (hf : circBelow G S (2*t+1)) (hc : cycleOn G S C) (hlen : C.length = 2*t)
    (hs : S x) (hx : x ∉ C) (hq : pathOn (cycleGraph C) (allV n) Q) :
    spaced (neighbors G x) Q := by
  intro i a b h1 h2 ha hb
  have hne : a ≠ b := adjNe (indexAdj hq.2.2.2 hq.2.1 h1 h2)
  obtain ⟨e,he⟩ := pairExists hne
  have hem : e ∈ edgeBetween a b := by simp [he]
  have hpair := pairVertices hem
  have hc' : cycleOn G (allV n) C := ⟨hc.1,hc.2.1,fun _ _ => trivial,hc.2.2.2⟩
  unfold neighbors at ha hb
  obtain ⟨R,hr,hp⟩ := insertCycle hc' hx (hq.2.2.2 _ (indexEdge h1 h2 hem))
    (by grind) (by grind)
  have hi : inside (verts R) S := by
    intro z hz
    rcases List.mem_cons.mp (hp.mem_iff.mpr hz) with rfl|h
    · exact hs
    exact hc.2.2.1 _ h
  have := hf R ⟨hr.1,hr.2.1,hi,hr.2.2.2⟩
  rw [← hp.length_eq,List.length_cons,hlen] at this
  omega

theorem diracRimRotate {t : Nat} {C : WalkList n} {x v : Fin n}
    (hf : circBelow G S (2*t+1)) (hc : cycleOn G S C) (hlen : C.length = 2*t)
    (hs : S x) (hx : x ∉ C) (ha : t ≤ hits (neighbors G x) C)
    (hv : v ∈ C) (hne : ¬ adj G x v) :
    hits (neighbors G x) C = t ∧
      ∃ Q, pathOn G S Q ∧ C.Perm Q ∧ Q.getLast? = some v ∧
        ∀ i y, Q[i]? = some y → (adj G x y ↔ i%2 = 0) := by
  have hc' : cycleOn (cycleGraph C) (allV n) C :=
    ⟨hc.1,hc.2.1,fun _ _ => trivial,fun _ h => h⟩
  obtain ⟨P,hp,hperm,hh⟩ := cycleStart hc' hv
  have hq := vineReversePath hp
  have hpq := hperm.trans (List.reverse_perm P).symm
  have ht : P.reverse.getLast? = some v := by rw [List.getLast?_reverse,hh]
  have hsp := diracRimSpace hf hc hlen hs hx hq
  have he : ∀ w, P.reverse.getLast? = some w → ¬ neighbors G x w := by
    intro w hw
    rw [ht] at hw
    exact (Option.some.inj hw) ▸ hne
  obtain ⟨hcap,halt⟩ := spacedBound hsp he
  have hcnt : hits (neighbors G x) C = hits (neighbors G x) P.reverse :=
    (hpq.filter _).length_eq
  have hl := hpq.length_eq
  exact ⟨by omega,P.reverse,⟨hq.1,hq.2.1,fun _ h => hc.2.2.1 _ (hpq.mem_iff.mpr h),
    fun _ h => hc.2.2.2 _ (hq.2.2.2 _ h)⟩,hpq,ht,halt (by omega)⟩

-- Reverse the suffix after an edge whose two ends see the opposite
-- endpoints of a longest path. This would close all 2t+1 vertices.
theorem diracNoCross {t i : Nat} {Q : WalkList n} {x v a b : Fin n}
    (ht : 4 ≤ t) (hf : circBelow G S (2*t+1)) (hq : pathOn G S (x::Q))
    (hl : Q.length = 2*t) (hv : Q.getLast? = some v)
    (hi : Q[i]? = some a) (hj : Q[i+1]? = some b)
    (ha : adj G v a) (hb : adj G x b) : False := by
  obtain ⟨U,V,rfl,hu,hw⟩ := indexSplit hi hj
  change pathOn G S ((x::U) ++ V) at hq
  have hV : V ≠ [] := by intro h; simp [h] at hw
  have hlast : V.getLast? = some v := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hV] at hv
    rw [List.getLast?_eq_some_getLast hV]
    exact hv
  have hU : U ≠ [] := by intro h; simp [h] at hu
  have htail : (x::U).getLast? = some a := by
    cases U with
    | nil => contradiction
    | cons _ _ => exact hu
  have hd : apart (verts (x::U)) (verts V.reverse) :=
    fun i hi h => (List.nodup_append.mp hq.2.1).2.2 _ hi _ (List.mem_reverse.mp h) rfl
  have hrot := kpJoin (vinePrefix hq (by simp)) (vineReversePath (kpRight hq hV))
    htail (by rw [List.head?_reverse,hlast]) (adjSym ha) hd
  have he : ((x::U) ++ V.reverse).getLast? = some b := by
    rw [List.getLast?_append,List.getLast?_reverse,hw];rfl
  have hlen : ((x::U) ++ V.reverse).length = 2*t+1 := by
    simp only [List.length_append,List.length_cons,List.length_reverse] at hl ⊢
    omega
  have hh : ((x::U) ++ V.reverse).head? = some x := rfl
  have := hf _ (kpClose hrot hh he (adjSym hb) (by omega))
  omega

theorem diracRimNeighbors {t : Nat} {P C : WalkList n} {x v : Fin n}
    (ht : 4 ≤ t) (hf : circBelow G S (2*t+1)) (hp : longest G S P)
    (hl : P.length = 2*t+1) (hc : cycleOn G S C) (hlen : C.length = 2*t)
    (hs : S x) (hx : x ∉ C) (ha : t ≤ hits (neighbors G x) C)
    (hv : v ∈ C) (hne : ¬ adj G x v) :
    ∀ w, neighbors (induced G S) v w → w ∈ C ∧ adj G x w := by
  obtain ⟨_,Q,hq,hperm,htail,halt⟩ := diracRimRotate hf hc hlen hs hx ha hv hne
  have hlen' : Q.length = 2*t := hperm.length_eq.symm.trans hlen
  have hu := List.head?_eq_some_head hq.1
  have hxu := (halt 0 _ (by rw [← List.head?_eq_getElem?];exact hu)).mpr rfl
  have hlong := pathPrepend hq hu hxu hs (fun h => hx (hperm.mem_iff.mpr h))
  have hlast : (x::Q).getLast? = some v := by rw [List.getLast?_cons_of_ne_nil hq.1,htail]
  rintro w ⟨e,he,hg,h1,h2⟩
  have hvw : adj G v w := ⟨e,he,hg⟩
  have hw : S w := by have := pairVertices he; grind
  have hmem : w ∈ Q := by
    apply Classical.byContradiction
    intro hn
    have hne' : w ≠ x := by intro h; subst w; exact hne (adjSym hvw)
    have := hp.2 _ (pathSnoc hlong hlast hvw hw (by simp [hne',hn]))
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    omega
  refine ⟨hperm.mem_iff.mpr hmem,?_⟩
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hmem
  apply (halt i w hi).mpr
  apply Classical.byContradiction
  intro hodd
  have hnext : i+1 < Q.length := by
    have := (List.getElem?_eq_some_iff.mp hi).choose
    apply Classical.byContradiction
    intro hn
    have h : i = Q.length-1 := by omega
    rw [h,← List.getLast?_eq_getElem?,htail] at hi
    exact adjNe hvw (Option.some.inj hi)
  have hj := List.getElem?_eq_getElem hnext
  have hadj := (halt (i+1) _ hj).mpr (by omega)
  exact diracNoCross ht hf hlong hlen' htail hi hj hvw hadj

theorem diracOne {t : Nat} {P C : WalkList n} {x : Fin n}
    (ht : 4 ≤ t) (hd : ∀ v, S v → t ≤ degreeIn G S v)
    (hf : circBelow G S (2*t+1)) (hp : longest G S P) (hl : P.length = 2*t+1)
    (hc : cycleOn G S C) (hlen : C.length = 2*t) (hs : S x) (hx : x ∉ C)
    (ha : t ≤ hits (neighbors G x) C) : nearBipartite G S t (t+1) (t-3) := by
  have htight : hits (neighbors G x) C = t := by
    have hc' : cycleOn (cycleGraph C) (allV n) C :=
      ⟨hc.1,hc.2.1,fun _ _ => trivial,fun _ h => h⟩
    have hsp := diracRimSpace hf hc hlen hs hx (openCycle hc').1
    obtain ⟨v,hv,hne⟩ : ∃ v ∈ C, ¬ adj G x v := by
      apply Classical.byContradiction
      intro hn
      have hall (v : Fin n) (hv : v ∈ C) : adj G x v :=
        Classical.byContradiction fun h => hn ⟨v,hv,h⟩
      have h0 := List.getElem?_eq_getElem (l := C) (i := 0) (by omega)
      have h1 := List.getElem?_eq_getElem (l := C) (i := 1) (by omega)
      exact hsp 0 _ _ h0 h1 (hall _ (List.mem_of_getElem? h0)) (hall _ (List.mem_of_getElem? h1))
    exact (diracRimRotate hf hc hlen hs hx ha hv hne).1
  let A := C.filter fun w => decide (neighbors G x w)
  let B := C.filter fun w => decide (outside (neighbors G x) w)
  have hA (w : Fin n) : w ∈ A ↔ w ∈ C ∧ adj G x w := by
    unfold A
    rw [List.mem_filter,decide_eq_true_eq]
    rfl
  have hB (w : Fin n) : w ∈ B ↔ w ∈ C ∧ ¬ adj G x w := by
    unfold B
    rw [List.mem_filter,decide_eq_true_eq]
    rfl
  have hcard : card (verts A) = t := by
    rw [cardList (show A.Nodup from hc.2.1.sublist List.filter_sublist)]
    exact htight
  have hcard' : card (verts (x::B)) = t+1 := by
    have hnd : (x::B).Nodup := List.nodup_cons.mpr
      ⟨fun h => hx ((hB x).mp h).1,hc.2.1.sublist List.filter_sublist⟩
    rw [cardList hnd,List.length_cons]
    have := hitsSplit (neighbors G x) C
    change hits (neighbors G x) C + B.length = C.length at this
    omega
  have hdis : apart (verts A) (verts (x::B)) := by
    intro w hw hw'
    rcases List.mem_cons.mp hw' with rfl|h
    · exact hx ((hA _).mp hw).1
    exact ((hB _).mp h).2 ((hA _).mp hw).2
  have hfull : ∀ w v, verts A w → verts (x::B) v → adj G w v := by
    intro w v hw hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact adjSym ((hA _).mp hw).2
    obtain ⟨hv,hne⟩ := (hB v).mp h
    have hsub : inside (neighbors (induced G S) v) (verts A) :=
      fun i hi => (hA i).mpr (diracRimNeighbors ht hf hp hl hc hlen hs hx ha hv hne i hi)
    apply Classical.byContradiction
    intro hn
    have hlt : degreeIn G S v < card (verts A) :=
      cardStrict hsub hw (by rintro ⟨e,he,hg,_⟩; exact hn (adjSym ⟨e,he,hg⟩))
    have := hd v (hc.2.2.1 _ hv)
    omega
  refine ⟨verts A,verts (x::B),fun w hw => hc.2.2.1 _ ((hA w).mp hw).1,?_,
    hdis,hcard,hcard',?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact hs
    exact hc.2.2.1 _ ((hB _).mp h).1
  rw [fklvFull hdis hfull,hcard,hcard']
  omega

section DiracCross
variable {A B C P Q : WalkList n} {a b x y u v : Fin n}

/-- A clique of order t − 1 whose only external neighbors in S are the two prescribed vertices. -/
def dcFiber (G : Graph n) (S : VSet n) (t : Nat) (a b : Fin n) (D : VSet n) :=
  inside D S ∧ ¬D a ∧ ¬D b ∧ card D = t-1 ∧ clique G D ∧
  (∀ w, D w → ∀ z, S z → z ≠ w → (adj G w z ↔ D z ∨ z = a ∨ z = b))

theorem dcBoundary (hp : pathOn G S (A ++ B)) (ha : A.getLast? = some a)
    (hb : B.head? = some b) : adj G a b := by
  obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨V,rfl⟩ := List.head?_eq_some_iff.mp hb
  rw [List.append_assoc] at hp
  have h := kpRight (B := a::b::V) hp (by simp)
  exact indexAdj (i := 0) h.2.2.2 h.2.1 rfl rfl

theorem dcOpen (hp : cycleOn G S P) :
    pathOn G S P ∧ ∀ a b, P.head? = some a → P.getLast? = some b → adj G b a := by
  obtain ⟨h,h'⟩ := openCycle (G := G) (P := P) ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
  exact ⟨⟨h.1,h.2.1,hp.2.2.1,h.2.2.2⟩,h'⟩

theorem dcRotate (hp : cycleOn G S P) (ha : a ∈ P) :
    ∃ R, cycleOn G S (a::R) ∧ P.Perm (a::R) := by
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp ha
  by_cases h : U = []
  · subst U;exact ⟨_,hp,.refl _⟩
  have h1 := List.getLast?_eq_some_getLast h
  have h2 : (a::V).head? = some a := rfl
  have hg : cycleOn G (allV n) (U ++ a::V) := ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
  have he := dcBoundary (openCycle hg).1 h1 h2
  obtain ⟨hq,hh,hl⟩ := rotateCut hg h1 h2
  have hr : (U ++ a::V).Perm (a::V ++ U) := List.perm_append_comm
  have hq' : pathOn G S (a::V ++ U) :=
    ⟨hq.1,hq.2.1,fun _ hv => hp.2.2.1 _ (hr.mem_iff.mpr hv),hq.2.2.2⟩
  exact ⟨V ++ U,kpClose hq' hh hl he (Nat.le_trans hp.1 (Nat.le_of_eq hr.length_eq)),hr⟩

theorem dcSpaced (hn : circBelow G S (2*t+1)) (hc : cycleOn G S C)
    (hl : C.length = 2*t) (hx : S x) (ho : x ∉ C) :
    spaced (neighbors G x) C := by
  intro i a b ha hb hxa hxb
  obtain ⟨U,V,rfl,hu,hv⟩ := indexSplit ha hb
  have hp := (dcOpen hc).1
  have hU := vinePrefix hp (by intro h; simp [h] at hu)
  have hV := kpRight hp (by intro h; simp [h] at hv)
  have h' := pathPrepend hV hv hxb hx (fun h => ho (List.mem_append_right _ h))
  have hd : apart (verts U) (verts (x::V)) := by
    intro z hz hh
    rcases List.mem_cons.mp hh with he|h
    · exact ho (List.mem_append_left _ (he ▸ hz))
    exact (List.nodup_append.mp hp.2.1).2.2 _ hz _ h rfl
  have hq := kpJoin hU h' hu rfl (adjSym hxa) hd
  have h1 := List.head?_eq_some_head hU.1
  have h2 := List.getLast?_eq_some_getLast hV.1
  have h3 := (dcOpen hc).2 (U.head hU.1) (V.getLast hV.1) (by simp [List.head?_append,h1]) (by simp [List.getLast?_append,h2])
  have h4 := hc.1
  rw [List.length_append] at h4 hl
  have := hn _ (kpClose hq (by rw [List.head?_append,h1];rfl)
    (by rw [List.getLast?_append,List.getLast?_cons_of_ne_nil hV.1,h2];rfl)
    h3 (by simp only [List.length_append,List.length_cons];omega))
  simp only [List.length_append,List.length_cons] at this
  omega

theorem dcArc (hn : circBelow G S (2*t+1)) (hc : cycleOn G S (a::C))
    (hl : C.length+1 = 2*t) (hB : pathOn G S B)
    (hd : apart (verts B) (verts (a::C))) (hx : B.head? = some x) (hy : B.getLast? = some y)
    (hax : adj G x a) {i : Nat} (hi : C[i]? = some b) (hyb : adj G y b) :
    B.length ≤ i ∧ i+B.length < C.length := by
  have hlim := (List.getElem?_eq_some_iff.mp hi).choose
  have hpos := List.length_pos_iff.mpr hB.1
  obtain ⟨hpath,hedge⟩ := dcOpen hc
  have hC := kpRight (A := [a]) (B := C) hpath (by intro h;simp [h] at hi)
  have hd' : pathOn G S (C.drop i) :=
    kpRight (A := C.take i) (by rw [List.take_append_drop];exact hC)
      (by intro h;have := congrArg List.length h;simp at this;omega)
  have ht : pathOn G S (a::C.take (i+1)) :=
    vinePrefix (Q := C.drop (i+1)) (by rw [List.cons_append,List.take_append_drop];exact hpath) (by simp)
  have hdH : (C.drop i).head? = some b := by rw [List.head?_drop,hi]
  have htL : (a::C.take (i+1)).getLast? = some b := by
    rw [List.getLast?_cons_of_ne_nil (show C.take (i+1) ≠ [] by intro he; have := congrArg List.length he;simp only [List.length_take,List.length_nil] at this;omega),
      List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (by omega),Nat.add_sub_cancel,
      List.getElem?_take_of_lt (by omega),hi]
  have ha := hpath.2.2.1 _ (show a ∈ a::C by simp)
  have h1 := pathPrepend hB hx (adjSym hax) ha (fun h => hd _ h (by simp [verts]))
  have hj := kpJoin h1 hd' (by rw [List.getLast?_cons_of_ne_nil hB.1,hy]) hdH hyb
    (by
      intro z hz hz'
      have hm := (List.drop_sublist _ _).subset hz'
      rcases List.mem_cons.mp hz with rfl|h
      · exact (List.nodup_cons.mp hc.2.1).1 hm
      exact hd _ h (List.mem_cons_of_mem _ hm))
  have hk := kpJoin ht (pathReverse hB) htL (by rw [List.head?_reverse,hy]) (adjSym hyb)
    (by
      intro z hz hz'
      apply hd z (List.mem_reverse.mp hz')
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right List.mem_of_mem_take))
  have hdL := List.getLast?_eq_some_getLast hd'.1
  have hh := hedge a ((C.drop i).getLast hd'.1) rfl (by
    have he : a::C = (a::C.take i) ++ C.drop i := by simp
    conv => lhs;arg 1;rw [he]
    rw [List.getLast?_append,hdL];rfl)
  have hlen : (C.drop i).length = C.length - i := by simp
  have ha1 := hn _ (kpClose hj (u := a) rfl (by rw [List.getLast?_append,hdL];rfl)
    hh (by simp only [List.length_append,List.length_cons,hlen];omega))
  have ha2 := hn _ (kpClose hk (u := a) (v := x) rfl
    (by rw [List.getLast?_append,List.getLast?_reverse,hx];rfl)
    hax (by simp only [List.length_append,List.length_cons,List.length_reverse,List.length_take];omega))
  simp only [List.length_append,List.length_cons,List.length_take,List.length_reverse,hlen] at ha1 ha2
  omega

theorem dcPattern (hn : circBelow G S (2*t+1)) (hc : cycleOn G S (a::C))
    (hl : C.length+1 = 2*t) (hB : pathOn G S B)
    (hd : apart (verts B) (verts (a::C))) (hx : B.head? = some x) (hy : B.getLast? = some y)
    (hax : adj G x a) (hr : B.length < t) (hmin : t ≤ degreeIn G S y)
    (hmax : ∀ R, pathOn G S R → R.length ≤ 2*t+B.length) :
    adj G y a ∧ (∀ z ∈ B, z ≠ y → adj G y z) ∧
    (∀ z, S z → adj G y z → z ∈ B ∨ z = a ∨ z ∈ middleList C B.length) ∧
    (∀ i z, (middleList C B.length)[i]? = some z → (adj G y z ↔ i%2=0)) := by
  have hyB := List.mem_of_getLast? hy
  have hyS := hB.2.2.1 _ hyB
  have hq := kpJoin (pathReverse hB) (dcOpen hc).1
    (by rw [List.getLast?_reverse,hx]) rfl hax (fun _ h => hd _ (List.mem_reverse.mp h))
  have hcover (z : Fin n) (hz : S z) (h : adj G y z) :
      z ∈ B ∨ z = a ∨ z ∈ middleList C B.length := by
    have hm : z ∈ B.reverse ++ a::C := by
      apply Classical.byContradiction
      intro he
      have := hmax _ (pathPrepend hq (by rw [List.head?_append,List.head?_reverse,hy];rfl)
        (adjSym h) hz he)
      simp only [List.length_cons,List.length_append,List.length_reverse] at this
      omega
    simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hm
    rcases hm with h'|h'|h'
    · exact .inl h'
    · exact .inr (.inl h')
    obtain ⟨i,hi⟩ := List.getElem?_of_mem h'
    have ⟨h1,h2⟩ := dcArc hn hc hl hB hd hx hy hax hi h
    exact .inr (.inr (List.mem_iff_getElem?.mpr
      ⟨i-B.length,inMiddle.mpr ⟨by omega,by rw [Nat.add_sub_of_le h1,hi]⟩⟩))
  let M := middleList C B.length
  let W := a :: (B.erase y ++ M.filter (fun v => decide (neighbors G y v)))
  have hs := dcSpaced hn hc hl hyS (hd _ hyB)
  have hb := spacedSentinel (middleSpaced (r := B.length) (spacedTail hs))
    (x := y) (fun h => adjNe h rfl)
  have hM : M.length = C.length-2*B.length := by
    unfold M middleList
    rw [List.length_take,List.length_drop];omega
  have hw : W.length = B.length-1 + hits (neighbors G y) M + 1 := by
    simp only [W,List.length_cons,List.length_append,List.length_erase,hyB,↓reduceIte,hits]
  have hle : degreeIn G S y ≤ hits (neighbors G y) W := by
    apply lenSubset (distinctVertices (neighbors (induced G S) y))
    intro z hz
    obtain ⟨e,he,hg,ht⟩ := vertexMem.mp hz
    have hzS : S z := by
      rcases (pairEnds he).2.1 with rfl|rfl
      · exact ht.1
      exact ht.2
    have h : neighbors G y z := ⟨e,he,hg⟩
    refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
    rcases hcover z hzS h with h'|h'|h'
    · exact List.mem_cons_of_mem _ (List.mem_append_left _
        ((List.mem_erase_of_ne (adjNe h).symm).mpr h'))
    · exact List.mem_cons.mpr (.inl h')
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filter.mpr ⟨h',decide_eq_true h⟩))
  have hhi : hits (neighbors G y) W ≤ W.length := List.length_filter_le _ _
  have hpos := List.length_pos_iff.mpr hB.1
  change 2*hits (neighbors G y) M ≤ M.length + 1 ∧ _ at hb
  have hh : hits (neighbors G y) W = W.length := by omega
  have hall : ∀ z ∈ W, adj G y z := by
    intro z hz
    have h : W.filter (fun v => decide (neighbors G y v)) = W :=
      List.Sublist.eq_of_length List.filter_sublist hh
    have hz' := h.symm ▸ hz
    exact of_decide_eq_true (List.mem_filter.mp hz').2
  exact ⟨hall a (List.mem_cons_self),fun z hz he => hall z
    (List.mem_cons_of_mem _ (List.mem_append_left _ ((List.mem_erase_of_ne he).mpr hz))),
    hcover,hb.2 (by change 2*hits (neighbors G y) M = M.length+1;omega)⟩

theorem dcSpin (hp : cycleOn G S (A ++ a::B)) :
    cycleOn G S (a::(B ++ A)) := by
  by_cases h : A = []
  · subst A;simpa using hp
  have h1 := List.getLast?_eq_some_getLast h
  have h2 : (a::B).head? = some a := rfl
  have hg : cycleOn G (allV n) (A ++ a::B) := ⟨hp.1,hp.2.1,fun _ _ => trivial,hp.2.2.2⟩
  have he := dcBoundary (openCycle hg).1 h1 h2
  obtain ⟨hq,hh,hl⟩ := rotateCut hg h1 h2
  have hr : (A ++ a::B).Perm (a::B ++ A) := List.perm_append_comm
  have hq' : pathOn G S (a::B ++ A) :=
    ⟨hq.1,hq.2.1,fun _ hv => hp.2.2.1 _ (hr.mem_iff.mpr hv),hq.2.2.2⟩
  exact kpClose hq' hh hl he (Nat.le_trans hp.1 (Nat.le_of_eq hr.length_eq))

theorem dcLength (hn : circBelow G S (2*t+1)) (hc : cycleOn G S (a::C))
    (hl : C.length+1 = 2*t) (hB : pathOn G S B)
    (hd : apart (verts B) (verts (a::C))) (hx : B.head? = some x) (hy : B.getLast? = some y)
    (hax : adj G x a) (hr : B.length < t) (h1 : 2 ≤ B.length)
    (hmin : ∀ w, S w → t ≤ degreeIn G S w)
    (hmax : ∀ R, pathOn G S R → R.length ≤ 2*t+B.length) :
    B.length = t-1 := by
  apply Classical.byContradiction
  intro hlt
  obtain ⟨hya,_,_,hY⟩ := dcPattern hn hc hl hB hd hx hy hax hr
    (hmin y (hB.2.2.1 _ (List.mem_of_getLast? hy))) hmax
  have hX := (dcPattern hn hc hl (pathReverse hB)
    (fun _ h => hd _ (List.mem_reverse.mp h))
    (by rw [List.head?_reverse,hy]) (by rw [List.getLast?_reverse,hx])
    hya (by simpa) (hmin x (hB.2.2.1 _ (List.mem_of_head? hx))) (by simpa)).2.2.2
  rw [List.length_reverse] at hX
  have ha := List.getElem?_eq_getElem (l := C) (i := B.length) (by omega)
  have hb := List.getElem?_eq_getElem (l := C) (i := B.length+2) (by omega)
  generalize C[B.length] = i at ha
  generalize C[B.length+2] = j at hb
  have hi := (hX 0 i (inMiddle.mpr ⟨by omega,ha⟩)).mpr rfl
  have hj := (hY 2 j (inMiddle.mpr ⟨by omega,hb⟩)).mpr rfl
  obtain ⟨V,hV⟩ := List.head?_eq_some_iff.mp (show (C.drop B.length).head? = some i by
    rw [List.head?_drop,ha])
  let U := a::C.take B.length
  have he : a::C = U ++ i::V := by simp [U,← hV]
  have hj' : V[1]? = some j := by
    have hh : (C.drop B.length)[2]? = some j := by rw [List.getElem?_drop,hb]
    rw [hV] at hh
    exact hh
  have hj'' : (V ++ U)[1]? = some j := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj').choose,hj']
  have hh : (a::C).Perm (i::(V ++ U)) := by rw [he];exact List.perm_append_comm
  have hhl := hh.length_eq
  simp only [List.length_cons] at hhl
  rw [he] at hc
  have h := dcArc hn (dcSpin hc) (by omega) hB (fun _ h h' => hd _ h (hh.mem_iff.mpr h'))
    hx hy hi hj'' hj
  omega

theorem dcEndpoint (hB : pathOn G S B) (hx : B.head? = some x) (hy : B.getLast? = some y)
    (hy' : ∀ z ∈ B, z ≠ y → adj G y z)
    (hax : adj G x a) (hay : adj G y a) (hw : u ∈ B) :
    ∃ W z, pathOn G S W ∧ B.Perm W ∧ W.head? = some z ∧ W.getLast? = some u ∧ adj G z a := by
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hw
  by_cases hu : U = []
  · subst U
    exact ⟨_,y,pathReverse hB,(List.reverse_perm _).symm,by rw [List.head?_reverse,hy],
      by rw [List.getLast?_reverse];rfl,hay⟩
  have h := List.getLast?_eq_some_getLast hu
  have h' : (u::V).getLast? = some y := by rw [List.getLast?_append,List.getLast?_cons] at hy; rw [List.getLast?_cons]; exact hy
  have hh := List.mem_of_getLast? h
  have hsep := (List.nodup_append.mp hB.2.1).2.2
  have ha := hy' _ (List.mem_append_left _ hh)
    (hsep _ hh _ (List.mem_of_getLast? h'))
  have hj := kpJoin (vinePrefix hB hu) (pathReverse (kpRight hB (by simp))) h
    (by rw [List.head?_reverse,h']) (adjSym ha)
    (fun _ h h' => hsep _ h _ (List.mem_reverse.mp h') rfl)
  refine ⟨_,x,hj,List.Perm.append_left _ (List.reverse_perm _).symm,?_,?_,hax⟩
  · rw [List.head?_append,List.head?_eq_some_head hu] at hx ⊢
    exact hx
  rw [List.getLast?_append,List.getLast?_reverse];rfl

theorem dcFullFiber (ht : 4 ≤ t) (hn : circBelow G S (2*t+1))
    (hc : cycleOn G S (a::(A ++ b::C))) (hA : A.length = t-1) (hC : C.length = t-1)
    (hB : pathOn G S B) (hl : B.length = t-1)
    (hd : apart (verts B) (verts (a::(A ++ b::C))))
    (hx : B.head? = some x) (hy : B.getLast? = some y) (hax : adj G x a)
    (hmin : ∀ w, S w → t ≤ degreeIn G S w)
    (hmax : ∀ R, pathOn G S R → R.length ≤ 3*t-1) :
    dcFiber G S t a b (verts B) := by
  have hlen : (A ++ b::C).length + 1 = 2*t := by simp only [List.length_append,List.length_cons];omega
  obtain ⟨hay,hy',_,_⟩ := dcPattern hn hc hlen hB hd hx hy hax (by omega)
    (hmin y (hB.2.2.1 _ (List.mem_of_getLast? hy))) (fun _ h => by have := hmax _ h;omega)
  have hall : ∀ w, verts B w → ∀ z, S z → z ≠ w →
      (adj G w z ↔ verts B z ∨ z = a ∨ z = b) := by
    intro w hw z hz hne
    obtain ⟨W,v,hW,he,h1,h2,h3⟩ := dcEndpoint hB hx hy hy' hax hay hw
    have hwl := he.length_eq
    obtain ⟨hwa,hw',hsub,hpat⟩ := dcPattern hn hc hlen hW
      (fun _ h => hd _ (he.mem_iff.mpr h)) h1 h2 h3 (by omega)
      (hmin w (hB.2.2.1 _ hw)) (fun _ h => by have := hmax _ h;omega)
    have hmid : middleList (A ++ b::C) W.length = [b] := by
      unfold middleList
      rw [show (A ++ b::C).length - 2*W.length = 1 by omega,
        show W.length = A.length by omega,List.drop_left]
      rfl
    rw [hmid] at hsub hpat
    constructor
    · intro h
      exact (hsub _ hz h).imp (fun h => he.mem_iff.mpr h) (fun h => h.imp_right List.mem_singleton.mp)
    rintro (h|rfl|rfl)
    · exact hw' _ (he.mem_iff.mp h) hne
    · exact hwa
    exact (hpat 0 _ rfl).mpr rfl
  refine ⟨hB.2.2.1,fun h => hd _ h (by simp [verts]),fun h => hd _ h (by simp [verts]),
    (cardList hB.2.1).trans hl,?_,hall⟩
  intro e he
  have hne : e.val.2 ≠ e.val.1 := by have := e.property;omega
  have hadj := (hall _ he.1 _ (hB.2.2.1 _ he.2) hne).mpr (.inl he.2)
  exact edgeOfAdj hadj _ (by simp [onEdges,edgeBetween,e.property])

theorem dcTwoFibers (ht : 4 ≤ t) (hn : circBelow G S (2*t+1))
    (hc : cycleOn G S (a::(A ++ b::C))) (hA : A.length = t-1) (hC : C.length = t-1)
    (hB : pathOn G S B) (hl : B.length = t-1)
    (hd : apart (verts B) (verts (a::(A ++ b::C))))
    (hx : B.head? = some x) (hy : B.getLast? = some y) (hax : adj G x a) (hby : adj G y b)
    (hmin : ∀ w, S w → t ≤ degreeIn G S w)
    (hmax : ∀ R, pathOn G S R → R.length ≤ 3*t-1) :
    dcFiber G S t a b (verts B) ∧ dcFiber G S t a b (verts A) := by
  refine ⟨dcFullFiber ht hn hc hA hC hB hl hd hx hy hax hmin hmax,?_⟩
  obtain ⟨hp,he⟩ := dcOpen hc
  have ha := hp.2.2.1 _ (show a ∈ a::(A ++ b::C) by simp)
  have hQ := kpRight (A := a::A) (B := b::C) hp (by simp)
  have hU := pathPrepend hB hx (adjSym hax) ha (fun h => hd _ h (by simp [verts]))
  have hsep : apart (verts (a::B)) (verts (b::C)) := by
    intro z hz h
    rcases List.mem_cons.mp hz with rfl|h'
    · exact (List.nodup_cons.mp hp.2.1).1 (List.mem_append_right _ h)
    exact hd _ h' (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hT := kpJoin hU hQ (by rw [List.getLast?_cons_of_ne_nil hB.1,hy]) rfl hby hsep
  have hlast := List.getLast?_eq_some_getLast hQ.1
  have hclose := he a ((b::C).getLast hQ.1) rfl (by
    change (a::A ++ b::C).getLast? = _
    rw [List.getLast?_append,hlast];rfl)
  have hcy : cycleOn G S (a::(B ++ b::C)) := kpClose hT rfl
    (by change (a::B ++ b::C).getLast? = _;rw [List.getLast?_append,hlast];rfl)
    hclose (by simp only [List.length_cons,List.length_append];omega)
  have hnA : A ≠ [] := by intro h;rw [h,List.length_nil] at hA;omega
  have hpA := vinePrefix (kpRight (A := [a]) (B := A ++ b::C) hp (by simp)) hnA
  have hh := List.head?_eq_some_head hnA
  have hstart := dcBoundary (A := [a]) (B := A) (vinePrefix (Q := b::C) hp (by simp))
    rfl hh
  apply dcFullFiber ht hn hcy hl hC hpA hA _ hh (List.getLast?_eq_some_getLast hnA)
    (adjSym hstart) hmin hmax
  intro z hz h
  rcases List.mem_cons.mp h with h|h
  · subst z
    exact (List.nodup_cons.mp hp.2.1).1 (List.mem_append_left _ hz)
  rcases List.mem_append.mp h with h|h
  · exact hd _ h (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
  exact (List.nodup_append.mp (List.nodup_cons.mp hp.2.1).2).2.2 _ hz _ h rfl
end DiracCross

section DiracFibers
variable {a b : Fin n} {D E : VSet n} {P Q : WalkList n}

theorem dcSwapFiber (hd : dcFiber G S t a b D) : dcFiber G S t b a D := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  exact ⟨h1,h3,h2,h4,h5,fun w hw z hz hn => by rw [h6 w hw z hz hn];grind⟩

theorem dcFiberTail (hd : dcFiber G S t a b D) (ht : 4 ≤ t) (ha : S a) :
    pathOn G S (a::vertices D) := by
  obtain ⟨hi,h1,_,hs,hcl,h⟩ := hd
  have hl : 0 < (vertices D).length := by change 0 < card D;omega
  have hn := List.ne_nil_of_length_pos hl
  have hp : pathOn G S (vertices D) := by
    refine ⟨hn,distinctVertices _,fun _ h => hi _ (vertexMem.mp h),?_⟩
    intro e he
    exact hcl e ⟨vertexMem.mp (pathEnds he _ (.inl rfl)),vertexMem.mp (pathEnds he _ (.inr rfl))⟩
  have hh := List.head?_eq_some_head hn
  have hx := vertexMem.mp (List.mem_of_head? hh)
  exact pathPrepend hp hh (adjSym ((h _ hx _ ha (fun h' => h1 (h'.symm ▸ hx))).mpr
    (.inr (.inl rfl)))) ha (fun h => h1 (vertexMem.mp h))

theorem dcFiberClosed (hd : dcFiber G S t a b D)
    (hq : pathOn G (without (without S a) b) Q) (hz : ∃ z ∈ Q, D z) :
    Q.length ≤ t-1 := by
  obtain ⟨z,hz,hh⟩ := hz
  have hi : inside (verts Q) D := by
    apply propagate (pathVertexConnected (pathWiden hq (T := allV n) (fun _ _ => trivial))) hz hh
    intro i j hi _ hj he
    obtain ⟨⟨hs,h1⟩,h2⟩ := hq.2.2.1 _ hj
    exact ((hd.2.2.2.2.2 _ hi _ hs (adjNe he).symm).mp he).resolve_right
      (fun h => h.elim h1 h2)
  have h := cardMono hi
  rw [cardList hq.2.1,hd.2.2.2.1] at h
  exact h

theorem dcExtendRoot (hd : dcFiber G S t a b D) (he : dcFiber G S t a b E)
    (ha : S a) (hb : S b) (hab : a ≠ b) (hde : apart D E) (ht : 4 ≤ t)
    (hp : longest G S P) (hl : P.length = 3*t-1)
    (hq : pathOn G (without (without S a) b) Q) {x : Fin n}
    (hx : Q.head? = some x) (hax : adj G a x) : Q.length ≤ t-1 := by
  by_cases h : ∃ z ∈ Q, D z
  · exact dcFiberClosed hd hq h
  by_cases h' : ∃ z ∈ Q, E z
  · exact dcFiberClosed he hq h'
  have hD := dcFiberTail (dcSwapFiber hd) ht hb
  have hn := List.ne_nil_of_length_pos
    (by change 0 < card E;have := he.2.2.2.1;omega : 0 < (vertices E).length)
  have hv := List.getLast?_eq_some_getLast hn
  have hy := vertexMem.mp (List.mem_of_getLast? hv)
  have hs : pathOn G S (a::vertices E ++ b::vertices D) := by
    have hw := dcFiberTail he ht ha
    apply kpJoin hw hD (by rw [List.getLast?_cons_of_ne_nil hn,hv]) rfl
      ((he.2.2.2.2.2 _ hy _ hb (fun h => he.2.2.1 (h.symm ▸ hy))).mpr (.inr (.inr rfl)))
    intro z hz hz'
    simp [verts] at hz hz'
    have := hd.2.1
    have := he.2.2.1
    unfold apart at hde
    grind
  have hf := kpJoin (pathWiden (vineReversePath hq) (T := S) (fun _ h => h.1.1))
    hs (by rw [List.getLast?_reverse,hx]) rfl (adjSym hax) (by
      intro z hz hz'
      have hz := List.mem_reverse.mp hz
      have hzS := hq.2.2.1 _ hz
      simp [verts] at hz'
      unfold without at hzS
      grind)
  have hs := hp.2 _ hf
  simp only [List.length_append,List.length_cons,List.length_reverse] at hs
  have h1 : (vertices D).length = t-1 := hd.2.2.2.1
  have h2 : (vertices E).length = t-1 := he.2.2.2.1
  omega

-- In the graph remaining after removal of a and b, consider a longest
-- path with a prescribed first vertex adjacent to either of them.
theorem dcRootComponent {U T : VSet n}
    (hU : U = without (without S a) b) (ht : 4 ≤ t)
    (hd : ∀ z, S z → t ≤ degreeIn G S z) (hc : component G U T)
    (hle : ∀ R, pathOn G U R → ∀ z, R.head? = some z →
      (adj G a z ∨ adj G b z) → R.length ≤ t-1)
    {x : Fin n} (hx : T x) (hax : adj G a x ∨ adj G b x) : card T ≤ t-1 := by
  let F := fun i => ∃ R, pathOn G T R ∧ R.head? = some x ∧ R.length = i
  obtain ⟨_,⟨R,hr,hx',rfl⟩,hmax⟩ := attain F n
    ⟨1,[x],pathSingleton _ hx,rfl,rfl⟩ (by
      rintro _ ⟨R,hr,_,rfl⟩
      rw [← cardList hr.2.1];exact cardLe _)
  have hlen := hle R (pathWiden hr hc.1) x hx' hax
  have hy := List.getLast?_eq_some_getLast hr.1
  generalize R.getLast hr.1 = y at hy
  have hy' := hr.2.2.1 _ (List.mem_of_getLast? hy)
  have hys := hc.1 _ hy'
  rw [hU] at hys
  have hdeg := hd y hys.1.1
  let W := neighbors (induced G S) y
  have hW : t ≤ card W := hdeg
  have hs (z : Fin n) (hz : W z) : adj G y z ∧ z ∈ a::b::R := by
    obtain ⟨e,he,hg,h1,h2⟩ := hz
    have ha : adj G y z := ⟨e,he,hg⟩
    refine ⟨ha,?_⟩
    simp only [List.mem_cons]
    by_cases h : z = a
    · exact .inl h
    by_cases h' : z = b
    · exact .inr (.inl h')
    right;right
    have hz : S z := by rcases (pairEnds he).2.1 with rfl|rfl <;> assumption
    have huz : U z := by rw [hU];exact ⟨⟨hz,h⟩,h'⟩
    apply Classical.byContradiction
    intro hno
    have hh := pathSnoc hr hy ha (hc.2.2 _ _ hy' huz ha) hno
    have := hmax _ ⟨_,hh,by simp [List.head?_append,hx'],rfl⟩
    simp at this;omega
  have hNo : ¬W y := fun h => adjNe h rfl
  have hn : (y::vertices W).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hNo (vertexMem.mp h),distinctVertices W⟩
  have hi (z) (hz : z ∈ y::vertices W) : z ∈ a::b::R := by
    rcases List.mem_cons.mp hz with rfl|hz
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getLast? hy))
    exact (hs z (vertexMem.mp hz)).2
  have hfull : R.length = t-1 := by
    have hh : card W+1 ≤ R.length+2 := lenSubset hn hi
    omega
  have hall (z) (hz : z ∈ a::b::R) (hne : z ≠ y) : adj G y z := by
    apply Classical.byContradiction
    intro h
    have hnodup : (z::y::vertices W).Nodup := List.nodup_cons.mpr ⟨by
      intro h'
      rcases List.mem_cons.mp h' with he|he
      · exact hne he
      exact h (hs z (vertexMem.mp he)).1,hn⟩
    have hh : card W + 1 + 1 ≤ R.length+2 := lenSubset hnodup (r := a::b::R) (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hz
      exact hi w hw)
    omega
  have hhit : card W ≤ hits (neighbors G y) R.reverse + 2 := by
    apply lenSubset (distinctVertices W) (r := a::b::R.reverse.filter
      (fun z => decide (neighbors G y z)))
    intro z hz
    obtain ⟨he,hm⟩ := hs z (vertexMem.mp hz)
    simp only [List.mem_cons,List.mem_filter,List.mem_reverse] at hm ⊢
    exact hm.imp_right (fun h => h.imp_right (fun h => ⟨h,decide_eq_true he⟩))
  have hxy : x ≠ y := by
    intro he
    subst y
    rw [List.head?_eq_getElem?] at hx'
    rw [List.getLast?_eq_getElem?] at hy
    have := indexUnique hr.2.1 hx' hy
    omega
  have he := hall x (by simp [List.mem_of_head? hx']) hxy
  have hreach (z : Fin n) (hz : z ∈ R) : ∃ Q w, pathOn G (verts R) Q ∧
      Q.head? = some w ∧ Q.getLast? = some z ∧ (adj G a w ∨ adj G b w) ∧ t-1 ≤ Q.length := by
    have hp : pathOn G (verts R) R := ⟨hr.1,hr.2.1,fun _ h => h,hr.2.2.2⟩
    by_cases h : z = x
    · subst z
      exact ⟨_,y,vineReversePath hp,by rw [List.head?_reverse,hy],
        by rw [List.getLast?_reverse,hx'],.inl (adjSym (hall a (by simp) hys.1.2.symm)),
        by rw [List.length_reverse,hfull];omega⟩
    obtain ⟨Q,hq,h1,h2,hl⟩ := kpFan (vineReversePath hp)
      (by rw [List.head?_reverse,hy]) (by rw [List.getLast?_reverse,hx']) he
      (List.mem_reverse.mpr hz) h
    exact ⟨_,x,pathWiden (vineReversePath hq) (fun _ h => List.mem_reverse.mp h),
      by rw [List.head?_reverse,h2],by rw [List.getLast?_reverse,h1],hax,
      by rw [List.length_reverse];omega⟩
  have hv : inside T (verts R) := by
    apply propagate hc.2.1 hx (List.mem_of_head? hx')
    intro z w hz _ hw he
    apply Classical.byContradiction
    intro h
    obtain ⟨Q,i,hq,h1,h2,h3,hl⟩ := hreach z hz
    have hw' : inside (verts R) U := fun _ hz => hc.1 _ (hr.2.2.1 _ hz)
    have hh := pathSnoc (pathWiden hq hw') h2 he (hc.1 _ hw)
      (fun h' => h (hq.2.2.1 _ h'))
    have := hle _ hh _ (by simp [List.head?_append,h1]) h3
    simp at this
    omega
  have := cardMono hv
  rw [cardList hr.2.1] at this
  omega

theorem dcFiberArith {N x y : Nat} (ht : 4 ≤ t) (hn : 2*t+1 ≤ N)
    (hx : 2*x+(N-2) ≤ (t-1)*(N-2)) (hy : y ≤ x+(N-1)+(N-2)) :
    y ≤ h N (2*t+1) (t-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold h
  rw [show 4+s-1 = 3+s by omega, show 2*(4+s)+1+r-2=7+2*s+r by omega] at hx
  rw [show 4+s-1 = 3+s by omega, show 2*(4+s)+1-(3+s)=6+s by omega,
    show 2*(4+s)+1+r+(3+s)-(2*(4+s)+1) = r+(3+s) by omega]
  have h1 := twiceChoose (6+s)
  have h2 := Nat.zero_le (s*r)
  have h3 := Nat.zero_le (s*s)
  grind

theorem dcSmallDegree {U : VSet n} {z : Fin n} (hz : U z) :
    degreeIn G U z < card U := by
  refine cardStrict (S := neighbors (induced G U) z) ?_ hz (fun h => adjNe h rfl)
  rintro i ⟨e,he,_,h1,h2⟩
  rcases (pairEnds he).2.1 with rfl|rfl <;> assumption

theorem dcFiberBound (hc : twoConnected G S) (ht : 4 ≤ t) (hn : 2*t+1 ≤ card S)
    (hd : ∀ z, S z → t ≤ degreeIn G S z) (hp : longest G S P)
    (ha : S a) (hb : S b) (hab : a ≠ b) (hD : dcFiber G S t a b D)
    (hE : dcFiber G S t a b E) (hde : apart D E) (hl : P.length = 3*t-1) :
    countIn G S ≤ h (card S) (2*t+1) (t-1) := by
  let U := without (without S a) b
  have hle (R : WalkList n) (hr : pathOn G U R) (x) (hx : R.head? = some x)
      (ha' : adj G a x ∨ adj G b x) : R.length ≤ t-1 := by
    rcases ha' with h|h
    · exact dcExtendRoot hD hE ha hb hab hde ht hp hl hr hx h
    have hr' := pathWiden hr (T := without (without S b) a)
      (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    exact dcExtendRoot (dcSwapFiber hD) (dcSwapFiber hE) hb ha hab.symm hde ht hp hl hr' hx h
  have hs (R : WalkList n) (hr : pathOn G U R) : R.length ≤ t-1 := by
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil R hr.1
    obtain ⟨T,hT,hz'⟩ := componentAt G (hr.2.2.1 _ hz)
    have hi : inside (verts R) T :=
      propagate (pathVertexConnected (pathWiden hr (T := allV n) (fun _ _ => trivial))) hz hz'
        (fun i j hi _ hj => hT.2.2 _ _ hi (hr.2.2.1 _ hj))
    have hroot : ∃ x, T x ∧ (adj G a x ∨ adj G b x) := by
      apply Classical.byContradiction
      intro h
      have hall : inside S T := by
        apply propagate hc.2.1 (hT.1 _ hz').1.1 hz'
        intro i j hi _ hj he
        have hu : U j := by
          refine ⟨⟨hj,?_⟩,?_⟩
          · intro heq
            exact h ⟨i,hi,.inl (heq ▸ adjSym he)⟩
          intro heq
          exact h ⟨i,hi,.inr (heq ▸ adjSym he)⟩
        exact hT.2.2 _ _ hi hu he
      exact (hT.1 _ (hall _ ha)).1.2 rfl
    obtain ⟨x,hx,he⟩ := hroot
    rw [← cardList hr.2.1]
    exact Nat.le_trans (cardMono hi) (dcRootComponent rfl ht hd hT hle hx he)
  have hu := egPathBound hs
  have h1 := egVertexDelete G S a
  have h2 := egVertexDelete G (without S a) b
  have hb' : without S a b := ⟨hb,hab.symm⟩
  have h3 := dcSmallDegree (G := G) ha
  have h4 := dcSmallDegree (G := G) hb'
  have h5 := removeOneCard ha
  have h6 := removeOneCard hb'
  have h7 : card U = card S-2 := by unfold U;omega
  rw [h7] at hu
  apply dcFiberArith ht hn hu
  unfold U
  omega

end DiracFibers

theorem stableLong (ht : 4 ≤ t) (hc : twoConnected G S) (hn : 2*t+1 ≤ card S)
    (hd : ∀ v, S v → t ≤ degreeIn G S v)
    {P : WalkList n} (hp : longest G S P) : 2*t < P.length := by
  let u := P.head hp.1.1
  let v := P.getLast hp.1.1
  have hu : P.head? = some u := List.head?_eq_some_head hp.1.1
  have hv : P.getLast? = some v := List.getLast?_eq_some_getLast hp.1.1
  have hend (z : Fin n) (hz : P.head? = some z ∨ P.getLast? = some z) :
      t ≤ degreeIn G (verts P) z := by
    have hmem : z ∈ P := hz.elim List.mem_of_head? List.mem_of_getLast?
    apply Nat.le_trans (hd _ (hp.1.2.2.1 _ hmem))
    apply cardMono
    rintro w ⟨e,h1,h2,h3⟩
    have had : adj G z w := ⟨e,h1,h2⟩
    have hw : S w := by rcases (pairEnds h1).2.1 with rfl|rfl <;> first | exact h3.1 | exact h3.2
    have hw' : w ∈ P := by
      apply Classical.byContradiction
      intro h
      rcases hz with h'|h'
      · have := hp.2 _ (pathPrepend hp.1 h' (adjSym had) hw h)
        simp at this
        omega
      have := hp.2 _ (pathSnoc hp.1 h' had hw h)
      simp at this
      omega
    exact ⟨e,h1,h2,by have := pairVertices h1; unfold endsIn verts; grind⟩
  have h1 := hend _ (Or.inl hu)
  have h2 := hend _ (Or.inr hv)
  have hl := Nat.le_trans h1 (kpDegree _ _ _)
  have h4 : t ≤ P.length := Nat.le_trans hl (List.length_filter_le _ _)
  have hne : u ≠ v := by
    intro h
    rw [List.head?_eq_getElem?,h] at hu
    rw [List.getLast?_eq_getElem?] at hv
    have := indexUnique hp.1.2.1 hu hv
    omega
  obtain ⟨Q,hq,h3⟩ := kopylovPathCycle hc hp.1 hu hv hne
  by_cases h : 2*t < P.length
  · exact h
  have hm : P.length ≤ Q.length := by omega
  have hopen := openCycle (G := G) (P := Q) ⟨hq.1,hq.2.1,fun _ _ => trivial,hq.2.2.2⟩
  have hq' : longest G S Q :=
    ⟨⟨hopen.1.1,hq.2.1,hq.2.2.1,hopen.1.2.2.2⟩,fun _ h => Nat.le_trans (hp.2 _ h) hm⟩
  have hqh := List.head?_eq_some_head hq'.1.1
  have hql := List.getLast?_eq_some_getLast hq'.1.1
  have := longestSpans hc.2.1 hq' hqh hql (hopen.2 _ _ hqh hql)
  have := hp.2 _ hq'.1
  omega

section DiracFinish
variable {A B C P Q : WalkList n} {a b x y u v : Fin n}

theorem dcHits (hp : longest G S P) (hu : P.head? = some u)
    (hd : ∀ z, S z → t ≤ degreeIn G S z) :
    t ≤ hits (neighbors G u) P := by
  apply Nat.le_trans (hd _ (hp.1.2.2.1 _ (List.mem_of_head? hu)))
  apply lenSubset (distinctVertices (neighbors (induced G S) u))
  intro v hv
  obtain ⟨e,he,hg,ht⟩ := vertexMem.mp hv
  have hs : S v := by
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact ht.1
    exact ht.2
  have h : neighbors G u v := ⟨e,he,hg⟩
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
  apply Classical.byContradiction
  intro hn
  have := hp.2 _ (pathPrepend hp.1 hu (adjSym h) hs hn)
  simp at this
  omega

-- Retain the omitted interval in the shortest-crossing argument.
theorem dcGap (ht : 4 ≤ t) (hf : circBelow G S (2*t+1))
    (hd : ∀ z, S z → t ≤ degreeIn G S z)
    (hp' : longest G S P) (hl : 2*t < P.length) (hu : P.head? = some u) (hv : P.getLast? = some v)
    (hex : ∃ k, kpCross G P u v k) :
    ∃ Q B a b x y, cycleOn G S Q ∧ Q.length = 2*t ∧ pathOn G S B ∧
      apart (verts B) (verts Q) ∧ P.length = 2*t+B.length ∧
      a ∈ Q ∧ b ∈ Q ∧ a ≠ b ∧ B.head? = some x ∧ B.getLast? = some y ∧
      adj G x a ∧ adj G y b := by
  have hp := hp'.1
  have hna : ¬ adj G u v := by
    intro h
    have := hf _ (kpClose hp hu hv (adjSym h) (by omega))
    omega
  have hlu := dcHits hp' hu hd
  have hprev : longest G S P.reverse := ⟨pathReverse hp,by rw [List.length_reverse]; exact hp'.2⟩
  have hlv := dcHits hprev (u := v) (by rw [List.head?_reverse,hv]) hd
  simp only [hits,List.filter_reverse,List.length_reverse] at hlv
  change t ≤ hits (neighbors G v) P at hlv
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

  have hcycle := kpClose hQ (by simp [List.head?_append,hu'])
    (by simp [List.getLast?_append,List.getLast?_reverse,h2]) (adjSym huj) hlen
  have hlt := hf _ hcycle
  rw [List.length_append,List.length_reverse] at hlt
  simp only [List.length_append] at hl
  have hb : B ≠ [] := by intro he;rw [he,List.length_nil] at hl;omega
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

  simp only [hitsAppend] at hlu hlv
  have hAB := vinePrefix (Q := C) hp (by simp [ha])
  have hBC : pathOn G S (B ++ C) := by
    rw [List.append_assoc] at hp
    exact kpRight hp (by simp [hc])
  have hB := kpRight hAB hb
  have hx := List.head?_eq_some_head hb
  have hy := List.getLast?_eq_some_getLast hb
  have hi := List.mem_of_getLast? h1
  have hj := List.mem_of_head? h2
  have hs := (List.nodup_append.mp hAB.2.1).2.2
  refine ⟨_,B,i,j,_,_,hcycle,by rw [List.length_append,List.length_reverse];omega,hB,?_,
    by simp only [List.length_append];omega,List.mem_append_left _ hi,
    List.mem_append_right _ (List.mem_reverse.mpr hj),?_,hx,hy,adjSym (dcBoundary hAB h1 hx),
    dcBoundary hBC hy h2⟩
  · intro w hw h
    rcases List.mem_append.mp h with hh|hh
    · exact hs _ hh _ hw rfl
    exact (List.nodup_append.mp hBC.2.1).2.2 _ hw _ (List.mem_reverse.mp hh) rfl
  exact (List.nodup_append.mp hp.2.1).2.2 _ (List.mem_append_left _ hi) _ hj

theorem dcOneGap (hd : ∀ z, S z → t ≤ degreeIn G S z) (hp : longest G S P)
    (hl : P.length = 2*t+1) (hc : cycleOn G S C) (hC : C.length = 2*t)
    (hx : S x) (ho : x ∉ C) (ha : C.head? = some a) (hax : adj G x a) :
    t ≤ hits (neighbors G x) C := by
  have hq : longest G S (x::C) := by
    refine ⟨pathPrepend (dcOpen hc).1 ha hax hx ho,?_⟩
    intro R hR
    have := hp.2 R hR
    rw [List.length_cons]
    omega
  have h := dcHits hq (u := x) rfl hd
  have hh : ¬neighbors G x x := fun h => adjNe h rfl
  simpa [hits,hh] using h

theorem diracCrossingCases (ht : 4 ≤ t)
    (hd : ∀ z, S z → t ≤ degreeIn G S z) (hf : circBelow G S (2*t+1))
    (hp : longest G S P) (hl : 2*t < P.length) (hu : P.head? = some u) (hv : P.getLast? = some v)
    (hex : ∃ k, kpCross G P u v k) :
    (∃ C x, cycleOn G S C ∧ C.length = 2*t ∧ S x ∧ x ∉ C ∧
      t ≤ hits (neighbors G x) C ∧ P.length = 2*t+1) ∨
    (∃ D E a b, S a ∧ S b ∧ a ≠ b ∧ dcFiber G S t a b D ∧ dcFiber G S t a b E ∧
      apart D E ∧ P.length = 3*t-1) := by
  obtain ⟨Q,B,a,b,x,y,hQ,hql,hB,hsep,hsum,ha,hb,hab,hx,hy,hax,hby⟩ :=
    dcGap ht hf hd hp hl hu hv hex
  obtain ⟨C,hC,he⟩ := dcRotate hQ ha
  have hcl : C.length + 1 = 2*t := he.length_eq.symm.trans hql
  have hdis : apart (verts B) (verts (a::C)) := fun w h h' => hsep w h (he.mem_iff.mpr h')
  have hxB := List.mem_of_head? hx
  have hxs := hB.2.2.1 _ hxB
  have hno := hdis _ hxB
  by_cases h : B.length = 1
  · exact Or.inl ⟨a::C,x,hC,hcl,hxs,hno,dcOneGap hd hp (by omega) hC hcl hxs hno rfl hax,by omega⟩
  right
  have hbC : b ∈ C := (List.mem_cons.mp (he.mem_iff.mp hb)).resolve_left hab.symm
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hbC
  have h1 := dcArc hf hC hcl hB hdis hx hy hax hi hby
  have hmax : ∀ R, pathOn G S R → R.length ≤ 2*t+B.length := by rw [←hsum];exact hp.2
  have hr := dcLength hf hC hcl hB hdis hx hy hax (by omega) (by omega) hd hmax
  have hdrop : (C.drop i).head? = some b := by rw [List.head?_drop,hi]
  obtain ⟨R,hR⟩ := List.head?_eq_some_iff.mp hdrop
  have hrl := congrArg List.length hR
  rw [List.length_drop,List.length_cons] at hrl
  let A := C.take i
  have hA : A.length = t-1 := by unfold A;rw [List.length_take];omega
  have hsplit : C = A ++ b::R := by simp [A,← hR]
  rw [hsplit] at hC hdis
  obtain ⟨hD,hE⟩ := dcTwoFibers ht hf hC hA (by omega) hB hr hdis hx hy hax hby hd
    (fun _ h => by have := hp.2 _ h;omega)
  exact ⟨_,_,a,b,hQ.2.2.1 _ ha,hQ.2.2.1 _ hb,hab,hD,hE,
    fun _ h h' => hdis _ h (List.mem_cons_of_mem _ (List.mem_append_left _ h')),by omega⟩

theorem diracDense (hc : twoConnected G S) (ht : 4 ≤ t) (hn : 2*t+1 ≤ card S)
    (hd : ∀ z, S z → t ≤ degreeIn G S z) (hf : circBelow G S (2*t+1))
    (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    nearBipartite G S t (t+1) (t-3) := by
  obtain ⟨z,hz⟩ := cardPos (S := S) (by omega)
  obtain ⟨P,hp⟩ := getLongest G hz
  have hl := stableLong ht hc hn hd hp
  have hu := List.head?_eq_some_head hp.1.1
  have hv := List.getLast?_eq_some_getLast hp.1.1
  have hex := diracCross hc ht hf hd hp hu hv
  rcases diracCrossingCases ht hd hf hp hl hu hv hex with
    ⟨C,x,hC,hcl,hxs,hno,hits',hl'⟩|⟨D,E,a,b,ha,hb,hab,hD,hE,hsep,hl'⟩
  · exact diracOne ht hd hf hp hl' hC hcl hxs hno hits'
  exact False.elim (Nat.not_lt_of_le (dcFiberBound hc ht hn hd hp ha hb hab hD hE hsep hl') he)
end DiracFinish

end
end Papers.arxiv_2612_35802
