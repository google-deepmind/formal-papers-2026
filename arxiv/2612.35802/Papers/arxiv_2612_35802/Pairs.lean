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

public import Papers.arxiv_2612_35802.Cycles

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- Theorem 3.1. Assemble the critical cases before induction. -/
variable {a b : Nat} {c : Coloring n}

theorem fiveBase (hc : critical c a b 5) : HasRainbowCopy c (pair a b) := by
  have ⟨ha,hb,hs,_⟩ := hc
  by_cases h : ∃ v, 29 ≤ UsesColors c - lose c v
  · rcases fiveDeletion hc h with h'|h'
    · exact False.elim (oddObstruction hc rfl h')
    have : a = 2 := by omega
    have : b = 3 := by omega
    subst a b
    exact h'
  have hl : ∀ v, UsesColors c - lose c v ≤ 28 := fun v => by
    have hu : ¬ 29 ≤ UsesColors c - lose c v := fun hv => h ⟨v,hv⟩
    omega
  exact splitLongPath ha (by omega) hs (by rw [hc.2.2.2.2.1];decide) (fiveMin hc hl)

theorem sixBase (hc : critical c a b 6) : HasRainbowCopy c (pair a b) := by
  have ha := hc.1
  have hb := hc.2.1
  have hs := hc.2.2.1
  rcases sixComponent hc with h|⟨G,P,B,hr,hp,hc',hi,hb'⟩
  · exact False.elim (evenExchange hc rfl (by decide) h)
  apply rainbowContain (pairSub ha (by omega) hs)
  rcases hb' with h|h
  · have he : B = verts P := by
      apply funext
      intro v
      apply propext
      refine ⟨fun hv => ?_,hi v⟩
      apply Classical.byContradiction
      intro hn
      have := cardStrict hi hv hn
      rw [cardList hp.1.2.1,hp.2,h] at this
      omega
    subst B
    exact sixTen hc hr hp hc'
  exact (sixEleven hc hr hc' h).2.2

theorem oddBase (hc : critical c a b m) (ho : m%2 = 1) :
    HasRainbowCopy c (pair a b) := by
  have hm := hc.2.2.2.1
  by_cases h : m = 5
  · subst m;exact fiveBase hc
  apply False.elim
  apply oddObstruction hc ho
  by_cases he : m = 7 ∨ m = 9
  · exact oddSevenNine hc he
  have hl : 11 ≤ m := by omega
  obtain ⟨R,hr⟩ := getRep c
  obtain ⟨P,hp,ha⟩ := criticalRim hc hr (largeOddTwoConnected hc ho hl hr) (Or.inl ⟨ho,hl⟩)
  exact ⟨R,P,hr,hp,ha⟩

theorem evenBase (hc : critical c a b m) (he : m%2 = 0) :
    HasRainbowCopy c (pair a b) := by
  have hm := hc.2.2.2.1
  by_cases h : m = 6
  · subst m;exact sixBase hc
  exact False.elim (evenExchange hc he (by omega) (evenLargeRim hc he (by omega)))

theorem orderedBase (ha : 2 ≤ a) (hb : a ≤ b) (hs : a+b = m) (hm : 5 ≤ m) :
    antiRamsey (pairStart m) (pair a b) ≤ L m (pairStart m) := by
  apply (threshold _ _ _).mpr
  intro d hq
  apply Classical.byContradiction
  intro hf
  have hc : critical d a b m := ⟨ha,hb,hs,hm,rfl,hq,hf⟩
  by_cases he : m%2 = 0
  · exact hf (evenBase hc he)
  exact hf (oddBase hc (by omega))

theorem pairBase (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hm : 5 ≤ m) :
    antiRamsey (pairStart m) (pair a b) ≤ L m (pairStart m) := by
  by_cases h : a ≤ b
  · exact orderedBase ha h hs hm
  apply Nat.le_trans _ (orderedBase hb (by omega : b ≤ a) (by omega) hm)
  exact monotoneAR (permContain (List.Perm.swap _ _ [])) (by
    have := (baseGap (m := m) (by omega)).1
    simp [pair];omega)

-- §1.3 and §3.
theorem cheapDeletion (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n)
    (hf : avoids c (pair a b)) : ∃ v, lose c v ≤ m-2 := by
  apply Classical.byContradiction
  intro h
  apply hf
  apply splitLongPath ha hb hs hn
  intro G hr
  apply minLower (by omega)
  intro v
  have := deletionLoss hr v
  have h' : ¬ lose c v ≤ m-2 := fun hv => h ⟨v,hv⟩
  omega

theorem pairStep (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hm : 5 ≤ m)
    (hn : pairStart m < n) (ih : antiRamsey (n-1) (pair a b) ≤ L m (n-1)) :
    antiRamsey n (pair a b) ≤ L m n := by
  have h := (baseGap (m := m) (by omega)).1
  apply arBound.mpr
  intro c hf
  obtain ⟨v,hv⟩ := cheapDeletion ha hb hs (by omega) hf
  have := deletionBound hf v
  have := linearStep (m := m) (n := n) (by omega) (by omega)
  omega

-- FGLX, Theorem 10 as used at m = 4.
/- The two four-vertex paths case. Start with a rainbow matching of four
   edges. Regard its edges as four blocks of order two. On nine vertices
   the ninth vertex lies in a singleton W. Opposite pairs of blocks cannot
   both be linked by representative edges. If no block is isolated among
   the four, all the links must lie in a star. -/
section Fang
variable {c : Coloring 9} {G : Graph 9} {A B C D W : VSet 9}

theorem fangDisjoint {j : Nat} {c : Coloring j} {G : Graph j} {A B : VSet j}
    (hr : rep c G) (ha : avoids c [4,4]) (hd : apart A B)
    (hp : hasPath G A 4) (hq : hasPath G B 4) : False := by
  obtain ⟨P,hP,h1⟩ := hp
  obtain ⟨Q,hQ,h2⟩ := hq
  apply ha
  apply repCopy hr
  refine ⟨[P,Q],⟨by simp [h1,h2],?_⟩,?_⟩
  · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    apply List.nodup_append.mpr
    refine ⟨hP.2.1,hQ.2.1,?_⟩
    rintro v hv _ hw rfl
    exact hd v (hP.2.2.1 v hv) (hQ.2.2.1 v hw)
  intro e he
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
  exact he.elim (hP.2.2.2 e) (hQ.2.2.2 e)

-- Five edges force a P₄ on either four or five vertices. In the five-vertex
-- case Erdős–Gallai alone permits equality, so inspect one component.
theorem fangFiveEdges {S : VSet 9} {G : Graph 9} (hs : 4 ≤ card S)
    (hs' : card S ≤ 5) (he : 5 ≤ countIn G S) : hasPath G S 4 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx⟩ := cardPos (S := S) (by omega)
  obtain ⟨B,hb,hx'⟩ := componentAt G hx
  have hmono : component (induced G S) (allV 9) B := by
    refine ⟨fun _ _ => trivial,connectedEnlarge hb.2.1 ?_,?_⟩
    · exact fun _ h h' => ⟨h,hb.1 _ h'.1,hb.1 _ h'.2⟩
    rintro i j hi _ ⟨e,he,hg,h1,h2⟩
    exact hb.2.2 i j hi (by have := pairVertices he; grind) ⟨e,he,hg⟩
  obtain ⟨h1,h2⟩ := egComponentSplit hmono hb.1
  have hh := egPathBound (G := G) (S := diffV S B) (k := 3) (by
    intro P hp
    apply Nat.le_of_not_gt
    intro hl
    exact h (pathLengthDown (pathWiden hp (fun _ h => h.1)) (by decide) hl))
  have hp : 0 < card B := List.length_pos_of_mem (vertexMem.mpr hx')
  have hl := sixCliqueCap G B
  rcases (noFourClassification h).1 _ hb with hB|hB|hB
  · rw [hB] at hl
    change countIn G B ≤ 0 at hl
    omega
  · have := starEdgeCount hB; omega
  have hB' := hB.1
  rw [hB'] at hl
  change countIn G B ≤ 3 at hl
  have hd : card (diffV S B) ≤ 2 := by omega
  have ht := sixCliqueCap G (diffV S B)
  unfold chooseTwo at ht
  have := Nat.mul_le_mul hd (show card (diffV S B) - 1 ≤ 1 by omega)
  omega

theorem fangDegCap {S : VSet 9} {G : Graph 9} {y : Fin 9} (hy : S y) :
    degreeIn G S y < card S := by
  apply cardStrict (x := y) _ hy (fun h => adjNe h rfl)
  rintro z ⟨e,he,_,h1,h2⟩
  have := pairVertices he
  grind

theorem fangChooseVertex {S : VSet 9} {G : Graph 9} (hs : 6 ≤ card S)
    (hs' : card S ≤ 7) (he : 2 * card S + 2 ≤ countIn G S) :
    ∃ y, S y ∧ 2 ≤ degreeIn G S y ∧ degreeIn G S y + card S + 4 ≤ countIn G S := by
  by_cases h : clique G S
  · have hc : induced G S = endsIn S := by
      funext e
      exact propext ⟨And.right,fun h' => ⟨h _ h',h'⟩⟩
    have hg : countIn G S = chooseTwo (card S) := by rw [countIn,hc,cliqueCount]
    obtain ⟨y,hy⟩ := cardPos (S := S) (by omega)
    have hd := fangDegCap (G := G) hy
    have h1 := egVertexDelete G S y
    have h2 := sixCliqueCap G (without S y)
    have h3 := removeOneCard hy
    refine ⟨y,hy,?_⟩
    have hx : card S = 6 ∨ card S = 7 := by omega
    rcases hx with hx|hx <;> rw [hx] at hg <;>
      rw [show card (without S y) = card S - 1 by omega,hx] at h2 <;>
      simp [chooseTwo] at h2 hg <;> omega
  obtain ⟨e,⟨ha,hb⟩,hne⟩ : ∃ e, endsIn S e ∧ ¬ G e :=
    Classical.byContradiction fun hn => h fun e he =>
      Classical.byContradiction fun hg => hn ⟨e,he,hg⟩
  have hne' : e.val.1 ≠ e.val.2 := by have := e.property; omega
  have hn : ¬ adj G e.val.1 e.val.2 :=
    fun ha => hne (edgeOfAdj ha _ (by simp [onEdges,edgeBetween,e.property]))
  have hmax (p q : Fin 9) (hp : S p) (hq : S q) (hneq : p ≠ q) (hn : ¬ adj G p q) :
      degreeIn G S p + card S + 4 ≤ countIn G S := by
    have hd : degreeIn G S p < card (without S p) := by
      apply cardStrict (x := q) _ ⟨hq,hneq.symm⟩
      · exact fun ⟨e,he,hg,_⟩ => hn ⟨e,he,hg⟩
      rintro v ⟨f,hf,hg,h1,h2⟩
      exact ⟨by have := pairVertices hf; grind,Ne.symm (adjNe (show adj G p v from ⟨f,hf,hg⟩))⟩
    have := removeOneCard hp; omega
  by_cases hd : 2 ≤ degreeIn G S e.val.1
  · exact ⟨_,ha,hd,hmax _ _ ha hb hne' hn⟩
  refine ⟨_,hb,?_,hmax _ _ hb ha hne'.symm (fun h => hn (adjSym h))⟩
  let T := without S e.val.1
  have ht : T e.val.2 := ⟨hb,hne'.symm⟩
  have hle : degreeIn G T e.val.2 ≤ degreeIn G S e.val.2 := by
    apply cardMono
    rintro v ⟨f,hf,hg,h1,h2⟩
    exact ⟨f,hf,hg,h1.1,h2.1⟩
  have h1 : countIn G S ≤ countIn G T + degreeIn G S e.val.1 :=
    egVertexDelete _ _ _
  have h2 := egVertexDelete G T e.val.2
  have h3 : card T + 1 = card S := removeOneCard ha
  have h4 := removeOneCard ht
  have h5 := sixCliqueCap G (without T e.val.2)
  have h6 : card (without T e.val.2) = 4 ∨ card (without T e.val.2) = 5 := by omega
  rcases h6 with h6|h6 <;> rw [h6] at h5 <;> simp [chooseTwo] at h5 <;> omega

theorem fangDense {c : Coloring 9} {G : Graph 9} {S : VSet 9} {u : Fin 9}
    (hr : rep c G) (ha : avoids c [4,4]) (hn : ¬ S u) (hs : 6 ≤ card S)
    (hs' : card S ≤ 7) (he : 2 * card S + 2 ≤ countIn G S)
    (hu : ∀ y, S y → ∀ e ∈ edgeBetween u y, ∃ v, ¬ S v ∧ adj (swapIn c G e) u v) :
    False := by
  obtain ⟨y,hy,hdeg,hle⟩ := fangChooseVertex hs hs' he
  have hne : u ≠ y := by intro h; subst y; contradiction
  obtain ⟨e,he⟩ := pairExists hne
  have hm : e ∈ edgeBetween u y := by simp [he]
  let R := swapIn c G e
  have huy : adj R u y := ⟨e,hm,Or.inl rfl⟩
  obtain ⟨v,hv,huv⟩ := hu y hy e hm
  have hz : ∃ z, S z ∧ adj R y z := by
    let N := neighbors (induced G S) y
    change 2 ≤ card N at hdeg
    obtain ⟨a,ha⟩ := cardPos (S := N) (by omega)
    obtain ⟨b,hb,hba⟩ := cardPos (S := without N a) (by have := removeOneCard ha; omega)
    have hnb (z : Fin 9) (hz : N z) : S z ∧ adj G y z := by
      obtain ⟨f,hf,hg,h1,h2⟩ := hz
      exact ⟨by have := pairVertices hf; grind,f,hf,hg⟩
    obtain ⟨hsa,hya⟩ := hnb a ha
    obtain ⟨hsb,hyb⟩ := hnb b hb
    rcases sixSwap (B := fun i => i = y) hr e rfl rfl
      (Ne.symm (adjNe hya)) (Ne.symm (adjNe hyb)) hya hyb (.inr hba.symm) with h|h
    · exact ⟨_,hsa,h⟩
    exact ⟨_,hsb,h⟩
  obtain ⟨z,hz,hyz⟩ := hz
  let T := without (without S y) z
  have hz' : without S y z := ⟨hz,(adjNe hyz).symm⟩
  have hcard : card T + 2 = card S := by
    have := removeOneCard hy
    have := removeOneCard hz'
    unfold T
    omega
  have hcount : 5 ≤ countIn R T := by
    obtain ⟨f,hf,hcol⟩ := hr.2 e
    have hswap : countIn G T ≤ countIn R T + 1 := by
      apply lenSubset (edgeListNodup (induced G T)) (r := f :: edges (induced R T))
      intro g hg
      obtain ⟨hg',hT⟩ := (memEdges _).mp hg
      by_cases h : c g = c e
      · exact List.mem_cons.mpr (.inl (repInject hr.1 hg' hf (h.trans hcol.symm)))
      exact List.mem_cons_of_mem _ ((memEdges _).mpr ⟨.inr ⟨hg',h⟩,hT⟩)
    have := egVertexDelete G S y
    have := egVertexDelete G (without S y) z
    have := fangDegCap (G := G) hz'
    have := removeOneCard hy
    unfold T at hswap ⊢
    omega
  have hq := fangFiveEdges (by omega) (by omega) hcount
  have hp : pathOn R (allV 9) [v,u,y,z] := by
    have h1 := pathPrepend (pathSingleton R (x := z) (S := allV 9) trivial) rfl hyz trivial
      (by simp [adjNe hyz])
    have h2 := pathPrepend h1 rfl huy trivial (by simp;grind)
    exact pathPrepend h2 rfl (adjSym huv) trivial (by have := adjNe huv; simp; grind)
  refine fangDisjoint (exchange hr e) ha (A := verts [v,u,y,z]) ?_
    ⟨_,⟨hp.1,hp.2.1,fun _ h => h,hp.2.2.2⟩,rfl⟩ hq
  intro i hi ht
  simp [verts] at hi
  unfold T without at ht
  grind

section MatchingBlocks
variable {j : Nat} {c : Coloring j} {G : Graph j} {A B C D W : VSet j}

/-- Number of edges across the indicated pair of sets. -/
def fangCross (G : Graph j) (A B : VSet j) := size (bipart G A B)

theorem fangFlip (G : Graph j) (A B : VSet j) :
    fangCross G A B = fangCross G B A := congrArg size (bipartFlip G A B)

theorem fangAdjacent (h : 0 < fangCross G A B) :
    ∃ a b, A a ∧ B b ∧ adj G a b := by
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (l := edges (bipart G A B)) h
  obtain ⟨hg,h⟩ := (memEdges _).mp he
  exact h.elim (fun h => ⟨_,_,h.1,h.2,edgeAdj hg⟩)
    (fun h => ⟨_,_,h.2,h.1,adjSym (edgeAdj hg)⟩)

theorem fangSplit (G : Graph j) (ha : apart A B) :
    countIn G (unionV A B) = countIn G A + countIn G B + fangCross G A B := by
  let J : Graph j := fun e => induced G A e ∨ induced G B e
  have he : size J = countIn G A + countIn G B :=
    splitSize _ _ _ (fun _ => Iff.rfl) (fun e h h' => ha _ h.2.1 h'.2.1)
  rw [← he]
  apply splitSize
  · intro e
    unfold J induced bipart endsIn unionV
    grind
  intro e
  have h1 := ha e.val.1
  have h2 := ha e.val.2
  unfold J induced bipart endsIn
  grind

theorem fangAcross (G : Graph j) (h : apart A B) (D : VSet j) (hd : apart D A) :
    fangCross G D (unionV A B) = fangCross G D A + fangCross G D B := by
  apply splitSize
  · intro e
    unfold bipart unionV
    grind
  intro e
  have h1 := h e.val.1
  have h2 := h e.val.2
  have h3 := hd e.val.1
  have h4 := hd e.val.2
  unfold bipart
  grind

theorem fangUnion (h : apart A B) : card (unionV A B) = card A + card B :=
  partCardSplit h (fun _ => Iff.rfl)

theorem fangAll (h : card A = j) : A = allV j := by
  funext x
  apply propext
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  apply Classical.byContradiction
  intro hx
  have ht := cardStrict (T := allV j) (fun _ _ => trivial) (x := x) trivial hx
  rw [cardAll] at ht
  omega

theorem fangRev (h : apart A B) : apart B A := fun _ hb ha => h _ ha hb

theorem fangLeft (h : apart A C) (h' : apart B C) : apart (unionV A B) C :=
  fun _ hab => hab.elim (h _) (h' _)

theorem fangRight (h : apart A B) (h' : apart A C) : apart A (unionV B C) :=
  fun _ ha hbc => hbc.elim (h _ ha) (h' _ ha)

theorem fangCap (G : Graph j) (A : VSet j) : countIn G A ≤ chooseTwo (card A) := by
  rw [← cliqueCount]
  exact sizeMono (fun _ h => h.2)

/-- A two-vertex set spanning an edge. -/
def fangUnit (G : Graph j) (A : VSet j) :=
  card A = 2 ∧ ∀ x, A x → ∃ y, A y ∧ adj G x y

/-- Four disjoint edges and a disjoint set of the remaining j − 8 vertices. -/
structure FangLayout (G : Graph j) (A B C D W : VSet j) : Prop where
  a : fangUnit G A
  b : fangUnit G B
  cc : fangUnit G C
  d : fangUnit G D
  w : card W = j-8
  ab : apart A B
  ac : apart A C
  ad : apart A D
  aw : apart A W
  bc : apart B C
  bd : apart B D
  bw : apart B W
  cd : apart C D
  cw : apart C W
  dw : apart D W

theorem FangLayout.swapA (l : FangLayout G A B C D W) : FangLayout G B A C D W :=
  ⟨l.b,l.a,l.cc,l.d,l.w,fangRev l.ab,l.bc,l.bd,l.bw,l.ac,l.ad,l.aw,l.cd,l.cw,l.dw⟩

theorem FangLayout.swapB (l : FangLayout G A B C D W) : FangLayout G A C B D W :=
  ⟨l.a,l.cc,l.b,l.d,l.w,l.ac,l.ab,l.ad,l.aw,fangRev l.bc,l.cd,l.cw,l.bd,l.bw,l.dw⟩

theorem FangLayout.swapC (l : FangLayout G A B C D W) : FangLayout G A B D C W :=
  ⟨l.a,l.b,l.d,l.cc,l.w,l.ab,l.ad,l.ac,l.aw,l.bd,l.bc,l.bw,fangRev l.cd,l.dw,l.cw⟩

theorem fangTwo (ha : fangUnit G A) (hb : fangUnit G B) (hd : apart A B)
    (hx : 0 < fangCross G A B) : hasPath G (unionV A B) 4 := by
  obtain ⟨a,b,hA,hB,h⟩ := fangAdjacent hx
  obtain ⟨u,hu,ha⟩ := ha.2 a hA
  obtain ⟨v,hv,hb⟩ := hb.2 b hB
  exact starFourPath (Or.inl hu) (Or.inl hA) (Or.inr hB) (Or.inr hv)
    (adjSym ha) h hb (fun he => hd _ (he ▸ hu) hB) (fun he => hd _ (he ▸ hu) hv)
      (fun he => hd _ (he ▸ hA) hv)

theorem FangLayout.opposed (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) (h : 0 < fangCross G A B) : fangCross G C D = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro he
  exact fangDisjoint hr ha (fangLeft (fangRight l.ac l.ad) (fangRight l.bc l.bd))
    (fangTwo l.a l.b l.ab h) (fangTwo l.cc l.d l.cd he)

theorem fangSmall (G : Graph j) (h : card A = 2) : countIn G A ≤ 1 := by
  have hh := fangCap G A
  rw [h] at hh
  exact hh

theorem fangCrossBound {a b : Nat} (G : Graph j) (h : apart A B)
    (ha : card A = a) (hb : card B = b) : fangCross G A B ≤ a*b := by
  rw [← ha,← hb]
  exact bipartMax G h

end MatchingBlocks

theorem fangFork (hw : card W = 1) (hb : fangUnit G B) (hd : apart B C)
    (hbw : apart B W) (_hcw : apart C W) (h1 : 0 < fangCross G W B)
    (h2 : 0 < fangCross G W C) : hasPath G (unionV W (unionV B C)) 4 := by
  obtain ⟨x,b,hx,hB,hb'⟩ := fangAdjacent h1
  obtain ⟨y,z,hy,hC,hc⟩ := fangAdjacent h2
  have he : x = y := by
    apply Classical.byContradiction
    intro hn
    have hl : 2 ≤ card W := lenSubset (l := [x,y]) (r := vertices W) (by simp [hn])
      (by intro v hv;rcases List.mem_cons.mp hv with rfl|h;exact vertexMem.mpr hx
          exact vertexMem.mpr ((List.mem_singleton.mp h).symm ▸ hy))
    omega
  subst y
  obtain ⟨u,hu,ha⟩ := hb.2 b hB
  exact starFourPath (Or.inr (Or.inl hu)) (Or.inr (Or.inl hB)) (Or.inl hx)
    (Or.inr (Or.inr hC)) (adjSym ha) (adjSym hb') hc
    (fun he => hbw _ (he ▸ hu) hx) (fun he => hd _ (he ▸ hu) hC)
    (fun he => hd _ (he ▸ hB) hC)

theorem FangLayout.wedge (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) (h : 0 < fangCross G A B)
    (h1 : 0 < fangCross G W C) : fangCross G W D = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro he
  exact fangDisjoint hr ha
    (fangLeft (fangRight l.aw (fangRight l.ac l.ad)) (fangRight l.bw (fangRight l.bc l.bd)))
    (fangTwo l.a l.b l.ab h) (fangFork l.w l.cc l.cd l.cw l.dw h1 he)

-- Three links from one center vertex into the two outer blocks yield a
-- four-vertex path there. The four remaining vertices then have ≤ 3 edges.
theorem fangStarCut (hr : rep c G) (ha : avoids c [4,4]) (hc : fangUnit G C)
    (hd : fangUnit G D) (hcd : apart C D) (ha1 : card A = 1) (hb3 : card B = 4)
    (hac : apart A C) (had : apart A D) (hab : apart A B)
    (hcb : apart C B) (hdb : apart D B) :
    3 ≤ fangCross G A (unionV C D) → countIn G B ≤ 3 := by
  have hm := fangCrossBound G hac ha1 hc.1
  have hn := fangCrossBound G had ha1 hd.1
  intro he
  rw [fangAcross G hcd _ hac] at he
  apply Nat.le_of_not_gt
  intro hgt
  have hp := fangFork ha1 hc hcd (fangRev hac) (fangRev had) (by omega) (by omega)
  have hq : hasPath G B (card B) :=
    denseHamiltonPath (by omega) (by omega) (by unfold missing;rw [hb3,show chooseTwo 4 = 6 by decide];omega)
  rw [hb3] at hq
  exact fangDisjoint hr ha (fangLeft hab (fangLeft hcb hdb)) hp hq

theorem fangPairSplit (h : card A = 2) :
    ∃ X Y, A = unionV X Y ∧ apart X Y ∧ card X = 1 ∧ card Y = 1 := by
  obtain ⟨x,hx⟩ := cardPos (S := A) (by omega)
  have hs := removeOneCard hx
  refine ⟨fun y => y = x,without A x,?_,?_,wingSingleton x,by omega⟩
  · funext y
    simp [unionV,without]
    grind
  rintro _ rfl h
  exact h.2 rfl

theorem fangStarCount (hr : rep c G) (ha : avoids c [4,4]) (hc : fangUnit G C)
    (hd : fangUnit G D) (hcd : apart C D) (ha2 : card A = 2) (hb3 : card B = 3)
    (hac : apart A C) (had : apart A D) (hab : apart A B)
    (hcb : apart C B) (hdb : apart D B) (hp : 1 ≤ countIn G B)
    (hno : fangCross G C D = 0) (hnb : fangCross G B (unionV C D) = 0) :
    size G ≤ 16 := by
  obtain ⟨X,Y,hxy,hdis,hx,hy⟩ := fangPairSplit ha2
  subst A
  have xb : apart X B := fun v hv => hab v (Or.inl hv)
  have yb : apart Y B := fun v hv => hab v (Or.inr hv)
  have xc : apart X C := fun v hv => hac v (Or.inl hv)
  have xd : apart X D := fun v hv => had v (Or.inl hv)
  have yc : apart Y C := fun v hv => hac v (Or.inr hv)
  have yd : apart Y D := fun v hv => had v (Or.inr hv)
  let T := unionV C D
  have ht : card T = 4 := by unfold T;rw [fangUnion hcd,hc.1,hd.1]
  have xt : apart X T := fangRight xc xd
  have yt : apart Y T := fangRight yc yd
  have bt : apart B T := fangRight (fangRev hcb) (fangRev hdb)
  have at' := fangLeft xt yt
  have ht' := fangRight hab at'
  have hall : unionV (unionV X Y) (unionV B T) = allV 9 := by
    apply fangAll
    rw [fangUnion ht',ha2,fangUnion bt,hb3,ht]
  have hsum := fangSplit G ht'
  rw [hall,countAllEdges,fangSplit G bt,fangAcross G bt _ hab,
    fangFlip G _ B,fangFlip G (unionV X Y) T,
    fangAcross G hdis _ (fangRev xb),fangAcross G hdis _ (fangRev xt),
    fangFlip G B X,fangFlip G B Y,fangFlip G T X,fangFlip G T Y] at hsum
  have h1 := fangSmall G ha2
  have h2 : countIn G T ≤ 2 := by
    have h := fangSplit G hcd
    have := fangSmall G hc.1
    have := fangSmall G hd.1
    unfold T
    omega
  have h3 := fangCap G B
  rw [hb3,show chooseTwo 3 = 3 by decide] at h3
  have h4 := fangCrossBound G xb hx hb3
  have h5 := fangCrossBound G yb hy hb3
  have h6 := fangCrossBound G xt hx ht
  have h7 := fangCrossBound G yt hy ht
  have l := fangStarCut hr ha hc hd hcd hx
    (show card (unionV Y B) = 4 by rw [fangUnion yb,hy,hb3])
    xc xd (fangRight hdis xb) (fangRight (fangRev yc) hcb) (fangRight (fangRev yd) hdb)
  have r := fangStarCut hr ha hc hd hcd hy
    (show card (unionV X B) = 4 by rw [fangUnion xb,hx,hb3])
    yc yd (fangRight (fangRev hdis) yb) (fangRight (fangRev xc) hcb) (fangRight (fangRev xd) hdb)
  rw [fangSplit G yb] at l
  rw [fangSplit G xb] at r
  change fangCross G B T = 0 at hnb
  change 3 ≤ fangCross G X T → _ at l
  change 3 ≤ fangCross G Y T → _ at r
  omega

theorem FangLayout.starCap (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) (hbc : fangCross G B C = 0)
    (hbd : fangCross G B D = 0) (hcd : fangCross G C D = 0)
    (hwc : fangCross G W C = 0) (hwd : fangCross G W D = 0) :
    size G ≤ 16 := by
  have hb : card (unionV B W) = 3 := by rw [fangUnion l.bw,l.b.1,l.w]
  have hp : 1 ≤ countIn G (unionV B W) := by
    obtain ⟨x,hx⟩ := cardPos (S := B) (by rw [l.b.1];decide)
    obtain ⟨y,hy,e,he,hg⟩ := l.b.2 x hx
    have h : endsIn B e := by
      have := pairVertices he
      unfold endsIn
      grind
    exact List.length_pos_of_mem (l := edges (induced G (unionV B W)))
      ((memEdges _).mpr ⟨hg,Or.inl h.1,Or.inl h.2⟩)
  apply fangStarCount hr ha l.cc l.d l.cd l.a.1 hb l.ac l.ad (fangRight l.ab l.aw)
    (fangRight (fangRev l.bc) l.cw) (fangRight (fangRev l.bd) l.dw) hp hcd
  rw [fangFlip,fangAcross G l.bw _ (fangRev (fangRight l.bc l.bd)),
    fangFlip G _ B,fangFlip G _ W,fangAcross G l.cd B l.bc,fangAcross G l.cd W (fangRev l.cw)]
  omega

theorem FangLayout.star (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) (hb : 0 < fangCross G A B)
    (hc : 0 < fangCross G A C) (hd : 0 < fangCross G A D) : size G ≤ 16 := by
  have hcd := l.opposed hr ha hb
  have hbd := l.swapB.opposed hr ha hc
  have hbc := l.swapC.swapB.opposed hr ha hd
  by_cases h : 0 < fangCross G W B
  · exact l.starCap hr ha hbc hbd hcd
      (l.swapC.swapB.wedge hr ha hd h) (l.swapB.wedge hr ha hc h)
  by_cases h' : 0 < fangCross G W C
  · exact l.swapB.starCap hr ha (by rwa [fangFlip]) hcd hbd (by omega) (l.wedge hr ha hb h')
  exact l.swapC.swapB.starCap hr ha (by rwa [fangFlip]) (by rwa [fangFlip]) hbc (by omega) (by omega)

theorem fangNoLink (h : fangCross G A B = 0) {u v : Fin 9}
    (hu : A u) (hv : B v) (ha : adj G u v) : False := by
  obtain ⟨e,he,hg⟩ := ha
  have hb : bipart G A B e := by
    refine ⟨hg,?_⟩
    have := pairVertices he
    grind
  have hpos : 0 < fangCross G A B :=
    List.length_pos_of_mem (l := edges (bipart G A B)) ((memEdges _).mpr hb)
  omega

-- An isolated matching block retains its edge when one end is joined to
-- the seven-vertex part, because the other end must still have a neighbor.
theorem fangPairAlone (hr : rep c G) (ha : avoids c [4,4])
    (hs : 17 ≤ size G) (hm : everyMin c 1) (hd : fangUnit G D)
    (ht : card A = 7) (had : apart D A) (hn : fangCross G D A = 0) : False := by
  have hall : unionV D A = allV 9 := fangAll (by rw [fangUnion had,hd.1,ht])
  have hsum := fangSplit G had
  rw [hall,countAllEdges] at hsum
  have hc := fangSmall G hd.1
  obtain ⟨u,hu⟩ := cardPos (S := D) (by rw [hd.1];decide)
  obtain ⟨v,hv,huv⟩ := hd.2 u hu
  have hne := adjNe huv
  apply fangDense hr ha (had _ hu) (by omega) (by omega) (by omega)
  intro y hy e he
  let H := swapIn c G e
  have hdeg : 1 ≤ deg H v := Nat.le_trans (hm _ (exchange hr e)) (minAt H v)
  obtain ⟨z,hz⟩ := cardPos (S := neighbors H v) hdeg
  have hvz : adj G v z := by
    obtain ⟨f,hf,hg⟩ := hz
    refine ⟨f,hf,?_⟩
    rcases hg with h|h
    · subst f
      rcases (pairEnds he).2.2 _ (pairEnds hf).1 with h|h
      · exact False.elim (hne h.symm)
      exact False.elim (had v hv (h.symm ▸ hy))
    exact h.1
  have hza : ¬A z := fun h => fangNoLink hn hv h hvz
  have hzd : D z := ((show unionV D A z from by rw [hall];trivial) : D z ∨ A z).resolve_right hza
  have hzu : z = u := by
    apply Classical.byContradiction
    intro h
    have h3 : 3 ≤ card D := lenSubset (l := [z,u,v]) (r := vertices D)
      (by simp [h,hne,Ne.symm (adjNe hvz)]) (by
        intro w hw
        rw [vertexMem]
        simp at hw
        grind)
    have := hd.1
    omega
  exact ⟨v,had v hv,by rw [← hzu];exact adjSym hz⟩

-- In a separated three-vertex part, one edge at the center survives any
-- single exchange. The remaining six vertices carry at least 14 edges.
theorem fangTripleAlone (hr : rep c G) (ha : avoids c [4,4]) (hs : 17 ≤ size G)
    (hd : fangUnit G D) (ht : card A = 6) (hw : card W = 1) (had : apart D A)
    (haw : apart W A) (hdw : apart D W) (hn : fangCross G D A = 0)
    (hn' : fangCross G W A = 0) (hc : 0 < fangCross G W D) : False := by
  have hs' := fangLeft had haw
  have h3 : card (unionV D W) = 3 := by rw [fangUnion hdw,hd.1,hw]
  have hall : unionV (unionV D W) A = allV 9 := fangAll (by rw [fangUnion hs',h3,ht])
  have hsum := fangSplit G hs'
  rw [hall,countAllEdges,fangFlip G (unionV D W) A,
    fangAcross G hdw _ (fangRev had),fangFlip G A D,fangFlip G A W] at hsum
  have hcap := fangCap G (unionV D W)
  rw [h3,show chooseTwo 3 = 3 by decide] at hcap
  obtain ⟨w,u,hw',hu,hwu⟩ := fangAdjacent hc
  obtain ⟨v,hv,huv⟩ := hd.2 u hu
  apply fangDense hr ha (had _ hu) (by omega) (by omega) (by omega)
  intro y hy e he
  obtain ⟨f,hf,hg⟩ := huv
  obtain ⟨g,hg',hg''⟩ := adjSym hwu
  by_cases h : c f = c e
  · have hn : c g ≠ c e := by
      intro hc
      have hfg := repInject hr.1 hg hg'' (h.trans hc.symm)
      have h' := pairVertices hf
      have h'' := pairVertices hg'
      have hn := hdw v hv
      have hne := hdw u hu
      grind
    exact ⟨w,haw _ hw',g,hg',Or.inr ⟨hg'',hn⟩⟩
  exact ⟨v,had _ hv,f,hf,Or.inr ⟨hg,h⟩⟩

-- A block isolated among the four either stands alone or meets W. In the
-- latter case each link from W to another block rules out all four edges
-- between the opposite two blocks.
theorem FangLayout.isolate (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) (hs : 17 ≤ size G) (hm : everyMin c 1)
    (had : fangCross G A D = 0) (hbd : fangCross G B D = 0)
    (hcd : fangCross G C D = 0) : False := by
  let T := unionV A (unionV B C)
  have hbc := fangRight l.ab l.ac
  have ht : card T = 6 := by unfold T;rw [fangUnion hbc,fangUnion l.bc,l.a.1,l.b.1,l.cc.1]
  have hd : apart D T := fangRev (fangLeft l.ad (fangLeft l.bd l.cd))
  have hw : apart W T := fangRev (fangLeft l.aw (fangLeft l.bw l.cw))
  have hn : fangCross G D T = 0 := by
    unfold T
    rw [fangAcross G hbc _ (fangRev l.ad),fangAcross G l.bc _ (fangRev l.bd),
      fangFlip G D A,fangFlip G D B,fangFlip G D C,had,hbd,hcd]
  by_cases h : 0 < fangCross G W D
  · apply fangTripleAlone hr ha hs l.d ht l.w hd hw l.dw hn _ h
    have h3 : card (unionV D W) = 3 := by rw [fangUnion l.dw,l.d.1,l.w]
    have hall : unionV (unionV D W) T = allV 9 :=
      fangAll (by rw [fangUnion (fangLeft hd hw),h3,ht])
    have hsum := fangSplit G (fangLeft hd hw)
    rw [hall,countAllEdges,fangFlip G (unionV D W) T,
      fangAcross G l.dw _ (fangRev hd),fangFlip G T D,fangFlip G T W] at hsum
    have hcap := fangCap G (unionV D W)
    rw [h3,show chooseTwo 3 = 3 by decide] at hcap
    have ht' : countIn G T =
        countIn G A + (countIn G B + countIn G C + fangCross G B C)
          + (fangCross G A B + fangCross G A C) := by
      unfold T
      rw [fangSplit G hbc,fangSplit G l.bc,fangAcross G l.bc A l.ab]
    have hw' : fangCross G W T =
        fangCross G W A + (fangCross G W B + fangCross G W C) := by
      unfold T
      rw [fangAcross G hbc _ (fangRev l.aw),fangAcross G l.bc _ (fangRev l.bw)]
    have h1 := l.wedge hr ha
    have h2 := l.swapB.wedge hr ha
    have h3' := l.swapA.swapB.swapA.wedge hr ha
    have h4 := fangCrossBound G l.ab l.a.1 l.b.1
    have h5 := fangCrossBound G l.ac l.a.1 l.cc.1
    have h6 := fangCrossBound G l.bc l.b.1 l.cc.1
    have h7 := fangCrossBound G (fangRev l.aw) l.w l.a.1
    have h8 := fangCrossBound G (fangRev l.bw) l.w l.b.1
    have h9 := fangCrossBound G (fangRev l.cw) l.w l.cc.1
    have := fangSmall G l.a.1
    have := fangSmall G l.b.1
    have := fangSmall G l.cc.1
    rw [fangFlip G C B] at h3'
    omega
  apply fangPairAlone hr ha hs hm l.d (A := unionV W T)
    (by rw [fangUnion hw,l.w,ht]) (fangRight l.dw hd)
  rw [fangAcross G hw _ l.dw,fangFlip G D W,hn]
  omega

theorem FangLayout.impossible (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) (hs : 17 ≤ size G) (hm : everyMin c 1) : False := by
  have d := l.isolate hr ha hs hm
  have cc := l.swapC.isolate hr ha hs hm
  have b := l.swapB.swapC.isolate hr ha hs hm
  have a := l.swapA.swapB.swapC.isolate hr ha hs hm
  rw [fangFlip G D C] at cc
  rw [fangFlip G C B,fangFlip G D B] at b
  rw [fangFlip G B A,fangFlip G C A,fangFlip G D A] at a
  have ab := l.opposed hr ha
  have ac := l.swapB.opposed hr ha
  have ad := l.swapC.swapB.opposed hr ha
  have sa := l.star hr ha
  have sb := l.swapA.star hr ha
  have sc := l.swapB.swapA.star hr ha
  have sd := l.swapC.swapB.swapA.star hr ha
  rw [fangFlip G B A] at sb
  rw [fangFlip G C A,fangFlip G C B] at sc
  rw [fangFlip G D A,fangFlip G D B,fangFlip G D C] at sd
  grind

section MatchingBlocks
variable {j : Nat} {c : Coloring j} {G : Graph j} {A B C D W : VSet j}

theorem fangUnitOf {P : WalkList j} (hl : P.length = 2)
    (hd : P.Nodup) (hg : linked G P) : fangUnit G (verts P) := by
  refine ⟨by rw [cardList hd,hl],?_⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y, P = [x,y] := by
    match P with
    | [] | [_] | _::_::_::_ => simp at hl
    | [x,y] => exact ⟨x,y,rfl⟩
  have ha := indexAdj (x := x) (y := y) (i := 0) hg hd rfl rfl
  intro z hz
  simp [verts] at hz
  rcases hz with rfl|rfl
  · exact ⟨_,by simp [verts],ha⟩
  exact ⟨_,by simp [verts],adjSym ha⟩

theorem fangLayoutOf (hc : HasRainbowCopy c (matching 4)) :
    ∃ G A B C D W, rep c G ∧ FangLayout G A B C D W := by
  obtain ⟨ps,⟨hl,hd⟩,hr⟩ := hc
  have hR : rainbow c (onEdges (ps.flatMap pathEdges)) :=
    rainbowOf (fun _ _ h h' he => injectList hr h h' he)
  obtain ⟨R,hrep,hg⟩ := extendRainbow hR
  have ht : ∀ P ∈ ps, linked R P := fun _ h _ he =>
    hg _ (List.mem_flatMap.mpr ⟨_,h,he⟩)
  change ps.map List.length = [2,2,2,2] at hl
  obtain ⟨P,ps,rfl,hp,hl⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨Q,ps,rfl,hq,hl⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨H,ps,rfl,hh,hl⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨J,rfl,hj⟩ := List.map_eq_singleton_iff.mp hl
  let W := outside (verts [P,Q,H,J].flatten)
  have hw : card W = j-8 := by
    have h := cardOutside (verts [P,Q,H,J].flatten)
    rw [cardList hd] at h
    rw [show [P,Q,H,J].flatten.length = 8 by simp [hp,hq,hh,hj]] at h
    unfold W
    omega
  refine ⟨R,verts P,verts Q,verts H,verts J,W,hrep,?_⟩
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.nodup_append] at hd
  refine ⟨fangUnitOf hp hd.1 (ht _ (by simp)),fangUnitOf hq hd.2.1.1 (ht _ (by simp)),
    fangUnitOf hh hd.2.1.2.1.1 (ht _ (by simp)),fangUnitOf hj hd.2.1.2.1.2.1 (ht _ (by simp)),
    hw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [apart,verts,W,outside,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.mem_append] at *
    grind

end MatchingBlocks

section SpanningBlocks
variable {c : Coloring 8} {G : Graph 8} {A B C D W : VSet 8}

theorem FangLayout.sumBound (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) : fangCross G A B + fangCross G C D ≤ 4 := by
  have h1 := fangCrossBound G l.ab l.a.1 l.b.1
  have h2 := fangCrossBound G l.cd l.cc.1 l.d.1
  by_cases h : 0 < fangCross G A B
  · have := l.opposed hr ha h
    omega
  omega

-- Each pair of opposite block pairs contributes at most four edges.
theorem FangLayout.eight (l : FangLayout G A B C D W) (hr : rep c G)
    (ha : avoids c [4,4]) : size G ≤ 16 := by
  have hh := fangLeft (fangRight l.ac l.ad) (fangRight l.bc l.bd)
  have hall : unionV (unionV A B) (unionV C D) = allV 8 := by
    apply fangAll
    rw [fangUnion hh,fangUnion l.ab,fangUnion l.cd,l.a.1,l.b.1,l.cc.1,l.d.1]
  have he := fangSplit G hh
  rw [hall,countAllEdges,fangSplit G l.ab,fangSplit G l.cd,
    fangAcross G l.cd _ (fangLeft l.ac l.bc),fangFlip G _ C,fangFlip G (unionV A B) D,
    fangAcross G l.ab C (fangRev l.ac),fangAcross G l.ab D (fangRev l.ad),
    fangFlip G C A,fangFlip G C B,fangFlip G D A,fangFlip G D B] at he
  have h1 := l.sumBound hr ha
  have h2 := l.swapB.sumBound hr ha
  have h3 := l.swapC.swapB.sumBound hr ha
  have h4 := fangSmall G l.a.1
  have h5 := fangSmall G l.b.1
  have h6 := fangSmall G l.cc.1
  have h7 := fangSmall G l.d.1
  omega

theorem fangEight : antiRamsey 8 [4,4] ≤ 16 := by
  apply (threshold _ _ _).mpr
  intro d hq
  apply Classical.byContradiction
  intro ha
  have hc : antiRamsey 8 (matching 4) ≤ 16 := by
    have h := matchingSpanning (m := 4) (by decide)
    exact Nat.le_trans (Nat.le_of_eq h) (by decide)
  obtain ⟨G,A,B,C,D,W,hr,l⟩ := fangLayoutOf ((threshold _ _ _).mp hc d hq)
  have h := l.eight hr ha
  rw [repSize hr,hq] at h
  omega

end SpanningBlocks

theorem fangNine : antiRamsey 9 [4,4] ≤ 16 := by
  apply (threshold _ _ _).mpr
  intro d hq
  apply Classical.byContradiction
  intro ha
  have hf : avoids d [4,4] := ha
  have hm : everyMin d 1 := by
    have h := deletionMin hf
    rw [hq,show 9-1 = 8 by decide] at h
    intro R hR
    have := fangEight
    have := h R hR
    omega
  have hc : antiRamsey 9 (matching 4) ≤ 16 := by
    rw [matchingNonspanning (by decide) (by decide)]
    decide
  obtain ⟨G,A,B,C,D,W,hr,l⟩ := fangLayoutOf ((threshold _ _ _).mp hc d hq)
  exact l.impossible hr hf (by rw [repSize hr,hq];decide) hm

end Fang

-- FGLX, Theorem 10. The induction above nine vertices uses cheap deletion.
theorem fangTwoFours (hn : 8 ≤ n) :
    antiRamsey n [4,4] = max (C 4) (L 4 n) := by
  apply Nat.le_antisymm _ (pairLower (a := 2) (b := 2) (m := 4)
    (by decide) (by decide) (by decide) hn)
  change antiRamsey n [4,4] ≤ _
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h8 : k+1 = 8
    · rw [h8];exact Nat.le_trans fangEight (by decide)
    by_cases h9 : k+1 = 9
    · rw [h9];exact Nat.le_trans fangNine (by decide)
    have hi := ih (by omega)
    apply arBound.mpr
    intro d hf
    obtain ⟨v,hv⟩ := cheapDeletion (a := 2) (b := 2) (m := 4)
      (by decide) (by decide) (by decide) hn hf
    have hd := deletionBound hf v
    change UsesColors d ≤ antiRamsey k [4,4] + lose d v at hd
    have hL (a : Nat) : L 4 a = 2*a + 1 - 3 := rfl
    have hC : C 4 = 16 := by decide
    rw [hL,hC] at hi ⊢
    omega

theorem twoPaths (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n) :
    antiRamsey n (pair a b) = max (C m) (L m n) := by
  by_cases h : m = 4
  · subst m
    have : a = 2 := by omega
    have : b = 2 := by omega
    subst a b
    exact fangTwoFours hn
  have hm : 5 ≤ m := by omega
  by_cases ht : n < pairStart m
  · rw [pairClique ha hb hs hn ht]
    have := crossover (by omega) hn
    omega
  apply Nat.le_antisymm _ (pairLower ha hb hs hn)
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  clear hn
  induction n with
  | zero => unfold pairStart at ht;omega
  | succ k ih =>
    by_cases he : k+1 = pairStart m
    · rw [he];exact pairBase ha hb hs hm
    exact pairStep ha hb hs hm (by omega) (ih (by omega))

end
end Papers.arxiv_2612_35802
