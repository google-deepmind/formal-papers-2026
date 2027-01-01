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

public import Papers.arxiv_2612_35802.CycleNormal

@[expose] public section

/-! Starred colors and selective graphs, following Montellano-Ballesteros
and Neumann-Lara, *An Anti-Ramsey Theorem on Cycles*. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k t i : Nat} {G H : Graph n} {S T : VSet n} {c : Coloring n}
    {P Q : WalkList n} {x y z a b u v : Fin n} {e f : Edge n}

/-- Color of the host edge between distinct vertices, extended by zero on the diagonal. -/
def col (c : Coloring n) (x y : Fin n) : Nat := ((edgeBetween x y).map c).headD 0
/-- No edge of G uses the indicated color. -/
def fresh (c : Coloring n) (G : Graph n) (i : Nat) := ∀ e, G e → c e ≠ i
/-- Adjoin the edge between two vertices, leaving the graph unchanged if they coincide. -/
def plus (G : Graph n) (x y : Fin n) : Graph n := fun e => G e ∨ e ∈ edgeBetween x y
/-- All edges of the given color within S are incident with x. -/
def starred (c : Coloring n) (S : VSet n) (x : Fin n) (i : Nat) :=
  ∀ e, endsIn S e → c e = i → incident e x
/-- Neighbors joined to x by edges whose colors are centered at x on S. -/
def pins (c : Coloring n) (S : VSet n) (G : Graph n) (x : Fin n) : VSet n :=
  fun y => adj G x y ∧ starred c S x (col c x y)
/-- Edges of G with a color centered at some vertex on S. -/
def marked (c : Coloring n) (S : VSet n) (G : Graph n) : Graph n :=
  fun e => G e ∧ ∃ x, starred c S x (c e)
/-- Deletion of any vertex of S loses at least t colors on S. -/
def high (c : Coloring n) (S : VSet n) (t : Nat) :=
  ∀ x, S x → palette c (without S x) + t ≤ palette c S

theorem betweenSym (x y : Fin n) : edgeBetween x y = edgeBetween y x := by
  unfold edgeBetween
  repeat' split
  all_goals first | rfl | omega

theorem colSym (c : Coloring n) (x y : Fin n) : col c x y = col c y x := by
  unfold col;rw [betweenSym]

theorem getEdge (h : x ≠ y) : ∃ e, e ∈ edgeBetween x y := by
  obtain ⟨e,he⟩ := pairExists h
  exact ⟨e,by simp [he]⟩

theorem edgeEnds (h : e ∈ edgeBetween x y) (hx : S x) (hy : S y) : endsIn S e := by
  have := pairVertices h;unfold endsIn;grind

theorem eqCol (c : Coloring n) (h : e ∈ edgeBetween x y) : c e = col c x y := by
  obtain ⟨f,hf⟩ := pairExists (adjNe (G := complete n) ⟨_,h,trivial⟩)
  simp [hf] at h
  simp [col,hf,h]

theorem adjPlus (G : Graph n) (hne : x ≠ y) : adj (plus G x y) x y := by
  obtain ⟨e,h⟩ := getEdge hne
  exact ⟨e,h,.inr h⟩

theorem plusPath (hp : pathOn G S P) (x y : Fin n) : pathOn (plus G x y) S P :=
  ⟨hp.1,hp.2.1,hp.2.2.1,fun _ h => .inl (hp.2.2.2 _ h)⟩

theorem plusRainbow (hr : rainbow c G) (hf : fresh c G (col c x y)) :
    rainbow c (plus G x y) := by
  apply rainbowOf
  rintro e f (he|he) (hg|hg) h
  · exact repInject hr he hg h
  · exact (hf _ he (h.trans (eqCol _ hg))).elim
  · exact (hf _ hg (h.symm.trans (eqCol _ he))).elim
  obtain ⟨g,hg'⟩ := pairExists (adjNe (G := complete n) ⟨_,he,trivial⟩)
  simp [hg'] at he hg
  exact he.trans hg.symm

theorem plusFresh (hf : fresh c G i) (hne : col c x y ≠ i) :
    fresh c (plus G x y) i := fun _ h => h.elim (hf _) (fun hh he => hne ((eqCol _ hh).symm.trans he))

theorem collide (hs : safe c S k) (hr : rainbow c G) (hp : pathOn G S P)
    (hh : P.head? = some x) (hl : P.getLast? = some y) (hn : P.length = k) (hk : 3 ≤ k) :
    ∃ f, pathGraph P f ∧ c f = col c x y := by
  have hne : x ≠ y := by
    obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hh
    have hL : L ≠ [] := by rintro rfl;simp at hn;omega
    rw [List.getLast?_cons_of_ne_nil hL] at hl
    exact fun h => (List.nodup_cons.mp hp.2.1).1 (h.symm ▸ List.mem_of_getLast? hl)
  apply Classical.byContradiction
  intro h
  have hf : fresh c (pathGraph P) (col c x y) := fun _ he hc => h ⟨_,he,hc⟩
  have hp' : pathOn (pathGraph P) S P := ⟨hp.1,hp.2.1,hp.2.2.1,fun _ h => h⟩
  exact avoidRep hs (plusRainbow (rainbowSub hr hp.2.2.2) hf)
    ⟨_,kpClose (plusPath hp' x y) hh hl (adjSym (adjPlus _ hne)) (by omega),hn⟩

theorem pinCount (hg : sample c S G) (hx : palette c (without S x) + t ≤ palette c S) :
    t ≤ card (pins c S (marked c S G) x) := by
  let I : Graph n := fun e => G e ∧ starred c S x (c e)
  have h := lenSubset (distinctErase ((edges (endsIn S)).map c))
    (r := colors c (endsIn (without S x)) ++ (edges I).map c) (by
      intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
      obtain ⟨f,hg',heq⟩ := hg.2.2 _ ((memEdges _).mp he)
      apply List.mem_append.mpr
      by_cases hs : starred c S x (c f)
      · exact .inr (List.mem_map.mpr ⟨f,(memEdges _).mpr ⟨hg',hs⟩,heq⟩)
      apply Or.inl
      rw [memColors]
      apply Classical.byContradiction
      intro hh;apply hs
      intro g h1 h2
      apply Classical.byContradiction
      intro hh'
      exact hh ⟨g,by unfold endsIn without;unfold incident at hh';unfold endsIn at h1;grind,h2.trans heq⟩)
  rw [List.length_append,List.length_map] at h
  change palette c S ≤ palette c (without S x) + size I at h
  have hi : size I ≤ deg I x := by
    apply Nat.le_trans _ (incidentBound I x)
    exact monoSize (fun _ h => ⟨h,h.2 _ (hg.2.1 _ h.1) rfl⟩)
  have hd : deg I x ≤ card (pins c S (marked c S G) x) := by
    apply cardMono
    rintro y ⟨e,he,hg',hs⟩
    exact ⟨⟨_,he,hg',x,hs⟩,by rw [←eqCol c he];exact hs⟩
  omega

/-- A rainbow subgraph of a cycle-avoiding coloring with centered colors and many pins at
every vertex. -/
structure Selective (c : Coloring n) (S : VSet n) (G : Graph n) (k : Nat) : Prop where
  hk : 4 ≤ k
  hs : safe c S k
  hr : rainbow c G
  hi : subgraph G (endsIn S)
  mark : ∀ e, G e → ∃ x, starred c S x (c e)
  many : ∀ x, S x → k/2 ≤ card (pins c S G x)

theorem selective (hk : 4 ≤ k) (hs : safe c S k) (hh : high c S (k/2))
    (hg : sample c S G) : Selective c S (marked c S G) k :=
  ⟨hk,hs,rainbowSub hg.1 (fun _ h => h.1),fun _ h => hg.2.1 _ h.1,
    fun _ h => h.2,fun x hx => pinCount hg (hh x hx)⟩

variable (h : Selective c S G k)
include h

theorem Selective.inSet (ha : adj G x y) : S y := by
  obtain ⟨e,he,hg⟩ := ha
  have := pairVertices he;have := h.hi _ hg;unfold endsIn at *;grind

theorem Selective.pinInside (hx : S x) (ha : ∀ y, pins c S G x y → y ∈ P) :
    k/2 ≤ hits (neighbors G x) P := by
  have hle : card (pins c S G x) ≤ hits (neighbors G x) P := by
    apply lenSubset (distinctVertices _)
    intro y hy
    exact List.mem_filter.mpr ⟨ha _ (vertexMem.mp hy),decide_eq_true (vertexMem.mp hy).1⟩
  exact Nat.le_trans (h.many x hx) hle

omit h in
theorem firstEdge (hd : (a::b::P).Nodup) (hf : pathGraph (a::b::P) f) (hi : incident f a) :
    f ∈ edgeBetween a b := by
  change f ∈ pathEdges (a::b::P) at hf
  rw [pathEdges,List.mem_append] at hf
  exact hf.resolve_right fun hf => (List.nodup_cons.mp hd).1 (pathEnds hf _ hi)

omit h in
theorem pathRestrict (hp : pathOn G S P) : pathOn (pathGraph P) S P :=
  ⟨hp.1,hp.2.1,hp.2.2.1,fun _ h => h⟩

omit h in
theorem headAdj (hp : pathOn G S (a::b::P)) : adj G a b :=
  indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl

theorem Selective.repeatAt (hx : S x) (ha : S a) (hne : x ≠ a) (hg : G f)
    (he : c f = col c x a) (hn : ¬ incident f x) :
    incident f a ∧ starred c S a (col c x a) := by
  obtain ⟨v,hv⟩ := h.mark _ hg
  have hi := hv _ (h.hi _ hg) rfl
  obtain ⟨e,hg'⟩ := getEdge hne
  have hv' := (pairEnds hg').2.2 _ (hv e (edgeEnds hg' hx ha) ((eqCol _ hg').trans he.symm))
  obtain rfl|rfl := hv'
  · contradiction
  exact ⟨hi,he ▸ hv⟩

theorem Selective.firstRepeat (hp : pathOn G S (a::b::P)) (hx : S x)
    (ho : x ∉ a::b::P) (hf : pathGraph (a::b::P) f) (he : c f = col c x a) :
    col c a b = col c x a ∧ starred c S a (col c x a) := by
  obtain ⟨hi,hs⟩ := h.repeatAt hx (hp.2.2.1 a (by simp [verts])) (by grind)
    (hp.2.2.2 _ hf) he (fun hh => ho (pathEnds hf _ hh))
  exact ⟨(eqCol _ (firstEdge hp.2.1 hf hi)).symm.trans he,hs⟩

theorem Selective.shift (hp : pathOn G S (a::b::P)) (hl : (a::b::P).getLast? = some z)
    (hn : (a::b::P).length+1 = k) (hx : S x) (ho : x ∉ a::b::P)
    (hf : fresh c (pathGraph (a::b::P)) (col c x z))
    (hne : col c x z ≠ col c x a) :
    col c a b = col c x a ∧ starred c S a (col c x a) := by
  have hxz : x ≠ z := fun h' => ho (h'.symm ▸ List.mem_of_getLast? hl)
  have hq := pathSnoc (plusPath (pathRestrict hp) x z) hl (adjSym (adjPlus _ hxz)) hx ho
  obtain ⟨f,hf',he⟩ := collide h.hs (plusRainbow (rainbowSub h.hr hp.2.2.2) hf) hq rfl
    (by rw [List.getLast?_append];rfl : (a::b::P ++ [x]).getLast? = some x) (by simp [←hn]) (by have := h.hk;omega)
  rw [colSym c a x] at he
  rcases hq.2.2.2 _ hf' with ht|ht
  · exact h.firstRepeat hp hx ho ht he
  exact (hne ((eqCol _ ht).symm.trans he)).elim

theorem Selective.adjFresh (hp : pathOn G S P) (ha : adj G x a)
    (ho : x ∉ P) : fresh c (pathGraph P) (col c x a) := by
  obtain ⟨e,he,hg⟩ := ha
  intro f hf hc
  have heq := repInject h.hr (hp.2.2.2 _ hf) hg (hc.trans (eqCol _ he).symm)
  exact ho (pathEnds (heq ▸ hf : pathGraph P e) _ (pairEnds he).1)

theorem Selective.noPins (hp : pathOn G S (a::b::P)) (hl : (a::b::P).getLast? = some z)
    (hn : (a::b::P).length+1 = k) (ho : x ∉ a::b::P)
    (ha : pins c S G b a) (hz : pins c S G z x) : False := by
  have hx := h.inSet hz.1
  have hh : col c x z ≠ col c x a := by
    intro hh
    have ha' := hp.2.2.1 a (by simp [verts])
    obtain ⟨e,he⟩ := getEdge (x := x) (y := a) (by grind)
    have hi := (pairEnds he).2.2 _ (hz.2 e (edgeEnds he hx ha')
      (by rw [eqCol c he,colSym c z x,hh]))
    rw [List.getLast?_cons_of_ne_nil (by simp)] at hl
    have := List.mem_of_getLast? hl
    have := (List.nodup_cons.mp hp.2.1).1
    grind
  obtain ⟨he,_⟩ := h.shift hp hl hn hx ho (h.adjFresh hp (adjSym hz.1) ho) hh
  obtain ⟨e,he'⟩ := getEdge (x := x) (y := a) (by grind)
  have := (pairEnds he').2.2 _ (ha.2 _ (edgeEnds he' hx (h.inSet ha.1))
    (by rw [eqCol c he',colSym c b a,he]))
  have := adjNe ha.1
  grind

omit h in
theorem spin (hp : cycleOn G S (a::b::P)) : cycleOn G S ((b::P) ++ [a]) := by
  simpa only [List.cons_append,List.nil_append] using (dcSpin (A := [a]) (a := b) (B := P) hp)

theorem Selective.spokes (P Q : WalkList n) (hp : cycleOn G S (P ++ Q))
    (hn : (P ++ Q).length + 1 = k) (ha : P.getLast? = some a) (hx : adj G x a)
    (ho : x ∉ P ++ Q) (hl : (P ++ Q).getLast? = some z)
    (hf : fresh c (pathGraph (P ++ Q)) (col c x z))
    (ht : col c x z = col c x a ∨ starred c S z (col c x z)) :
    col c x z = col c x a ∧ ∀ b ∈ P, col c x b = col c x a := by
  induction P generalizing z Q with
  | nil => simp at ha
  | cons b L ih =>
    have hs := h.inSet (adjSym hx)
    have hh : b::(L++Q) = (b::L)++Q := by simp
    have hb : b ∈ b::L ++ Q := by simp
    have ht' : col c x z = col c x b → col c x b = col c x a := by
      intro he
      rcases ht with ht|ht
      · exact he.symm.trans ht
      obtain ⟨e,he'⟩ := getEdge (x := x) (y := b) (by grind)
      have hi := (pairEnds he').2.2 _ (ht e (edgeEnds he' hs (hp.2.2.1 _ hb))
        (by rw [eqCol c he',he]))
      have hz := (List.mem_of_getLast? hl)
      have hne : L ++ Q ≠ [] := by
        have := hp.1; simp only [List.length_append,List.length_cons] at this;grind
      rw [←hh,List.getLast?_cons_of_ne_nil hne] at hl
      rcases hi with rfl|rfl
      · exact (ho hz).elim
      exact ((List.nodup_cons.mp hp.2.1).1 (List.mem_of_getLast? hl)).elim
    have hr : cycleOn G S (L ++ (Q ++ [b])) := by
      rw [←List.append_assoc]
      rw [←hh] at hp
      cases hq : L++Q with
      | nil => rw [hq] at hp;have := hp.1;simp at this
      | cons d U => rw [hq] at hp;exact spin hp
    have hm : (b::L ++ Q).Perm (L ++ (Q ++ [b])) := by
      rw [←hh,←List.append_assoc]
      exact List.perm_append_comm (l₁ := [b])
    have ho' : x ∉ L ++ (Q ++ [b]) := fun h' => ho (hm.mem_iff.mpr h')
    have hzb : col c x z = col c x b := by
      apply Classical.byContradiction
      intro he
      have hq : ∃ d U, L ++ Q = d::U := by
        have := hp.1
        cases heq : L++Q with
        | nil => rw [←hh,heq] at this;simp at this
        | cons d U => exact ⟨d,U,rfl⟩
      obtain ⟨d,U,hq⟩ := hq
      have h0 : b::L ++ Q = b::d::U := by rw [←hh,hq]
      have hc : col c b d = col c x b ∧ starred c S b (col c x b) := by
        rw [h0] at hp hn ho hl hf
        exact h.shift (dcOpen hp).1 hl hn hs ho hf he
      have hbd : adj G b d := by rw [h0] at hp;exact headAdj (dcOpen hp).1
      have hdiff : col c x b ≠ col c x a := by
        intro he'
        rw [h0] at hp ho
        obtain ⟨e,he'',hg⟩ := headAdj (pathRestrict (dcOpen hp).1)
        exact h.adjFresh (dcOpen hp).1 hx ho _ hg ((eqCol _ he'').trans (hc.1.trans he'))
      have hf' : fresh c (pathGraph (L ++ (Q ++ [b]))) (col c x b) := by
        intro f hf' he'
        obtain ⟨e,he'',hg⟩ := hbd
        have hef := repInject h.hr ((dcOpen hr).1.2.2.2 _ hf') hg
          (he'.trans ((eqCol _ he'').trans hc.1).symm)
        rw [hef] at hf'
        rw [←List.append_assoc,hq] at hr hf'
        exact endNotAdjacent hr.2.1 hr.1 rfl (by rw [List.getLast?_append];rfl)
          he'' hf'
      -- A marked spoke forces the next spoke to be marked in the same direction.
      have hz : L.getLast? = some a := by
        cases L with
        | nil => simp at ha;exact (hdiff (by rw [ha])).elim
        | cons _ _ => exact ha
      exact hdiff (ih (Q ++ [b]) hr (by rw [←hm.length_eq];exact hn) hz ho'
        (by simp) hf' (.inr hc.2)).1
    have he := ht' hzb
    refine ⟨hzb.trans he,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact he
    by_cases hab : L.getLast? = some a
    · exact (ih _ hr (by rw [←hm.length_eq];exact hn) hab ho'
        (by simp) (by rw [he];exact h.adjFresh (dcOpen hr).1 hx ho') (.inl he)).2 _ hi
    exact (hab (by rw [List.getLast?_cons_of_ne_nil (by grind : L ≠ [])] at ha;exact ha)).elim

theorem Selective.openFresh (hp : cycleOn G S P) (ha : a ∈ P) (hy : S y) (ho : y ∉ P) :
    ∃ Q, pathOn G S Q ∧ P.Perm Q ∧ Q.head? = some a ∧ fresh c (pathGraph Q) (col c y a) := by
  obtain ⟨L,hl,hm⟩ := dcRotate hp ha
  have hn : y ∉ a::L := fun hh => ho (hm.mem_iff.mpr hh)
  have hq := (dcOpen hl).1
  by_cases h' : fresh c (pathGraph (a::L)) (col c y a)
  · exact ⟨_,hq,hm,rfl,h'⟩
  cases L with
  | nil => have := hl.1;simp at this
  | cons b L =>
    have hs : ∃ e, pathGraph (a::b::L) e ∧ c e = col c y a :=
      Classical.byContradiction fun hh => h' (fun _ hg he => hh ⟨_,hg,he⟩)
    obtain ⟨e,he,hcol⟩ := hs
    have he' := firstEdge hq.2.1 he
      (h.repeatAt hy (hq.2.2.1 a (by simp [verts])) (by grind) (hq.2.2.2 _ he)
        hcol (fun h => hn (pathEnds he _ h))).1
    have hR := spin hl
    have hR' := pathReverse (dcOpen hR).1
    have heq : (a::b::L).Perm ((b::L ++ [a]).reverse) :=
      (List.perm_append_comm (l₁ := [a])).trans (List.reverse_perm _).symm
    have h1 : (b::L ++ [a]).reverse.head? = some a := by rw [List.head?_reverse,List.getLast?_append];rfl
    have h2 : (b::L ++ [a]).reverse.getLast? = some b := by rw [List.getLast?_reverse];rfl
    refine ⟨_,hR',hm.trans heq,h1,?_⟩
    intro f hf hc
    have heq' := repInject h.hr (hR'.2.2.2 _ hf) (hq.2.2.2 _ he) (hc.trans hcol.symm)
    exact endNotAdjacent hR'.2.1 (by rw [List.length_reverse];exact hR.1) h1 h2
      (by rw [betweenSym];exact he') (heq' ▸ hf)

theorem Selective.uniform (hp : cycleOn G S P) (hn : P.length+1 = k)
    (ha : a ∈ P) (hx : adj G x a) (ho : x ∉ P) : ∀ b ∈ P, col c x b = col c x a := by
  obtain ⟨L,hl,hm⟩ := dcRotate hp ha
  cases L with
  | nil => have := hl.1;simp at this
  | cons b L =>
    have hR := spin hl
    let Q := b::L ++ [a]
    have he : P.Perm Q := hm.trans (List.perm_append_comm (l₁ := [a]))
    have hq : cycleOn G S (Q ++ []) := by rw [List.append_nil];exact hR
    have hl' : Q.getLast? = some a := by unfold Q;rw [List.getLast?_append];rfl
    have ho' : x ∉ Q ++ [] := by rw [List.append_nil,←he.mem_iff];exact ho
    have hh := h.spokes Q [] hq (by rw [List.append_nil,←he.length_eq];exact hn) hl' hx ho'
      (by rw [List.append_nil];exact hl') (h.adjFresh (dcOpen hq).1 hx ho') (.inl rfl)
    exact fun z hz => hh.2 z (he.mem_iff.mp hz)

theorem Selective.isolated (hp : cycleOn G S P) (hn : P.length+1 = k)
    (ha : a ∈ P) (hx : adj G x a) : x ∈ P := by
  apply Classical.byContradiction
  intro ho
  have hu := h.uniform hp hn ha hx ho
  have hs := h.inSet (adjSym hx)
  have ht : starred c S x (col c x a) := by
    obtain ⟨e,he,hg⟩ := hx
    obtain ⟨v,hv⟩ := h.mark _ hg
    have hv' := (pairEnds he).2.2 _ (hv _ (h.hi _ hg) rfl)
    obtain ⟨b,hb,hne⟩ := vineOther (L := verts P) (by rw [cardList hp.2.1];have := hp.1;omega) a
    obtain ⟨f,hf⟩ := getEdge (x := x) (y := b) (fun h' => ho (h'.symm ▸ hb))
    have hv'' := (pairEnds hf).2.2 _ (hv _ (edgeEnds hf hs (hp.2.2.1 _ hb))
      (by rw [eqCol c hf,hu _ hb,eqCol c he]))
    have : v = x := by grind
    rwa [←eqCol c he,←this]
  obtain ⟨y,hy,hne⟩ := vineOther (L := pins c S G x)
    (by have := h.many _ hs;have := h.hk;omega) a
  have hd : col c x y ≠ col c x a := by
    obtain ⟨e,he,hg⟩ := hy.1
    obtain ⟨f,hf,hg'⟩ := hx
    intro hh
    have := repInject h.hr hg hg' (by rw [eqCol c he,eqCol c hf,hh])
    have := pairVertices he;have := pairVertices hf;grind
  have hyo : y ∉ P := fun hh => hd (hu _ hh)
  have hys := h.inSet hy.1
  obtain ⟨Q,hq,hm,hh,hf⟩ := h.openFresh hp ha hys hyo
  have hL := hm.length_eq
  have hk := h.hk
  obtain ⟨z,L,rfl⟩ : ∃ z L, Q = L ++ [z] :=
    ⟨_,List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hq.1)⟩
  have hn' : L ≠ [] := by rintro rfl;simp at hL;omega
  have hh' : L.head? = some a := by
    rw [List.head?_append,List.head?_eq_some_head hn'] at hh
    rw [List.head?_eq_some_head hn'];exact hh
  have hl := vinePrefix hq hn'
  have hlast := List.getLast?_eq_some_getLast hn'
  let b := L.getLast hn'
  have hi : inside (verts L) (verts P) := fun _ h' => hm.mem_iff.mpr (List.mem_append_left _ h')
  have hb : b ∈ P := hi _ (List.mem_of_getLast? hlast)
  have hfo : fresh c (pathGraph L) (col c x b) := by
    rw [hu _ hb];exact h.adjFresh hl hx (fun h' => ho (hi _ h'))
  have hr1 := plusRainbow (rainbowSub h.hr hl.2.2.2) hfo
  have hr2 := plusRainbow hr1 (plusFresh (h.adjFresh hl hy.1 (fun h' => ho (hi _ h')))
    (by rw [hu _ hb];exact Ne.symm hd))
  have hbx : x ≠ b := fun h' => ho (h'.symm ▸ hb)
  have hq' := pathSnoc (plusPath (pathRestrict hl) x b) hlast (adjSym (adjPlus _ hbx)) hs
    (fun h' => ho (hi _ h'))
  have hq'' := pathSnoc (plusPath hq' x y) (by simp) (adjPlus _ (adjNe hy.1)) hys
    (by simp;exact ⟨fun h' => hyo (hi _ h'),(adjNe hy.1).symm⟩)
  have hf' : fresh c (pathGraph L) (col c y a) :=
    fun _ h' => hf _ ((linkSplit (P := L) (Q := [z]) (pathRestrict hq).2.2.2).1 _ h')
  have hd' (i) (hi : starred c S x i) : i ≠ col c y a := by
    obtain ⟨e,he⟩ := getEdge (x := y) (y := a) hne
    intro hh
    have := (pairEnds he).2.2 _ (hi _ (edgeEnds he hys (h.inSet hx)) (by rw [eqCol c he,hh]))
    have := adjNe hy.1;have := adjNe hx;grind
  have hf'' := plusFresh (plusFresh hf' (x := x) (y := b) (by rw [hu _ hb];exact hd' _ ht))
    (x := x) (y := y) (hd' _ hy.2)
  obtain ⟨f,hf₁,hf₂⟩ := collide (x := a) (y := y) h.hs hr2 hq'' (by simp [List.head?_append,hh']) (by simp)
    (by simp at hL ⊢;omega) (by omega)
  exact hf'' _ (hq''.2.2.2 _ hf₁) (hf₂.trans (colSym _ _ _))

end
end Papers.arxiv_2612_35802.CycleBound
