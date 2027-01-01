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

public import Papers.arxiv_2612_35802.LongPath

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- §4.1. Ghalavand's directed argument is reproduced here.
   A digraph permits opposite arcs. Loops are explicitly excluded. -/
/-- Directed adjacency relation on m indices. -/
abbrev Digraph (m : Nat) := Fin m → Fin m → Prop
/-- No index has an arc to itself. -/
def loopless (A : Digraph m) := ∀ x, ¬ A x x
/-- Count nonloop arcs whose endpoints both lie in S. -/
def arcs (A : Digraph m) (S : VSet m) :=
  ((List.finRange m).map fun i =>
    card (n := m) (fun j => S i ∧ S j ∧ A i j ∧ i ≠ j)).sum
/-- A nonempty list of distinct vertices linked by forward arcs. -/
def dipath (A : Digraph m) (p : WalkList m) :=
  p ≠ [] ∧ p.Nodup ∧ ∀ i x y, p[i]? = some x → p[i+1]? = some y → A x y
/-- A directed path of maximum vertex order. -/
def dLongest (A : Digraph m) (p : WalkList m) :=
  dipath A p ∧ ∀ q, dipath A q → q.length ≤ p.length
/-- A directed path visiting exactly S with an arc back to its start. -/
def dHamiltonian (A : Digraph m) (S : VSet m) :=
  ∃ p, dipath A p ∧ verts p = S ∧ ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ A y x
/-- Half the spanning matching color budget remaining after reserving the matching edges,
rounded down. -/
def dCap (m : Nat) := (antiRamsey (2*m) (matching m) - m)/2

/-- An indexed and oriented perfect matching in G. -/
def labels (G : Graph (2*m)) (x y : Fin m → Fin (2*m)) :=
  (∀ i, adj G (x i) (y i)) ∧ ((List.finRange m).flatMap fun i => [x i,y i]).Nodup
/-- Join distinct indices if the end of the first matching edge is adjacent to the start of
the next. -/
def linkArcs (G : Graph (2*m)) (x y : Fin m → Fin (2*m)) : Digraph m :=
  fun i j => i ≠ j ∧ adj G (y i) (x j)

variable {A : Digraph m} {p : WalkList m} {G : Graph (2*m)} {c : Coloring (2*m)}

/- Orient the matching one edge at a time. The two ways to orient the
   next edge together count all adjacencies to previously oriented edges.
   Taking the larger count is the conditional-expectation argument. -/
/-- Ordered endpoints of an edge in an oriented matching. -/
abbrev MatchEnds (n : Nat) := Fin n × Fin n

/-- Read both endpoints of the oriented edge in order. -/
def matchPair (p : MatchEnds n) := [p.1,p.2]

/-- The edge as a singleton if it belongs to H, otherwise the empty list. -/
def matchEdge (H : Graph n) (u v : Fin n) : List (Edge n) :=
  if adj H u v then edgeBetween u v else []

/-- Available links between two oriented edges, in both directions. -/
def matchLinks (H : Graph n) (p q : MatchEnds n) :=
  matchEdge H p.2 q.1 ++ matchEdge H q.2 p.1

/-- Collect links between p and the edges in the list. -/
def matchCross (H : Graph n) (p : MatchEnds n) (l : List (MatchEnds n)) :=
  l.flatMap (matchLinks H p)

/-- Count available end-to-start links over all ordered pairs from the list. -/
def matchScore (H : Graph n) (l : List (MatchEnds n)) :=
  (l.map fun p => (l.map fun q => (matchEdge H p.2 q.1).length).sum).sum

theorem matchEdgeLength {H : Graph n} {u v : Fin n} :
    (matchEdge H u v).length = if adj H u v then 1 else 0 := by
  unfold matchEdge
  split
  · rename_i h
    obtain ⟨e,he⟩ := pairExists (adjNe h)
    rw [he];rfl
  rfl

theorem matchEdgeMem {H : Graph n} {u v : Fin n} {e : Edge n} (he : H e)
    (h : (u = e.val.1 ∧ v = e.val.2) ∨ (v = e.val.1 ∧ u = e.val.2)) :
    e ∈ matchEdge H u v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [matchEdge,edgeAdj he,edgeBetween,e.property]
  have hn := Nat.not_lt_of_ge (Nat.le_of_lt e.property)
  simp [matchEdge,adjSym (edgeAdj he),edgeBetween,e.property,hn]

theorem matchLinkMem {H : Graph n} {p q : MatchEnds n} {e : Edge n} (he : H e)
    (ha : (e.val.1 ∈ matchPair p ∧ e.val.2 ∈ matchPair q) ∨
      (e.val.2 ∈ matchPair p ∧ e.val.1 ∈ matchPair q)) :
    e ∈ matchLinks H p q ∨ e ∈ matchLinks H p.swap q := by
  have h := @matchEdgeMem n H
  simp only [matchLinks,List.mem_append,Prod.fst_swap,Prod.snd_swap]
  simp only [matchPair,List.mem_cons,List.not_mem_nil,or_false] at ha
  grind

theorem matchScoreStep (H : Graph n) (p : MatchEnds n) (l : List (MatchEnds n))
    (hp : adj H p.1 p.2) :
    matchScore H (p::l) = matchScore H l + (matchCross H p l).length + 1 := by
  have ha (t : List (MatchEnds n)) :
      (t.map fun q => (matchEdge H p.2 q.1).length).sum +
      (t.map fun q => (matchEdge H q.2 p.1).length +
        (l.map fun z => (matchEdge H q.2 z.1).length).sum).sum =
      (t.map fun q => (l.map fun z => (matchEdge H q.2 z.1).length).sum).sum +
        (matchCross H p t).length := by
    induction t with
    | nil => rfl
    | cons q t ih =>
      unfold matchCross at *
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,matchLinks] at ih ⊢
      omega
  have h1 : (matchEdge H p.2 p.1).length = 1 := by
    rw [matchEdgeLength];simp [adjSym hp]
  unfold matchScore
  simp only [List.map_cons,List.sum_cons,h1]
  have := ha l
  omega

theorem matchOrientList (H : Graph n) (l : List (MatchEnds n))
    (hl : ∀ p ∈ l, adj H p.1 p.2) :
    ∃ t : List (MatchEnds n), t.length = l.length ∧
      (t.flatMap matchPair).Perm (l.flatMap matchPair) ∧ (∀ p ∈ t, adj H p.1 p.2) ∧
      ∃ W : List (Edge n), W.length + t.length ≤ 2 * matchScore H t ∧
        ∀ e, H e → e.val.1 ∈ t.flatMap matchPair → e.val.2 ∈ t.flatMap matchPair → e ∈ W := by
  induction l with
  | nil => exact ⟨[],rfl,.refl _,by simp,[],Nat.le_refl _,by simp⟩
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self ..)
    obtain ⟨t,ht,hperm,ht',W,hW,hcover⟩ := ih fun q h => hl q (List.mem_cons_of_mem _ h)
    let E := matchEdge H p.1 p.2
    let A := matchCross H p t
    let B := matchCross H p.swap t
    have hex : ∃ u : MatchEnds n, adj H u.1 u.2 ∧ (matchPair u).Perm (matchPair p) ∧
        A.length + B.length ≤ 2*(matchCross H u t).length := by
      by_cases h : A.length ≤ B.length
      · exact ⟨p.swap,adjSym hp,.swap _ _ [],by change _ ≤ 2*B.length;omega⟩
      exact ⟨p,hp,.refl _,by change _ ≤ 2*A.length;omega⟩
    obtain ⟨u,hu,hup,hc⟩ := hex
    refine ⟨u::t,by simp [ht],?_,?_,E ++ A ++ B ++ W,?_,?_⟩
    · rw [List.flatMap_cons,List.flatMap_cons]
      exact hup.append hperm
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact hu
      exact ht' v h
    · have hE : E.length = 1 := by unfold E;rw [matchEdgeLength];simp [hp]
      rw [List.length_append,List.length_append,List.length_append,List.length_cons,
        matchScoreStep H u t hu]
      omega
    intro e he ha hb
    simp only [List.flatMap_cons,List.mem_append,hup.mem_iff] at ha hb
    simp only [List.mem_append]
    have aux (h : (e.val.1 ∈ matchPair p ∧ e.val.2 ∈ t.flatMap matchPair) ∨
        (e.val.2 ∈ matchPair p ∧ e.val.1 ∈ t.flatMap matchPair)) : e ∈ A ∨ e ∈ B := by
      have hq : ∃ q ∈ t, (e.val.1 ∈ matchPair p ∧ e.val.2 ∈ matchPair q) ∨
          (e.val.2 ∈ matchPair p ∧ e.val.1 ∈ matchPair q) := by
        rcases h with ⟨hi,hj⟩|⟨hi,hj⟩
        · obtain ⟨q,hq,hj'⟩ := List.mem_flatMap.mp hj
          exact ⟨q,hq,Or.inl ⟨hi,hj'⟩⟩
        obtain ⟨q,hq,hj'⟩ := List.mem_flatMap.mp hj
        exact ⟨q,hq,Or.inr ⟨hi,hj'⟩⟩
      obtain ⟨q,hq,hq'⟩ := hq
      exact (matchLinkMem he hq').imp (fun h' => List.mem_flatMap.mpr ⟨q,hq,h'⟩)
        (fun h' => List.mem_flatMap.mpr ⟨q,hq,h'⟩)
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · refine Or.inl (Or.inl (Or.inl (matchEdgeMem he ?_)))
      have := e.property
      simp [matchPair] at ha hb
      grind
    · exact Or.inl ((aux (Or.inl ⟨ha,hb⟩)).imp_left Or.inr)
    · exact Or.inl ((aux (Or.inr ⟨hb,ha⟩)).imp_left Or.inr)
    exact Or.inr (hcover _ he ha hb)

theorem matchScoreBound (H : Graph (2*m)) (f : Fin m → MatchEnds (2*m)) :
    matchScore H ((List.finRange m).map f) ≤
      m + arcs (linkArcs H (fun i => (f i).1) (fun i => (f i).2)) (allV m) := by
  let A := linkArcs H (fun i => (f i).1) (fun i => (f i).2)
  let s := fun i j => (matchEdge H (f i).2 (f j).1).length
  let R := fun i j => allV m i ∧ allV m j ∧ A i j ∧ i ≠ j
  let d : VSet m → Fin m → Bool := fun S v => decide (S v)
  have row (i : Fin m) (l : WalkList m) (hl : l.Nodup) :
      (l.map (s i)).sum ≤ (if i ∈ l then 1 else 0) +
        (l.filter (d (R i))).length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hne,hl'⟩ := List.nodup_cons.mp hl
      have h := ih hl'
      rw [List.map_cons,List.sum_cons,List.filter_cons]
      by_cases he : i = j
      · subst j
        have hR : ¬R i i := fun h => h.2.2.2 rfl
        have hle : s i i ≤ 1 := by unfold s; rw [matchEdgeLength]; split <;> omega
        simp [d,hne,hR] at h ⊢
        omega
      have hR : R i j ↔ adj H (f i).2 (f j).1 :=
        ⟨fun h => h.2.2.1.2,fun h => ⟨trivial,trivial,⟨he,h⟩,he⟩⟩
      by_cases h' : adj H (f i).2 (f j).1
      · have hb : s i j = 1 := by unfold s;rw [matchEdgeLength];simp [h']
        simp [d,he,hb,hR,h'] at h ⊢;omega
      have hb : s i j = 0 := by unfold s;rw [matchEdgeLength];simp [h']
      simpa [d,he,hb,hR,h'] using h
  have total (l : WalkList m) :
      (l.map fun i => ((List.finRange m).map (s i)).sum).sum ≤
        l.length + (l.map fun i => card (R i)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h := row i _ (List.nodup_finRange m)
      simp only [List.mem_finRange,↓reduceIte] at h
      have hrow : ((List.finRange m).map (s i)).sum ≤ 1 + card (R i) := h
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have ht := total (List.finRange m)
  rw [List.length_finRange] at ht
  unfold matchScore
  simp only [List.map_map,Function.comp_def]
  exact ht

theorem listOfMatching (H : Graph n) (ps : List (WalkList n))
    (hl : ps.map List.length = matching m) (hd : ps.flatten.Nodup)
    (he : subgraph (onEdges (ps.flatMap pathEdges)) H) :
    ∃ l : List (MatchEnds n), l.length = m ∧ (l.flatMap matchPair).Nodup ∧
      ∀ p ∈ l, adj H p.1 p.2 := by
  have aux (qs : List (WalkList n)) (hq : ∀ q ∈ qs, q.length = 2)
      (hnd : qs.flatten.Nodup) (hh : subgraph (onEdges (qs.flatMap pathEdges)) H) :
      ∃ l : List (MatchEnds n), l.length = qs.length ∧ l.flatMap matchPair = qs.flatten ∧
        ∀ p ∈ l, adj H p.1 p.2 := by
    induction qs with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons q qs ih =>
      have ht := hq q (List.mem_cons_self ..)
      have hx : ∃ a b, q = [a,b] := by
        match q with
        | [] | [_] | _::_::_::_ => simp at ht
        | [a,b] => exact ⟨a,b,rfl⟩
      obtain ⟨a,b,rfl⟩ := hx
      rw [List.flatten_cons,List.nodup_append] at hnd
      have hn : a ≠ b := by simpa using hnd.1
      obtain ⟨e,he'⟩ := pairExists hn
      have hpair : adj H a b :=
        ⟨e,by simp [he'],hh e (by simp [onEdges,pathEdges,he'])⟩
      obtain ⟨l,hl',heq,hp⟩ := ih (fun p h => hq _ (List.mem_cons_of_mem _ h))
        hnd.2.1 (by
          intro e he
          apply hh
          rw [onEdges,List.flatMap_cons,List.mem_append]
          exact Or.inr he)
      refine ⟨(a,b)::l,by simp [hl'],by simp [matchPair] at heq ⊢;exact heq,?_⟩
      intro p hm
      rcases List.mem_cons.mp hm with rfl|h
      · exact hpair
      exact hp _ h
  have hlen : ps.length = m := by
    have := congrArg List.length hl
    simpa [matching] using this
  have h2 : ∀ q ∈ ps, q.length = 2 :=
    List.map_eq_replicate_iff.mp (by rw [hlen];exact hl)
  obtain ⟨l,heq,hps,hp⟩ := aux ps h2 hd he
  exact ⟨l,heq.trans hlen,hps.symm ▸ hd,hp⟩

theorem orientMatching (hm : 3 ≤ m) (hg : copyIn G (matching m)) :
    ∃ x y, labels G x y ∧ size G ≤ m + 2*arcs (linkArcs G x y) (allV m) := by
  have _ := hm
  obtain ⟨ps,⟨hl,hd⟩,he⟩ := hg
  obtain ⟨l,hlen,hnd,hp⟩ := listOfMatching G ps hl hd he
  obtain ⟨t,ht,perm,ha,W,hW,hcover⟩ := matchOrientList G l hp
  have htl := ht.trans hlen
  have hd' := perm.symm.nodup hnd
  have hlen' (q : List (MatchEnds (2*m))) : (q.flatMap matchPair).length = 2*q.length := by
    induction q with
    | nil => rfl
    | cons p q ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + _ = 2*(q.length+1)
      omega
  have hfull : ∀ v : Fin (2*m), v ∈ t.flatMap matchPair := by
    intro v
    apply Classical.byContradiction
    intro hn
    have := lenSubset (List.nodup_cons.mpr ⟨hn,hd'⟩) (r := List.finRange (2*m))
      (fun _ _ => List.mem_finRange _)
    rw [List.length_cons,hlen' t,List.length_finRange] at this
    omega
  have hsize : size G ≤ W.length := lenSubset (edgeListNodup _) (r := W)
    fun e h => hcover e ((memEdges _).mp h) (hfull _) (hfull _)
  let f : Fin m → MatchEnds (2*m) := fun i => t[i.val]'(by omega)
  have eq : (List.finRange m).map f = t := by
    apply List.ext_getElem (by simp [htl])
    intro i hi hi'
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  have hn' : ((List.finRange m).map f).flatMap matchPair |>.Nodup := eq.symm ▸ hd'
  rw [List.flatMap_map] at hn'
  refine ⟨fun i => (f i).1,fun i => (f i).2,⟨fun i => ha (f i) (List.getElem_mem _),hn'⟩,?_⟩
  have hb := matchScoreBound G f
  rw [eq] at hb
  omega

theorem arcFormula (hm : 3 ≤ m) :
    (max (K m+1) (L m (2*m)) - m)/2 = if m = 3 then 1 else if m = 4 then 5 else if m = 5 then 10 else (m-2)^2 := by
  rw [matchingBranches hm]
  by_cases h : m ≤ 6
  · have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  simp only [h,show m ≠ 3 by omega,show m ≠ 4 by omega,show m ≠ 5 by omega,↓reduceIte]
  unfold K
  have he := twiceChoose (2*m-3)
  let t := m-2
  have h1 : 2*m-3 = 2*t+1 := by omega
  rw [h1] at he ⊢
  have h2 : chooseTwo (2*t+1) = 2*t*t+t := by grind
  rw [h2,show m-2 = t from rfl,Nat.pow_two,Nat.mul_assoc]
  have : m = t+2 := by omega
  omega

theorem arcThreshold (hm : 3 ≤ m) :
    dCap m = if m = 3 then 1 else if m = 4 then 5 else if m = 5 then 10 else (m-2)^2 := by
  unfold dCap
  rw [matchingSpanning hm,arcFormula hm]

theorem shortArcProduct {s t a : Nat} (hm : 4 ≤ m) (h : s+t ≤ m)
    (ha : a + s + t ≤ s*t + m) : 4*a ≤ m^2 := by
  have hst : 4*(s*t) ≤ (s+t)*(s+t) := by
    by_cases hle : s ≤ t
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
      have : (s+(s+d))*(s+(s+d)) = 4*(s*(s+d)) + d*d := by grind
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
    have : (t+d+t)*(t+d+t) = 4*((t+d)*t) + d*d := by grind
    omega
  have hmul := Nat.mul_le_mul_right (m-(s+t)) (show 4 ≤ m+(s+t) by omega)
  have he : m*m = (s+t)*(s+t) + (m+(s+t))*(m-(s+t)) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd,Nat.add_sub_cancel_left]
    grind
  rw [Nat.pow_two]
  omega

theorem shortDirected (hl : loopless A) (hp : dLongest A p) (hy : p.length ≤ 2)
    (hm : 3 ≤ m) (hr : p.length ≤ m-2) :
    (p.length = 1 → arcs A (allV m) = 0) ∧ 4*arcs A (allV m) ≤ m^2 := by
  have hne (i j : Fin m) (h : A i j) : i ≠ j := fun e => hl j (e ▸ h)
  have hzero (hs : p.length = 1) : arcs A (allV m) = 0 := by
    have hnone : ∀ i j, ¬ A i j := by
      intro i j h
      have hq : dipath A [i,j] := by
        refine ⟨by simp,by simp [hne i j h],?_⟩
        intro k u v ha hb
        cases k with
        | zero => simp at ha hb;subst u v;exact h
        | succ _ => simp at hb
      have ht := hp.2 _ hq
      simp [hs] at ht
    have hz (q : WalkList m) : (q.map (fun i =>
        card (n := m) (fun j => allV m i ∧ allV m j ∧ A i j ∧ i ≠ j))).sum = 0 := by
      induction q with
      | nil => rfl
      | cons i t ih =>
        rw [List.map_cons,List.sum_cons,ih,Nat.add_zero]
        simp [card,hnone]
    exact hz (List.finRange m)
  refine ⟨hzero,?_⟩
  by_cases h1 : p.length = 1
  · rw [hzero h1];simp
  have hpos := List.length_pos_iff.mpr hp.1.1
  have h4 : 4 ≤ m := by omega
  have hback : ∀ i j k, A i j → A j k → i = k := by
    intro i j k hij hjk
    apply Classical.byContradiction
    intro hik
    have hq : dipath A [i,j,k] := by
      refine ⟨by simp,by simp [hne i j hij,hne j k hjk,hik],?_⟩
      intro l u v ha hb
      match l with
      | 0 => simp at ha hb;subst u v;exact hij
      | 1 => simp at ha hb;subst u v;exact hjk
      | _+2 => simp at hb
    have ht := hp.2 _ hq
    simp only [List.length_cons,List.length_nil] at ht
    omega
  -- Sources, sinks, and vertices on opposite pairs. The latter send just one arc each.
  let T : VSet m := fun i => ∀ j, ¬ A i j
  let S : VSet m := fun i => ¬ T i ∧ ∀ j, ¬ A j i
  let N (i : Fin m) : VSet m := fun j => allV m i ∧ allV m j ∧ A i j ∧ i ≠ j
  have hst : apart S T := fun _ h => h.1
  have hbound (q : WalkList m) :
      (q.map (fun i => card (N i))).sum + hits S q + hits T q ≤
      hits S q * card T + q.length := by
    induction q with
    | nil => simp [hits]
    | cons i q ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have hcnt (B : VSet m) : hits B (i::q) = hits B q + (if B i then 1 else 0) := by
        by_cases h : B i <;> simp [hits,h]
      rw [hcnt,hcnt]
      by_cases ht : T i
      · have hs : ¬ S i := fun h => hst i h ht
        have he : card (N i) = 0 := by simp [card,N,show ∀ j, ¬ A i j from ht]
        simp only [hs,ht,↓reduceIte,he,Nat.add_zero];omega
      by_cases hs : S i
      · have he : card (N i) ≤ card T := by
          apply cardMono
          intro j hj k hk
          have eq := hback i j k hj.2.2.1 hk
          exact hs.2 j (eq ▸ hk)
        simp only [hs,ht,↓reduceIte,Nat.add_zero,Nat.succ_mul]
        omega
      have hh : ∃ j, A j i := by
        apply Classical.byContradiction
        intro h
        exact hs ⟨ht,fun j hj => h ⟨j,hj⟩⟩
      obtain ⟨j,hj⟩ := hh
      have he : card (N i) ≤ 1 :=
        lenSubset (distinctVertices (N i)) (r := [j]) fun k hk =>
          List.mem_singleton.mpr (hback j i k hj (vertexMem.mp hk).2.2.1).symm
      simp only [hs,ht,↓reduceIte,Nat.add_zero];omega
  have hc := disjointCard hst (B := allV m) (fun _ _ => trivial) (fun _ _ => trivial)
  rw [cardAll] at hc
  apply shortArcProduct h4 hc
  have hb := hbound (List.finRange m)
  rw [List.length_finRange] at hb
  exact hb

/-- Consecutive arcs, without the simplicity and nonempty conditions of a directed path. -/
def dLinks (A : Digraph m) (q : WalkList m) :=
  ∀ i x y, q[i]? = some x → q[i+1]? = some y → A x y

theorem dLinksSplit {q t : WalkList m} (h : dLinks A (q ++ t)) :
    dLinks A q ∧ dLinks A t := by
  constructor
  · intro i x y hx hy
    have := (List.getElem?_eq_some_iff.mp hy).choose
    exact h i x y (by rw [List.getElem?_append_left (by omega),hx])
      (by rw [List.getElem?_append_left (by omega),hy])
  intro i x y hx hy
  exact h (q.length+i) x y (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hx])
    (by rw [List.getElem?_append_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,hy])

theorem dLinksJoin {q t : WalkList m} {x y : Fin m} (h : dLinks A q) (g : dLinks A t)
    (hx : q.getLast? = some x) (hy : t.head? = some y) (ha : A x y) : dLinks A (q ++ t) := by
  intro i u v hu hv
  by_cases he : i+1 < q.length
  · rw [List.getElem?_append_left (by omega)] at hu hv
    exact h _ _ _ hu hv
  by_cases he' : i < q.length
  · rw [List.getElem?_append_left he'] at hu
    rw [List.getElem?_append_right (by omega),show i+1-q.length = 0 by omega] at hv
    rw [List.getLast?_eq_getElem?,show q.length-1 = i by omega,hu] at hx
    rw [List.head?_eq_getElem?,hv] at hy
    simp at hx hy;subst u v;exact ha
  rw [List.getElem?_append_right (by omega)] at hu hv
  rw [show i+1-q.length=i-q.length+1 by omega] at hv
  exact g _ _ _ hu hv

theorem dLinksOne (A : Digraph m) (x : Fin m) : dLinks A [x] := by
  intro i u v hu hv
  simp at hv

theorem dNoEnds {x y z : Fin m} (hp : dLongest A p) (hx : p.head? = some x)
    (hy : p.getLast? = some y) (hz : z ∉ p) : ¬ A z x ∧ ¬ A y z := by
  constructor
  · intro h
    have hc := dLinksJoin (dLinksOne A z) (q := [z]) (t := p) hp.1.2.2 rfl hx h
    have := hp.2 (z::p) ⟨by simp,List.nodup_cons.mpr ⟨hz,hp.1.2.1⟩,hc⟩
    simp at this;omega
  intro h
  have hc := dLinksJoin (q := p) hp.1.2.2 (dLinksOne A z) hy rfl h
  have hd : (p ++ [z]).Nodup := List.nodup_append.mpr ⟨hp.1.2.1,by simp,by simp;grind⟩
  have := hp.2 _ ⟨by simp,hd,hc⟩
  simp at this;omega

theorem dRotate {q t : WalkList m} {x y : Fin m} (hp : dLongest A (q ++ t))
    (hx : (q ++ t).head? = some x) (hy : (q ++ t).getLast? = some y) (ha : A y x) :
    dLongest A (t ++ q) := by
  by_cases hq : q = []
  · simpa [hq] using hp
  by_cases ht : t = []
  · simpa [ht] using hp
  have hx' : q.head? = some x := by cases q <;> first | contradiction | exact hx
  have hy' : t.getLast? = some y := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast ht] at hy
    rw [List.getLast?_eq_some_getLast ht];exact hy
  have hh := dLinksSplit (A := A) (q := q) (t := t) hp.1.2.2
  refine ⟨⟨by simp [hq],List.perm_append_comm.nodup hp.1.2.1,
    dLinksJoin hh.2 hh.1 hy' hx' ha⟩,?_⟩
  intro r hr
  have := hp.2 r hr
  rw [List.length_append] at this ⊢;omega

theorem dCycleApart (hp : dLongest A p) (hc : dHamiltonian A (verts p)) :
    ∀ i j, i ∈ p → j ∉ p → ¬ A i j ∧ ¬ A j i := by
  obtain ⟨q,hq,hv,x,y,hx,hy,ha⟩ := hc
  have he : q.length = p.length := by rw [← cardList hq.2.1,hv,cardList hp.1.2.1]
  have hr : dLongest A q := ⟨hq,fun r h => he.symm ▸ hp.2 r h⟩
  intro i j hi hj
  have hin : i ∈ q := show verts q i from hv.symm ▸ hi
  have hout : j ∉ q := fun h => hj (show verts p j from hv ▸ h)
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hin
  constructor
  · rw [show u ++ i::v = (u ++ [i]) ++ v by simp] at hr hx hy
    have h := dRotate hr hx hy ha
    have hz : j ∉ v ++ (u ++ [i]) := by simp at hout ⊢;grind
    exact (dNoEnds h (List.head?_eq_some_head h.1.1) (y := i) (by simp) hz).2
  have h := dRotate hr hx hy ha
  have hz : j ∉ (i::v) ++ u := by simp at hout ⊢;grind
  exact (dNoEnds h (x := i) rfl (List.getLast?_eq_some_getLast h.1.1) hz).1

/-- Number of arcs from the first list to the second, counting list multiplicities. -/
def digCount (A : Digraph m) (q t : WalkList m) :=
  (q.map (fun x => hits (A x) t)).sum

theorem digPerm {q t q' t' : WalkList m} (A : Digraph m) (hq : q.Perm q') (ht : t.Perm t') :
    digCount A q t = digCount A q' t' := by
  have h : ∀ x, hits (A x) t = hits (A x) t' :=
    fun x => (ht.filter (fun y => decide (A x y))).length_eq
  unfold digCount
  simp only [h]
  exact (hq.map _).sum_nat

theorem digAppend (A : Digraph m) (q t r : WalkList m) :
    digCount A (q ++ t) r = digCount A q r + digCount A t r ∧
    digCount A r (q ++ t) = digCount A r q + digCount A r t := by
  constructor
  · simp [digCount]
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [digCount,List.map_cons,List.sum_cons,hitsAppend] at ih ⊢
    omega

theorem digArcs (hl : loopless A) (hd : p.Nodup) : arcs A (verts p) = digCount A p p := by
  let N := fun i => fun j => verts p i ∧ verts p j ∧ A i j ∧ i ≠ j
  have h (q : WalkList m) : (q.map (fun i => card (N i))).sum =
      digCount A (q.filter (fun x => decide (verts p x))) p := by
    induction q with
    | nil => rfl
    | cons i q ih =>
      by_cases hi : verts p i
      · have he : card (N i) = hits (A i) p := by
          apply lenAgree (distinctVertices (N i)) (hd.sublist List.filter_sublist)
          intro j
          rw [vertexMem,List.mem_filter]
          simp only [N,hi,true_and,decide_eq_true_eq]
          exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun eq => hl i (eq ▸ h.2)⟩⟩
        simp only [digCount,List.map_cons,List.sum_cons,List.filter_cons,hi,
          decide_true,↓reduceIte,he] at ih ⊢
        rw [ih]
      have he : card (N i) = 0 := by simp [N,card,hi]
      simp only [digCount,List.map_cons,List.sum_cons,List.filter_cons,hi,
        decide_false,Bool.false_eq_true,↓reduceIte,he,Nat.zero_add] at ih ⊢
      exact ih
  have hv : (vertices (verts p)).Perm p :=
    (List.perm_ext_iff_of_nodup (distinctVertices _) hd).mpr fun _ => vertexMem
  exact (h (List.finRange m)).trans (digPerm A hv (List.Perm.refl _))

theorem dHitsBound (S : VSet m) (q : WalkList m) : hits S q ≤ q.length :=
  List.length_filter_le _ _

theorem dHitsMiss {S : VSet m} {x : Fin m} (hd : p.Nodup) (hx : x ∈ p) (hn : ¬ S x) :
    hits S p < p.length := by
  refine lenSubset (l := x :: p.filter fun i => decide (S i)) (r := p)
    (List.nodup_cons.mpr ⟨?_,hd.sublist List.filter_sublist⟩) ?_
  · intro h;exact hn (of_decide_eq_true (List.mem_filter.mp h).2)
  intro v hv; exact (List.mem_cons.mp hv).elim (fun eq => eq ▸ hx) (fun h => (List.mem_filter.mp h).1)

theorem digMax (hl : loopless A) (hd : p.Nodup) :
    digCount A p p ≤ p.length*(p.length-1) := by
  have h (q : WalkList m) (hs : ∀ v ∈ q, v ∈ p) :
      digCount A q p ≤ q.length*(p.length-1) := by
    induction q with
    | nil => simp [digCount]
    | cons x t ih =>
      have hi := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
      have hx := hs x (by simp)
      have hlt := dHitsMiss (S := A x) hd hx (hl x)
      simp only [digCount,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at hi ⊢
      omega
  exact h p (fun _ h => h)

theorem digPartition (hl : loopless A) (hd : p.Nodup) :
    ∃ q : WalkList m, q.Nodup ∧ q.length+p.length=m ∧ (∀ x ∈ q, x ∉ p) ∧
      arcs A (allV m) =
        digCount A p p + digCount A p q + (digCount A q p + digCount A q q) := by
  let q := vertices (outside (verts p))
  have hq : q.Nodup := distinctVertices _
  have hs : ∀ i ∈ q, i ∉ p := fun _ h => vertexMem.mp h
  have hperm : (p ++ q).Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange m)).mpr
    · intro i
      simp [q,verts,outside];exact Classical.em _
    apply List.nodup_append.mpr
    refine ⟨hd,hq,?_⟩
    rintro i hi j hj rfl;exact hs i hj hi
  have he := hperm.length_eq
  rw [List.length_append,List.length_finRange] at he
  refine ⟨q,hq,by omega,hs,?_⟩
  have hv : allV m = verts (p++q) :=
    funext fun i => propext ⟨fun _ => hperm.mem_iff.mpr (List.mem_finRange i),fun _ => trivial⟩
  rw [hv,digArcs hl (hperm.symm.nodup (List.nodup_finRange m)),
    (digAppend A p q _).1,(digAppend A p q _).2,(digAppend A p q _).2]

theorem digNone {q : WalkList m} (h : ∀ x ∈ p, ∀ y ∈ q, ¬ A x y) : digCount A p q = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hn : hits (A x) q = 0 := by
      unfold hits
      rw [List.filter_eq_nil_iff.mpr (by intro y hy; simp [h x (by simp) y hy])]
      rfl
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp [digCount] at ht
    simp [digCount,hn,ht]

theorem digCons (A : Digraph m) (x : Fin m) (q t : WalkList m) :
    digCount A (x::q) t = hits (A x) t + digCount A q t ∧
    digCount A q (x::t) = hits (fun i => A i x) q + digCount A q t := by
  refine ⟨by simp [digCount],?_⟩
  induction q with
  | nil => rfl
  | cons j q ih =>
    by_cases ha : A j x <;>
      simp [digCount,hits,ha] at ih ⊢ <;> omega

theorem digHead (hl : loopless A) (x : Fin m) (q : WalkList m) :
    digCount A (x::q) (x::q) =
    hits (A x) q + hits (fun i => A i x) q + digCount A q q := by
  rw [(digCons A x q _).1,(digCons A x q q).2]
  simp [hits,hl x,Nat.add_assoc]

theorem dInsertInternal {x : Fin m} (hp : dipath A p) (hx : x ∉ p)
    (ht : p.length ≤ hits (A x) p.tail + hits (fun i => A i x) p.dropLast) :
    ∃ q, dipath A q ∧ q.Perm (x::p) ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? := by
  obtain ⟨u,v,i,j,rfl,hi,hj,ha,hb⟩ := jointIndex _ _ p ht hp.1
  have he : (u ++ x::v).Perm (x::(u++v)) := List.perm_middle
  have hh := dLinksSplit (A := A) (q := u) (t := v) hp.2.2
  have hg := dLinksJoin (dLinksOne A x) hh.2 rfl hj hb
  have hd := he.symm.nodup (List.nodup_cons.mpr ⟨hx,hp.2.1⟩)
  refine ⟨_,⟨by simp,hd,dLinksJoin hh.1 (t := x::v) hg hi rfl ha⟩,he,?_,?_⟩
  · cases u with
    | nil => simp at hi
    | cons _ _ => rfl
  cases v with
  | nil => simp at hj
  | cons _ _ => simp [List.getLast?_append]

theorem dDelimit {x a b : Fin m} (A : Digraph m) (ha : p.head? = some a)
    (hb : p.getLast? = some b) :
    hits (A x) p = hits (A x) p.tail + (if A x a then 1 else 0) ∧
    hits (fun i => A i x) p = hits (fun i => A i x) p.dropLast + (if A b x then 1 else 0) := by
  constructor
  · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp ha
    by_cases h : A x a <;> simp [hits,h]
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hb
  by_cases h : A b x <;> simp [hits,h]

theorem dCrossSingle {x : Fin m} (hp : dLongest A p) (hx : x ∉ p) :
    hits (A x) p + hits (fun i => A i x) p ≤ p.length-1 := by
  have ha := List.head?_eq_some_head hp.1.1
  have hb := List.getLast?_eq_some_getLast hp.1.1
  obtain ⟨h1,h2⟩ := dNoEnds hp ha hb hx
  obtain ⟨h3,h4⟩ := dDelimit (x := x) A ha hb
  simp only [h1,h2,↓reduceIte] at h3 h4
  apply Classical.byContradiction
  intro hn
  obtain ⟨q,hq,he,_⟩ := dInsertInternal hp.1 hx (by omega)
  have := hp.2 _ hq
  have h := he.length_eq
  rw [List.length_cons] at h
  omega

theorem dCrossSum {q : WalkList m} (hp : dLongest A p) (hs : ∀ x ∈ q, x ∉ p) :
    digCount A q p + digCount A p q ≤ q.length*(p.length-1) := by
  induction q with
  | nil => rw [digNone (A := A) (p := []) (by simp),digNone (A := A) (q := []) (by simp)];simp
  | cons x q ih =>
    rw [(digCons A x q p).1,(digCons A x p q).2,List.length_cons,Nat.succ_mul]
    have := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    have := dCrossSingle hp (hs x (by simp))
    omega

theorem dPermVerts {q : WalkList m} (he : p.Perm q) : verts p = verts q :=
  funext fun _ => propext he.mem_iff

theorem dCycleSingle {x : Fin m} (hd : p.Nodup) (hc : dHamiltonian A (verts p))
    (hx : x ∉ p) (hn : ¬ dHamiltonian A (verts (x::p))) :
    hits (A x) p + hits (fun i => A i x) p ≤ p.length := by
  obtain ⟨q,hq,hv,a,b,ha,hb,hab⟩ := hc
  have he := (List.perm_ext_iff_of_nodup hq.2.1 hd).mpr
    (show ∀ i, i ∈ q ↔ i ∈ p from fun i => by change verts q i ↔ verts p i;rw [hv])
  have he' := List.Perm.cons x he
  rw [← dPermVerts he'] at hn
  have hx' : x ∉ q := fun h => hx (he.mem_iff.mp h)
  have hh : ¬ (A x a ∧ A b x) := by
    rintro ⟨h1,h2⟩
    have hg := dLinksJoin (dLinksOne A x) (t := q) hq.2.2 rfl ha h1
    have hlast : (x::q).getLast? = some b := by
      cases q with
      | nil => simp at hb
      | cons _ _ => exact hb
    exact hn ⟨x::q,⟨by simp,List.nodup_cons.mpr ⟨hx',hq.2.1⟩,hg⟩,rfl,x,b,rfl,hlast,h2⟩
  have hperm (S : VSet m) : hits S p = hits S q :=
    (he.symm.filter (fun i => decide (S i))).length_eq
  rw [hperm,hperm (fun i => A i x),← he.length_eq]
  obtain ⟨h3,h4⟩ := dDelimit (x := x) A ha hb
  apply Classical.byContradiction
  intro hm
  obtain ⟨t,ht,hperm',h1,h2⟩ := dInsertInternal hq hx' (by
    by_cases hh' : A x a
    · have : ¬ A b x := fun h => hh ⟨hh',h⟩
      simp only [hh',this,↓reduceIte] at h3 h4;omega
    simp only [hh',↓reduceIte] at h3;split at h4 <;> omega)
  exact hn ⟨t,ht,dPermVerts hperm',a,b,h1.trans ha,h2.trans hb,hab⟩

theorem dCompleteCycle (hd : p.Nodup) (hs : 2 ≤ p.length)
    (ha : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → A i j) : dHamiltonian A (verts p) := by
  have hn : p ≠ [] := by intro h;rw [h] at hs;simp at hs
  have hlink (i j : Nat) (x y : Fin m) (hx : p[i]? = some x) (hy : p[j]? = some y)
      (hne : i ≠ j) : A x y := by
    refine ha x (List.mem_iff_getElem?.mpr ⟨_,hx⟩) y (List.mem_iff_getElem?.mpr ⟨_,hy⟩) ?_
    intro h;subst y;exact hne (indexUnique hd hx hy)
  have hh := List.head?_eq_some_head hn
  have hl := List.getLast?_eq_some_getLast hn
  refine ⟨p,⟨hn,hd,fun _ _ _ h h' => hlink _ _ _ _ h h' (by omega)⟩,rfl,_,_,hh,hl,?_⟩
  rw [List.head?_eq_getElem?] at hh
  rw [List.getLast?_eq_getElem?] at hl
  exact hlink _ _ _ _ hl hh (by omega)

/-- Delete the tail of a missing arc. If the remainder is Hamiltonian, count
    insertion sites on its cycle. Otherwise apply the smaller-order bound. -/
theorem dMissingBound (hl : loopless A) (hd : p.Nodup) (hn : ¬ dHamiltonian A (verts p)) :
    digCount A p p ≤ (p.length-1)^2 := by
  suffices ∀ k, ∀ q : WalkList m, q.length = k → q.Nodup → ¬ dHamiltonian A (verts q) →
      digCount A q q ≤ (k-1)^2 from this _ _ rfl hd hn
  intro k
  induction k with
  | zero =>
    intro q h hq _
    have ht := digMax hl hq
    rw [h] at ht
    exact ht
  | succ k ih =>
    intro q h hq hf
    by_cases hk : k = 0
    · subst k
      have ht := digMax hl hq
      rw [h] at ht
      exact ht
    have hex : ∃ i ∈ q, ∃ j ∈ q, i ≠ j ∧ ¬ A i j := by
      apply Classical.byContradiction
      intro hno
      apply hf
      apply dCompleteCycle hq (by omega)
      intro i hi j hj hij
      exact Classical.byContradiction (fun h => hno ⟨i,hi,j,hj,hij,h⟩)
    obtain ⟨i,hi,j,hj,hij,hno⟩ := hex
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hi
    let r := u ++ v
    have he : (u ++ i::v).Perm (i::r) := List.perm_middle
    have hd' := List.nodup_cons.mp (he.nodup hq)
    have hj' := (List.mem_cons.mp (he.mem_iff.mp hj)).resolve_left (Ne.symm hij)
    have hlen := he.length_eq
    rw [List.length_cons] at hlen
    have hr : r.length = k := by omega
    rw [dPermVerts he] at hf
    rw [digPerm A he he,digHead hl,Nat.add_sub_cancel,Nat.pow_two]
    by_cases hc : dHamiltonian A (verts r)
    · have hi' := dCycleSingle hd'.2 hc hd'.1 hf
      have ht := digMax hl hd'.2
      rw [hr] at ht hi'
      rw [show k*k = k*(k-1)+k by rw [← Nat.mul_succ];congr 1;omega]
      omega
    have hlow := dHitsMiss (S := A i) hd'.2 hj' hno
    have hup := dHitsBound (fun j => A j i) r
    have ht := ih r hr hd'.2 hc
    rw [hr] at hlow hup
    rw [Nat.pow_two] at ht
    have heq : k*k = (k-1)*(k-1)+(k-1)+k := by
      cases k with
      | zero => contradiction
      | succ n => simp only [Nat.add_sub_cancel];grind
    omega

theorem directedCycleCase (hl : loopless A) (hp : dLongest A p) (hy : 3 ≤ p.length)
    (hr : p.length ≤ m-2) (hc : dHamiltonian A (verts p)) :
    arcs A (allV m) ≤ (m-2)^2 := by
  obtain ⟨q,hq,he,hs,h⟩ := digPartition hl hp.1.2.1
  have ha := dCycleApart hp hc
  have h1 : digCount A p q = 0 := digNone (fun i hi j hj => (ha i j hi (hs _ hj)).1)
  have h2 : digCount A q p = 0 := digNone (fun j hj i hi => (ha i j hi (hs _ hj)).2)
  rw [h,h1,h2]
  have hu := digMax hl hp.1.2.1
  have hv := digMax hl hq
  let a := p.length-3
  let b := q.length-2
  have h3 : p.length = a+3 := by omega
  have h4 : q.length = b+2 := by omega
  have h5 : m-2 = a+b+3 := by omega
  rw [h3,show a+3-1 = a+2 by omega] at hu
  rw [h4,show b+2-1 = b+1 by omega] at hv
  rw [h5,Nat.pow_two]
  have hadd : (a+b+3)*(a+b+3) =
      (a+3)*(a+2) + (b+2)*(b+1) + (2*a*b+a+3*b+1) := by grind
  omega

theorem directedOpenCase (hl : loopless A) (hp : dLongest A p) (hy : 3 ≤ p.length)
    (hr : p.length ≤ m-2) (hc : ¬ dHamiltonian A (verts p)) :
    arcs A (verts p) ≤ (p.length-1)^2 ∧
      arcs A (allV m) + (p.length-2)*(m-p.length-2) ≤ (m-2)^2+1 := by
  have hu := dMissingBound hl hp.1.2.1 hc
  refine ⟨by rw [digArcs hl hp.1.2.1];exact hu,?_⟩
  obtain ⟨q,hq,he,hs,h⟩ := digPartition hl hp.1.2.1
  have hv := digMax hl hq
  have hw := dCrossSum hp hs
  let a := p.length-2
  let b := m-p.length-2
  have h1 : p.length-1 = a+1 := by omega
  have h2 : q.length = b+2 := by omega
  rw [h1,Nat.pow_two] at hu
  rw [h2,show b+2-1 = b+1 by omega] at hv
  rw [h1,h2] at hw
  rw [show m-2 = a+b+2 by omega,Nat.pow_two]
  have heq : (a+b+2)*(a+b+2)+1 =
      (a+1)*(a+1) + (b+2)*(a+1) + (b+2)*(b+1) + a*b := by grind
  change arcs A (allV m) + a*b ≤ _
  omega

theorem dLowIncident (hs : 4 ≤ p.length)
    (he : digCount A p p = (p.length-1)^2) :
    ∃ x ∈ p, hits (A x) p + hits (fun i => A i x) p < 2*p.length-3 := by
  apply Classical.byContradiction
  intro hno
  have h (q : WalkList m) (hq : ∀ i ∈ q, i ∈ p) :
      q.length*(2*p.length-3) ≤ digCount A q p + digCount A p q := by
    induction q with
    | nil => simp
    | cons i q ih =>
      have hh := ih (fun j hj => hq j (List.mem_cons_of_mem _ hj))
      have hi : 2*p.length-3 ≤ hits (A i) p + hits (fun j => A j i) p := by
        apply Nat.le_of_not_gt;intro h;exact hno ⟨i,hq i (by simp),h⟩
      rw [(digCons A i q p).1,(digCons A i p q).2,List.length_cons,Nat.succ_mul]
      omega
  have ht := h p (fun _ hi => hi)
  rw [he,Nat.pow_two] at ht
  let u := p.length-4
  have h1 : p.length*(2*p.length-3) = 2*((p.length-1)*(p.length-1))+u+2 := by
    rw [show p.length = u+4 by omega,show 2*(u+4)-3 = 2*u+5 by omega,
      show u+4-1 = u+3 by omega]
    grind
  omega

theorem dMoveFirst {i : Fin m} (hi : i ∈ p) : ∃ q, p.Perm (i::q) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hi
  exact ⟨_,List.perm_middle⟩

theorem dFullArcs (hl : loopless A) (hd : p.Nodup)
    (he : digCount A p p = p.length*(p.length-1)) :
    ∀ i ∈ p, ∀ j ∈ p, i ≠ j → A i j := by
  intro i hi j hj hn
  obtain ⟨q,hq⟩ := dMoveFirst hi
  have hd' := (List.nodup_cons.mp (hq.nodup hd)).2
  have hj' := (List.mem_cons.mp (hq.mem_iff.mp hj)).resolve_left (Ne.symm hn)
  apply Classical.byContradiction
  intro hno
  have hh := dHitsMiss (S := A i) hd' hj' hno
  have hb := dHitsBound (fun j => A j i) q
  have hmax := digMax hl hd'
  rw [digPerm A hq hq,digHead hl,hq.length_eq,List.length_cons,Nat.add_sub_cancel,Nat.succ_mul] at he
  have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hj')
  have hm : q.length*q.length = q.length*(q.length-1)+q.length := by
    rw [← Nat.mul_succ];congr 1;omega
  omega

theorem dCompleteDeletion (hl : loopless A) (hd : p.Nodup) (hs : 4 ≤ p.length)
    (hn : ¬ dHamiltonian A (verts p)) (he : digCount A p p = (p.length-1)^2) :
    ∃ v q, p.Perm (v::q) ∧ (∀ i ∈ q, ∀ j ∈ q, i ≠ j → A i j) ∧
      hits (A v) q + hits (fun i => A i v) q = q.length := by
  obtain ⟨v,hv,h⟩ := dLowIncident hs he
  obtain ⟨q,hq⟩ := dMoveFirst hv
  have hd' := List.nodup_cons.mp (hq.nodup hd)
  have hperm (S : VSet m) : hits S p = hits S (v::q) :=
    (hq.filter (fun i => decide (S i))).length_eq
  rw [hperm,hperm (fun i => A i v),hq.length_eq,List.length_cons] at h
  simp only [hits,List.filter_cons,hl v,decide_false,Bool.false_eq_true,↓reduceIte] at h
  change hits (A v) q + hits (fun i => A i v) q < _ at h
  rw [digPerm A hq hq,digHead hl,hq.length_eq,List.length_cons,Nat.add_sub_cancel,Nat.pow_two] at he
  rw [dPermVerts hq] at hn
  have hlen := hq.length_eq
  rw [List.length_cons] at hlen
  have hh : dHamiltonian A (verts q) := by
    apply Classical.byContradiction
    intro hno
    have hu := dMissingBound hl hd'.2 hno
    rw [Nat.pow_two] at hu
    have hmul : q.length*q.length = (q.length-1)*(q.length-1) + (2*q.length-1) := by
      let k := q.length-1
      have ht : q.length = k+1 := by omega
      change q.length*q.length = k*k + (2*q.length-1)
      rw [ht,show 2*(k+1)-1 = 2*k+1 by omega]
      grind
    omega
  have hc := dCycleSingle hd'.2 hh hd'.1 hn
  have hm := digMax hl hd'.2
  have hmul : q.length*q.length = q.length*(q.length-1)+q.length := by
    rw [← Nat.mul_succ];congr 1;omega
  exact ⟨v,q,hq,dFullArcs hl hd'.2 (by omega),by omega⟩

theorem dMoveLast {i : Fin m} (hi : i ∈ p) : ∃ q, p.Perm (q ++ [i]) := by
  obtain ⟨q,hq⟩ := dMoveFirst hi
  exact ⟨q,hq.trans (List.perm_append_comm (l₁ := [i]))⟩

theorem dFullPath {q : WalkList m} (hd : p.Nodup)
    (ha : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → A i j) (he : p.Perm q) :
    dLinks A q := by
  intro k i j hi hj
  have hi' := he.mem_iff.mpr (List.mem_iff_getElem?.mpr ⟨_,hi⟩)
  have hj' := he.mem_iff.mpr (List.mem_iff_getElem?.mpr ⟨_,hj⟩)
  apply ha i hi' j hj'
  intro h;subst j
  have := indexUnique (he.nodup hd) hi hj
  omega

theorem dBypass {v : Fin m} (hd : p.Nodup) (hv : v ∉ p)
    (ha : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → A i j) (hn : ¬ dHamiltonian A (verts (v::p))) :
    ∀ i ∈ p, ∀ j ∈ p, A v i → A j v → i = j := by
  intro i hi j hj h1 h2
  apply Classical.byContradiction
  intro h
  obtain ⟨q,hq⟩ := dMoveFirst hi
  have hj' := (List.mem_cons.mp (hq.mem_iff.mp hj)).resolve_left (Ne.symm h)
  obtain ⟨r,hr⟩ := dMoveLast hj'
  have he := hq.trans (List.Perm.cons i hr)
  have hperm := List.Perm.cons v he
  have hlink := dLinksJoin (dLinksOne A v) (dFullPath hd ha he) rfl rfl h1
  apply hn
  exact ⟨v::i::(r++[j]),⟨by simp,hperm.nodup (List.nodup_cons.mpr ⟨hv,hd⟩),hlink⟩,
    dPermVerts hperm.symm,v,j,rfl,by change ((v::i::r)++[j]).getLast? = some j;rw [List.getLast?_append];rfl,h2⟩

theorem dSingleHit {S : VSet m} {i : Fin m} (hd : p.Nodup) (h : ∀ j ∈ p, S j → j = i) :
    hits S p ≤ 1 :=
  lenSubset (hd.sublist List.filter_sublist) (r := [i]) (fun j hj =>
    List.mem_singleton.mpr (h j (List.mem_filter.mp hj).1 (of_decide_eq_true (List.mem_filter.mp hj).2)))

theorem dStarOrientation {v : Fin m} (hd : p.Nodup) (hv : v ∉ p) (hs : 3 ≤ p.length)
    (ha : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → A i j) (hn : ¬ dHamiltonian A (verts (v::p)))
    (he : hits (A v) p + hits (fun i => A i v) p = p.length) :
    (∀ i ∈ p, A v i) ∨ (∀ i ∈ p, A i v) := by
  have h := dBypass hd hv ha hn
  by_cases h1 : ∃ i ∈ p, A v i
  · obtain ⟨i,hi,hi'⟩ := h1
    by_cases h2 : ∃ j ∈ p, A j v
    · obtain ⟨j,hj,hj'⟩ := h2
      have := dSingleHit (S := A v) (i := j) hd (fun k hk h' => h k hk j hj h' hj')
      have := dSingleHit (S := fun k => A k v) (i := i) hd
        (fun k hk h' => (h i hi k hk hi' h').symm)
      omega
    have hz : hits (fun k => A k v) p = 0 := by
      unfold hits
      rw [List.filter_eq_nil_iff.mpr (by
        intro j hj;have : ¬ A j v := fun ha => h2 ⟨j,hj,ha⟩;simp [this])]
      rfl
    left
    intro j hj
    apply Classical.byContradiction
    intro h'
    have := dHitsMiss (S := A v) hd hj h';omega
  have hz : hits (A v) p = 0 := by
    unfold hits
    rw [List.filter_eq_nil_iff.mpr (by
      intro j hj;have : ¬ A v j := fun ha => h1 ⟨j,hj,ha⟩;simp [this])]
    rfl
  right
  intro j hj
  apply Classical.byContradiction
  intro h'
  have := dHitsMiss (S := fun k => A k v) hd hj h';omega

theorem missingArcStar (hl : loopless A) {S : VSet m} (hs : 4 ≤ card S)
    (hc : ¬ dHamiltonian A S) (he : arcs A S = (card S-1)^2) :
    ∃ v, S v ∧ ((∀ x y, S x → S y → x ≠ y → ¬ A x y → x = v) ∨
      (∀ x y, S x → S y → x ≠ y → ¬ A x y → y = v)) := by
  let p := vertices S
  have hd : p.Nodup := distinctVertices _
  have hS : S = verts p := funext fun _ => propext vertexMem.symm
  rw [hS,cardList hd] at hs
  rw [hS] at hc ⊢
  rw [hS,digArcs hl hd,cardList hd] at he
  obtain ⟨v,q,hq,ha,hv⟩ := dCompleteDeletion hl hd hs hc he
  rw [dPermVerts hq] at hc ⊢
  have hd' := List.nodup_cons.mp (hq.nodup hd)
  have hlen := hq.length_eq
  rw [List.length_cons] at hlen
  refine ⟨v,by simp [verts],?_⟩
  rcases dStarOrientation hd'.2 hd'.1 (by omega) ha hc hv with h|h
  · right
    intro x y hx hy hne hn
    rcases List.mem_cons.mp hy with h'|hy'
    · exact h'
    rcases List.mem_cons.mp hx with h'|hx'
    · exact False.elim (hn (h'.symm ▸ h _ hy'))
    exact False.elim (hn (ha x hx' y hy' hne))
  left
  intro x y hx hy hne hn
  rcases List.mem_cons.mp hx with h'|hx'
  · exact h'
  rcases List.mem_cons.mp hy with h'|hy'
  · exact False.elim (hn (h'.symm ▸ h _ hx'))
  exact False.elim (hn (ha x hx' y hy' hne))

theorem dJoinFull {q t : WalkList m}
    (hp : dLongest A p) (hd : (q++t).Nodup) (hl : p.length < q.length+t.length)
    (hq : ∀ i ∈ q, ∀ j ∈ q, i ≠ j → A i j)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → A i j) :
    digCount A q t = 0 := by
  apply digNone
  intro i hi j hj ha
  obtain ⟨u,hu⟩ := dMoveLast hi
  obtain ⟨v,hv⟩ := dMoveFirst hj
  have he := hu.append hv
  have h' := List.nodup_append.mp hd
  have hi' : (u++[i]).getLast? = some i := by rw [List.getLast?_append];rfl
  have hlink := dLinksJoin (dFullPath h'.1 hq hu) (dFullPath h'.2.1 ht hv) hi' rfl ha
  have hmax := hp.2 _ ⟨by simp,he.nodup hd,hlink⟩
  rw [← he.length_eq,List.length_append] at hmax
  omega

theorem dCrossEquality {q : WalkList m} (hl : loopless A) (hp : dLongest A p)
    (hy : 4 ≤ p.length) (hc : ¬ dHamiltonian A (verts p))
    (he : digCount A p p = (p.length-1)^2) (hq : q.Nodup) (hlen : q.length = 2)
    (ht : digCount A q q = q.length*(q.length-1)) (hs : ∀ x ∈ q, x ∉ p) :
    digCount A q p + digCount A p q ≤ 4 := by
  have hcard := cardList hp.1.2.1
  obtain ⟨v,hv,hstar⟩ := missingArcStar hl (S := verts p) (by omega) hc
    (by rw [digArcs hl hp.1.2.1,hcard,he])
  obtain ⟨r,hr⟩ := dMoveFirst hv
  have hd := List.nodup_cons.mp (hr.nodup hp.1.2.1)
  have hfull : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → A i j := by
    intro i hi j hj hn
    have hi' : verts p i := hr.mem_iff.mpr (List.mem_cons_of_mem _ hi)
    have hj' : verts p j := hr.mem_iff.mpr (List.mem_cons_of_mem _ hj)
    apply Classical.byContradiction
    intro hno
    rcases hstar with h|h
    · exact hd.1 ((h i j hi' hj' hn hno) ▸ hi)
    exact hd.1 ((h i j hi' hj' hn hno) ▸ hj)
  have hq' := dFullArcs hl hq ht
  have hd' : (q++r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hq,hd.2,?_⟩
    rintro i hi j hj rfl
    exact hs i hi (hr.mem_iff.mpr (List.mem_cons_of_mem _ hj))
  have hlen' := hr.length_eq
  rw [List.length_cons] at hlen'
  have h1 := dJoinFull hp hd' (by omega) hq' hfull
  have h2 := dJoinFull hp (List.perm_append_comm.nodup hd') (by omega) hfull hq'
  rw [digPerm A (List.Perm.refl _) hr,digPerm A hr (List.Perm.refl _),
    (digCons A v q r).2,(digCons A v r q).1,h1,h2]
  have := dHitsBound (fun i => A i v) q
  have := dHitsBound (A v) q
  omega

theorem directedEqualityCase (hl : loopless A) (hp : dLongest A p) (hy : 4 ≤ p.length)
    (hr : p.length+2 = m) (hc : ¬ dHamiltonian A (verts p)) :
    arcs A (allV m) ≤ (m-2)^2 := by
  obtain ⟨q,hq,he,hs,h⟩ := digPartition hl hp.1.2.1
  have hlen : q.length = 2 := by omega
  have h1 := dMissingBound hl hp.1.2.1 hc
  have h2 := digMax hl hq
  have h3 := dCrossSum hp hs
  apply Classical.byContradiction
  intro hn
  rw [hlen] at h2 h3
  have harith : (m-2)^2+1 = (p.length-1)^2 + 2*(p.length-1) + 2 := by
    let k := p.length-1
    have hk : m-2 = k+1 := by omega
    change (m-2)^2+1 = k^2 + 2*k + 2
    rw [hk,Nat.pow_two,Nat.pow_two]
    grind
  have := dCrossEquality hl hp hy hc (by omega) hq hlen (by rw [hlen];omega) hs
  omega

theorem directedNumericalBound (hm : 3 ≤ m) (hl : loopless A)
    (hp : ¬ ∃ p, dipath A p ∧ p.length = m-1) : arcs A (allV m) ≤
      (if m = 3 then 1 else if m = 4 then 5 else if m = 5 then 10 else (m-2)^2) := by
  let v : Fin m := ⟨0,by omega⟩
  have hs : dipath A [v] := by
    refine ⟨by simp,by simp,?_⟩
    intro i x y _ h
    have := (List.getElem?_eq_some_iff.mp h).choose
    simp at this
  obtain ⟨k,⟨p,hp',rfl⟩,hmax⟩ := attain (fun k => ∃ p, dipath A p ∧ p.length = k)
    m ⟨1,[v],hs,rfl⟩ (by rintro _ ⟨p,hp,rfl⟩;rw [← cardList hp.2.1];exact cardLe _)
  have h : dLongest A p := ⟨hp',fun q hq => hmax _ ⟨q,hq,rfl⟩⟩
  have hr : p.length ≤ m-2 := by
    apply Classical.byContradiction
    intro hn
    have he : (p.take (m-1)).length = m-1 := by rw [List.length_take];omega
    apply hp
    refine ⟨_,⟨by intro e;rw [e] at he;simp at he;omega,
      hp'.2.1.sublist (List.take_sublist _ _),?_⟩,he⟩
    intro i x y hx hy
    have hi := (List.getElem?_eq_some_iff.mp hy).choose
    rw [he] at hi
    rw [List.getElem?_take_of_lt (by omega)] at hx hy
    exact hp'.2.2 i x y hx hy
  have hh := h.2 _ hs
  change 1 ≤ p.length at hh
  by_cases ht : p.length ≤ 2
  · obtain ⟨h1,h2⟩ := shortDirected hl h ht hm hr
    by_cases h3 : m = 3
    · have := h1 (by omega);omega
    by_cases h4 : m = 4
    · subst m;simp at h2 ⊢;omega
    by_cases h5 : m = 5
    · subst m;simp at h2 ⊢;omega
    simp only [h3,h4,h5,↓reduceIte]
    have := Nat.mul_le_mul (show m ≤ 2*(m-2) by omega) (show m ≤ 2*(m-2) by omega)
    rw [Nat.pow_two] at h2 ⊢
    grind
  have hy : 3 ≤ p.length := by omega
  simp only [show m ≠ 3 by omega,show m ≠ 4 by omega,↓reduceIte]
  by_cases hc : dHamiltonian A (verts p)
  · have := directedCycleCase hl h hy hr hc
    split
    · subst m;simp at this;omega
    exact this
  have hu := (directedOpenCase hl h hy hr hc).2
  split
  · subst m;simp at hu;omega
  by_cases he : p.length+2 = m
  · exact directedEqualityCase hl h (by omega) he hc
  have := Nat.mul_pos (show 0 < p.length-2 by omega) (show 0 < m-p.length-2 by omega)
  omega

theorem directedBound (hm : 3 ≤ m) (hl : loopless A)
    (hp : ¬ ∃ p, dipath A p ∧ p.length = m-1) : arcs A (allV m) ≤ dCap m := by
  have h := directedNumericalBound hm hl hp
  rw [← arcFormula hm] at h
  have hk := spanningMatchingLower hm
  have ht := linearLower hm (Nat.le_refl _) (matchingSum m) (by
    intro i hi
    have := (List.mem_replicate.mp hi).2
    omega)
  unfold dCap
  omega

theorem directedLift (hm : 3 ≤ m) (hr : rep c G) {x y : Fin m → Fin (2*m)}
    (hl : labels G x y) (hp : dipath (linkArcs G x y) p) (hs : p.length = m-1) :
    HasRainbowCopy c (D m) := by
  let f : Fin m → WalkList (2*m) := fun j => [x j,y j]
  have hpair (j : Fin m) : linked G (f j) := by
    intro e he
    exact edgeOfAdj (hl.1 j) e (by simpa [pathGraph,onEdges,f,pathEdges] using he)
  have hlink (q : WalkList m) (hq : dipath (linkArcs G x y) q) : linked G (q.flatMap f) := by
    induction q with
    | nil => exact False.elim (hq.1 rfl)
    | cons j t ih =>
      cases t with
      | nil => simpa using hpair j
      | cons k t =>
        have ht : dipath (linkArcs G x y) (k::t) :=
          ⟨by simp,(List.nodup_cons.mp hq.2.1).2,fun i u v hu hv => hq.2.2 (i+1) u v hu hv⟩
        rw [List.flatMap_cons]
        exact linkJoin (hpair j) (ih ht) rfl rfl (hq.2.2 0 j k rfl rfl).2
  have hlen (q : WalkList m) : (q.flatMap f).length = 2*q.length := by
    induction q with
    | nil => rfl
    | cons j t ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + _ = 2*(t.length+1)
      omega
  have hex : ∃ i : Fin m, i ∉ p := by
    apply Classical.byContradiction
    intro h
    have hle := lenSubset (List.nodup_finRange m) (r := p)
      (fun i _ => Classical.byContradiction fun hi => h ⟨i,hi⟩)
    rw [List.length_finRange] at hle
    omega
  obtain ⟨i,hi⟩ := hex
  have hd := List.nodup_cons.mpr ⟨hi,hp.2.1⟩
  have hperm : (List.finRange m).Perm (i::p) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange m) hd).mpr
    intro j
    refine ⟨fun _ => ?_,fun _ => List.mem_finRange _⟩
    apply Classical.byContradiction
    intro hj
    have hle := lenSubset (List.nodup_cons.mpr ⟨hj,hd⟩) (r := List.finRange m)
      (fun _ _ => List.mem_finRange _)
    simp only [List.length_cons,List.length_finRange] at hle
    omega
  have hs' : ((i::p).flatMap f).Nodup := by
    rw [List.flatMap_def]
    exact (hperm.map f).flatten.nodup (by rw [← List.flatMap_def];exact hl.2)
  rw [List.flatMap_cons] at hs'
  apply repCopy hr
  refine ⟨[p.flatMap f,f i],⟨?_,?_⟩,?_⟩
  · change [(p.flatMap f).length,2] = [2*m-2,2]
    rw [hlen]
    congr 1
    omega
  · simpa using List.perm_append_comm.nodup hs'
  intro e he
  simp only [onEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at he
  exact he.elim (hlink p hp e) (hpair i e)

theorem spanningD (hm : 3 ≤ m) :
    antiRamsey (2*m) (D m) ≤ antiRamsey (2*m) (matching m) := by
  apply (threshold _ _ _).mpr
  intro c hq
  have hh : HasRainbowCopy c (matching m) := by
    apply Classical.byContradiction
    intro h
    have := arWitness h
    omega
  obtain ⟨ps,hp,hc⟩ := hh
  have h : rainbow c (onEdges (ps.flatMap pathEdges)) :=
    rainbowOf fun _ _ he hf eq => injectList hc he hf eq
  obtain ⟨R,hr,hs⟩ := extendRainbow h
  obtain ⟨x,y,hl,he⟩ := orientMatching hm (G := R) ⟨ps,hp,hs⟩
  rw [repSize hr,hq] at he
  apply Classical.byContradiction
  intro hf
  have hu := directedBound hm (A := linkArcs R x y) (fun i h => h.1 rfl)
    (by rintro ⟨p,hp',he'⟩;exact hf (directedLift hm hr hl hp' he'))
  unfold dCap at hu
  have hm' : m ≤ antiRamsey (2*m) (matching m) := by
    apply Nat.le_trans _ (spanningMatchingLower hm)
    unfold K
    have := twiceChoose (2*m-3)
    have := Nat.mul_le_mul_left (2*m-3) (show 3 ≤ 2*m-3 by omega)
    omega
  omega
-- Theorem 4.1, including m = 1.
theorem oneEdgeCase {F : List Nat} (hf : allEven F) (hs : F.sum = 2) (h2 : 2 ∈ F) :
    F = matching 1 := by
  have hl := sumLower (F := F) (k := 2) fun i h => (hf i h).1
  have hpos := List.length_pos_of_mem h2
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show F.length = 1 by omega)
  simp at h2
  subst a;rfl

theorem smallIsolated {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) (hm : m < 3) : F = matching m := by
  have hl := sumLower (F := F) (k := 2) fun i h => (hf i h).1
  have hp := List.length_pos_of_mem h2
  by_cases he : m = 1
  · subst m;rw [oneEdgeCase hf hs h2]
  by_cases he' : m = 2
  · subst m
    have hh : 2 ≤ F.length := by
      apply Classical.byContradiction
      intro h
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show F.length = 1 by omega)
      simp at hs h2;omega
    rw [onlyTwoEdges ⟨hh,hf⟩ hs];rfl
  omega

/-- The spanning case of Theorem 4.1, without any numerical matching formula. -/
theorem isolatedSpanning {F : List Nat} (hf : allEven F) (hs : F.sum = 2*m)
    (h2 : 2 ∈ F) :
    antiRamsey (2*m) F = antiRamsey (2*m) (matching m) := by
  by_cases hm : 3 ≤ m
  case neg => rw [smallIsolated hf hs h2 (by omega)]
  apply Nat.le_antisymm _ (monotoneAR (sandwich hf hs).1 (by omega))
  exact Nat.le_trans (monotoneAR (reserveEdge hf hs (by omega) h2)
    (by simp [D];omega)) (spanningD hm)


end
end Papers.arxiv_2612_35802
