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

public import Papers.arxiv_2612_35802.PathBase

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- Appendix A. Write r = m - 2. -/
/-- A vertex adjacent to every member of X. -/
def full (G : Graph n) (X : VSet n) (v : Fin n) :=
  ∀ x, X x → adj G x v
/-- Vertices outside X missing a neighbor in X. -/
def nonfull (G : Graph n) (X : VSet n) : VSet n :=
  fun y => ¬ X y ∧ ¬ full G X y
/-- The only vertex of X missed by y is a. -/
def onlyMiss (G : Graph n) (X : VSet n) (y a : Fin n) :=
  X a ∧ ∀ z, X z → (adj G y z ↔ z ≠ a)

/-- A connected representative of an equality trial with a vertex of degree m − 2. -/
structure LowVertex (c : Coloring n) (G : Graph n) (m : Nat) (x : Fin n) : Prop where
  trial : equalityTrial c m
  repr : rep c G
  conn : connected G (allV n)
  low : deg G x = m-2

variable {c : Coloring n} {G : Graph n} {x a : Fin n} {X Y : VSet n} {r : Nat}

theorem lowUnique (hl : LowVertex c G m x) {y z w : Fin n}
    (hz : neighbors G x z) (hw : neighbors G x w)
    (h1 : ¬ adj G y z) (h2 : ¬ adj G y w) : z = w := by
  have hne : x ≠ y := fun he => h1 (he ▸ hz)
  have hd := allCommon hl.trial hl.repr hl.conn hne
  apply Classical.byContradiction
  intro hn
  have h' : common G x y < card (without (neighbors G x) z) := by
    apply cardStrict (x := w) _ ⟨hw,Ne.symm hn⟩ (fun h => h2 h.2)
    exact fun i h => ⟨h.1, fun he => h1 (he ▸ h.2)⟩
  have h'' : card (without (neighbors G x) z) < deg G x :=
    cardStrict (fun _ h => h.1) hz (fun h => h.2 rfl)
  have := hl.low
  omega

theorem lowMissingSize (hl : LowVertex c G m x) (hcl : clique G (neighbors G x)) :
    size (fun e => meets (neighbors G x) e ∧ ¬ G e) =
      card (nonfull G (neighbors G x)) := by
  let U := neighbors G x
  let H : Graph n := fun e => meets U e ∧ ¬ G e
  let f := fun e : Edge n => if U e.val.1 then e.val.2 else e.val.1
  have hp : ∀ e, H e → ¬ U (f e) ∧ ∃ z, U z ∧ ¬ adj G (f e) z ∧ edgeBetween (f e) z = [e] := by
    intro e he
    have h1 : edgeBetween e.val.1 e.val.2 = [e] := by simp [edgeBetween,e.property]
    have h2 : edgeBetween e.val.2 e.val.1 = [e] := by
      have h := e.property
      simp [edgeBetween,h,show ¬ e.val.2.val < e.val.1.val by omega]
    by_cases hu : U e.val.1
    · simp only [f,ite_eq_left hu]
      exact ⟨fun h => he.2 (hcl _ ⟨hu,h⟩),_,hu,
        fun h => he.2 (edgeOfAdj h e (by simp [onEdges,h2])),h2⟩
    simp only [f,ite_eq_right hu]
    exact ⟨hu,_,he.1.resolve_left hu,fun h => he.2 (edgeOfAdj h e (by simp [onEdges,h1])),h1⟩
  have hd : ((edges H).map f).Nodup := by
    apply mappedDistinct (edgeListNodup H)
    intro e he a ha h
    obtain ⟨_,z,hz,hn,heq⟩ := hp e ((memEdges _).mp he)
    obtain ⟨_,w,hw,hn',hp'⟩ := hp a ((memEdges _).mp ha)
    rw [h] at hn heq
    rw [lowUnique hl hz hw hn hn',hp'] at heq
    exact (List.cons.inj heq).1.symm
  change (edges H).length = (vertices (nonfull G U)).length
  rw [← List.length_map (f := f)]
  apply lenAgree hd (distinctVertices _)
  intro y
  rw [List.mem_map,vertexMem]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨h,z,hz,hn,_⟩ := hp e ((memEdges _).mp he)
    exact ⟨h,fun hh => hn (adjSym (hh _ hz))⟩
  rintro ⟨hy,hf⟩
  have hz : ∃ z, U z ∧ ¬ adj G z y := by
    apply Classical.byContradiction
    intro hn
    exact hf (fun z h => Classical.byContradiction (fun ha => hn ⟨z,h,ha⟩))
  obtain ⟨z,hz,hn⟩ := hz
  obtain ⟨e,he⟩ := pairExists (show z ≠ y from fun h => hy (h ▸ hz))
  have hm : e ∈ edgeBetween z y := by simp [he]
  have h1 : ¬ G e := fun h => hn ⟨e,hm,h⟩
  refine ⟨e,(memEdges _).mpr ⟨?_,h1⟩,?_⟩
  · rcases pairVertices hm with h|h <;> unfold meets <;> grind
  rcases pairVertices hm with h|h <;> simp [f,h.1,h.2,hz,hy]

theorem lowStructure (hl : LowVertex c G m x) :
    let U := neighbors G x
    let V := outside U
    clique G U ∧ m-2+5 ≤ card V ∧ (∀ v, V v → m-3 ≤ degreeIn G (fun t => U t ∨ t = v) v) ∧
      countIn G V = 3 + card (nonfull G U) ∧ full G U x ∧ degreeIn G V x = 0 := by
  intro U V
  have hm := hl.trial.2.1
  have hn := hl.trial.2.2.1
  have hu : card U = m-2 := hl.low
  have hv : card U + card V = n := cardOutside U
  have hcl : clique G U := by
    intro e he
    apply Classical.byContradiction
    intro hn
    have h : ¬ adj G e.val.1 e.val.2 :=
      fun ha => hn (edgeOfAdj ha _ (by simp [onEdges,edgeBetween,e.property]))
    have heq := lowUnique hl he.1 he.2 (fun ha => adjNe ha rfl) h
    have := e.property
    omega
  refine ⟨hcl,by omega,?_,?_,fun _ h => adjSym h,?_⟩
  · intro v _
    have hc : m-3 ≤ common G x v := by
      by_cases he : x = v
      · subst v
        apply Nat.le_trans (show m-3 ≤ card U by omega)
        exact cardMono (fun _ h => ⟨h,h⟩)
      exact allCommon hl.trial hl.repr hl.conn he
    apply Nat.le_trans hc
    apply cardMono
    rintro w ⟨hw,e,he,hg⟩
    have ht : U w := hw
    refine ⟨e,he,hg,?_⟩
    rcases pairVertices he with h|h <;> simp [endsIn,h.1,h.2,ht]
  · let M := fun e => meets U e ∧ G e
    have h1 : size G = size M + countIn G V :=
      splitSize G M (induced G V)
        (by unfold M induced V outside meets endsIn;grind)
        (by unfold M induced V outside meets endsIn;grind)
    have h2 : size (meets U) = size M + card (nonfull G U) := by
      rw [← lowMissingSize hl hcl]
      exact splitSize _ M _ (by unfold M;grind) (by unfold M;grind)
    have h3 := meetingCount U
    rw [hu,show m-2+1 = m-1 by omega] at h3
    rw [repSize hl.repr,hl.trial.2.2.2] at h1
    unfold L at h1
    omega
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨w,e,he,hg,hs⟩ := cardPos (S := neighbors (induced G V) x) h
  have hw : U w := ⟨e,he,hg⟩
  rcases (pairEnds he).2.1 with h|h
  · exact hs.1 (h ▸ hw)
  exact hs.2 (h ▸ hw)

/- Hall observation. Paths are already ordered and oriented. The graph R can be
   a representative after exchanging an edge for the host edge xy. -/
/-- Vertices in U that can join the end of one path to the start of the next. -/
def gap (R : Graph n) (U : VSet n) (ps : List (WalkList n)) (i : Nat) : VSet n :=
  fun v => U v ∧ ∃ P Q x y, ps[i]? = some P ∧ ps[i+1]? = some Q ∧
    P.getLast? = some x ∧ Q.head? = some y ∧ adj R x v ∧ adj R y v

/-- A list of k disjoint paths of total order s inside V. -/
def pieces (R : Graph n) (V : VSet n) (ps : List (WalkList n)) (k s : Nat) :=
  ps.length = k ∧ ps.flatten.length = s ∧ ps.flatten.Nodup ∧
    ∀ P ∈ ps, pathOn R V P

/-- Connector sets satisfying the size and joint coverage conditions for distinct choices. -/
def goodGaps (R : Graph n) (U : VSet n) (ps : List (WalkList n)) (r : Nat) :=
  (∀ i, i < r → r-2 ≤ card (gap R U ps i)) ∧
    ∃ i j, i < r ∧ j < r ∧ i ≠ j ∧ r-1 ≤ card (gap R U ps i) ∧
      r-1 ≤ card (gap R U ps j) ∧ unionV (gap R U ps i) (gap R U ps j) = U

/-- A rainbow graph of ordered path pieces with enough connectors in X. -/
def assembly (c : Coloring n) (X : VSet n) (r : Nat) :=
  ∃ R ps, rainbow c R ∧ pieces R (outside X) ps (r+1) (r+4) ∧ goodGaps R X ps r

theorem gapSelection {ps : List (WalkList n)} (hr : 2 ≤ r) (hu : card X = r)
    (hg : goodGaps G X ps r) :
    ∃ f : Fin r → Fin n, (∀ i, gap G X ps i.val (f i)) ∧ ∀ i j, f i = f j → i = j := by
  obtain ⟨hs,i,j,hi,hj,hn,hgi,hgj,he⟩ := hg
  let a : Fin r := ⟨i,hi⟩
  let b : Fin r := ⟨j,hj⟩
  let A : Fin r → VSet n := fun k => gap G X ps k.val
  apply hall A
  intro I
  let U : VSet n := fun x => ∃ k, I k ∧ A k x
  change card I ≤ card U
  have hsub : ∀ k, I k → card (A k) ≤ card U :=
    fun k hk => cardMono (fun x hx => ⟨k,hk,hx⟩)
  have miss (k : Fin r) (hk : ¬ I k) : card I < r := by
    have := cardStrict (S := I) (T := allV r) (fun _ _ => trivial) (x := k) trivial hk
    rw [cardAll] at this; exact this
  by_cases ha : I a
  · by_cases hb : I b
    · have hh : inside X U := by
        intro v hv
        rw [← he] at hv
        exact hv.elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)
      have := cardMono hh
      have := cardLe I
      omega
    have hh := Nat.le_trans hgi (hsub a ha)
    have := miss b hb
    omega
  by_cases hb : I b
  · have hh := Nat.le_trans hgj (hsub b hb)
    have := miss a ha
    omega
  by_cases hpos : 0 < card I
  · obtain ⟨k,hk⟩ := cardPos hpos
    have hlow := Nat.le_trans (hs k.val k.isLt) (hsub _ hk)
    let J : VSet r := fun v => I v ∨ v = a
    have hs' := cardStrict (S := I) (T := J) (fun _ h => Or.inl h) (x := a) (Or.inr rfl) ha
    have hn' : ¬ J b := fun h => h.elim hb (fun eq => hn (congrArg Fin.val eq.symm))
    have := cardStrict (S := J) (T := allV r) (fun _ _ => trivial) (x := b) trivial hn'
    rw [cardAll] at this
    omega
  omega

theorem joinGapPieces {P : WalkList n} {ps : List (WalkList n)} (f : Fin r → Fin n)
    (hl : ps.length = r) (hd : (P::ps).flatten.Nodup)
    (hp : ∀ T ∈ P::ps, pathOn G (outside X) T)
    (hg : ∀ i, gap G X (P::ps) i.val (f i))
    (hf : ∀ i j, f i = f j → i = j) :
    ∃ Q, pathOn G (allV n) Q ∧ Q.head? = P.head? ∧
      Q.length = (P::ps).flatten.length + r ∧
      ∀ v ∈ Q, v ∈ (P::ps).flatten ∨ ∃ i, v = f i := by
  induction r generalizing P ps with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact ⟨P,pathWiden (hp P (by simp)) (fun _ _ => trivial),rfl,by simp,
      fun v hv => Or.inl (by simpa using hv)⟩
  | succ k ih =>
    have hP := hp P (by simp)
    obtain ⟨R,ts,rfl⟩ := List.exists_cons_of_ne_nil (l := ps) (by intro h; simp [h] at hl)
    have htail : ∀ T ∈ R::ts, pathOn G (outside X) T :=
      fun T h => hp T (List.mem_cons_of_mem _ h)
    have hdis := List.nodup_append.mp (show (P ++ (R::ts).flatten).Nodup from hd)
    let g := fun i : Fin k => f i.succ
    have hgap (i : Fin k) : gap G X (R::ts) i.val (g i) := by
      obtain ⟨hx,U,V,u,v,h1,h2,hu,hv,h3,h4⟩ := hg i.succ
      exact ⟨hx,U,V,u,v,h1,h2,hu,hv,h3,h4⟩
    obtain ⟨Q,hQ,he,hq,hm⟩ := ih g (by simpa using hl) hdis.2.1 htail hgap
      (fun i j hij => Fin.succ_inj.mp (hf _ _ hij))
    obtain ⟨hx,U,V,u,v,h1,h2,hu,hv,h3,h4⟩ := hg 0
    change some P = some U at h1
    change some R = some V at h2
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    have hn : f 0 ∉ Q := by
      intro h
      rcases hm _ h with h | ⟨i,hi⟩
      · obtain ⟨T,ht,ht'⟩ := List.mem_flatten.mp h
        exact (htail _ ht).2.2.1 _ ht' hx
      have heq := congrArg Fin.val (hf 0 i.succ hi)
      simp at heq
    have ht := pathPrepend hQ (he.trans hv) (adjSym h4) trivial hn
    have hnd : (P ++ f 0 :: Q).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hP.2.1,ht.2.1,?_⟩
      rintro a ha b hb rfl
      have hou := hP.2.2.1 _ ha
      rcases List.mem_cons.mp hb with he' | h'
      · exact hou (he'.symm ▸ hx)
      rcases hm _ h' with hm' | ⟨i,rfl⟩
      · exact hdis.2.2 _ ha _ hm' rfl
      exact hou (hgap i).1
    refine ⟨P ++ f 0 :: Q,⟨by simp,hnd,fun _ _ => trivial,
      linkJoin hP.2.2.2 ht.2.2.2 hu rfl h3⟩,?_,?_,?_⟩
    · rw [List.head?_append,List.head?_eq_some_head hP.1];rfl
    · rw [List.flatten_cons,List.length_append,List.length_append,List.length_cons]
      omega
    intro w hw
    rw [List.flatten_cons,List.mem_append]
    rcases List.mem_append.mp hw with h|h
    · exact Or.inl (Or.inl h)
    rcases List.mem_cons.mp h with h|h
    · exact Or.inr ⟨0,h⟩
    rcases hm _ h with h|⟨i,hi⟩
    · exact Or.inl (Or.inr h)
    exact Or.inr ⟨i.succ,hi⟩

theorem hallAssembly (hr : 2 ≤ r) (hu : card X = r) (ha : assembly c X r) :
    HasRainbowCopy c [2*r+4] := by
  obtain ⟨R,ps,hR,⟨hl,hs,hd,hp⟩,hg⟩ := ha
  obtain ⟨f,hg',hf⟩ := gapSelection hr hu hg
  obtain ⟨P,ts,rfl⟩ := List.exists_cons_of_ne_nil (l := ps) (by intro h;simp [h] at hl)
  obtain ⟨Q,hQ,_,hql,_⟩ := joinGapPieces f (by simpa using hl) hd hp hg' hf
  obtain ⟨G,hr',hsub⟩ := extendRainbow hR
  have h : pathOn G (allV n) Q :=
    ⟨hQ.1,hQ.2.1,hQ.2.2.1,fun e he => hsub _ (hQ.2.2.2 e he)⟩
  exact repCopy hr' (copyPath ⟨Q,h,by omega⟩)

-- P₄ branch, including the exceptional six vertices.
theorem lowRemoveSize (hx : Y x) : card (without Y x) + 1 = card Y := by
  have h1 : card (without Y x) < card Y :=
    cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
  have h2 : card Y ≤ card (without Y x)+1 := by
    apply lenSubset (distinctVertices Y) (r := x :: vertices (without Y x))
    intro i hi
    by_cases he : i = x
    · exact List.mem_cons.mpr (Or.inl he)
    exact List.mem_cons_of_mem _ (vertexMem.mpr ⟨vertexMem.mp hi,he⟩)
  omega

theorem lowRemoveCount (G : Graph n) (Y : VSet n) (x : Fin n) :
    countIn G Y ≤ countIn G (without Y x) + degreeIn G Y x := by
  have hc := splitSize (induced G Y) (induced G (without Y x))
    (fun e => induced G Y e ∧ incident e x)
    (by unfold induced endsIn without incident;grind)
    (by unfold induced endsIn without incident;grind)
  exact Nat.le_trans (Nat.le_of_eq hc) (Nat.add_le_add_left (incidentBound _ _) _)

theorem lowFresh (P : WalkList n) (hs : P.length < card Y) : ∃ y, Y y ∧ y ∉ P := by
  apply Classical.byContradiction
  intro h
  have hle : card Y ≤ P.length := lenSubset (distinctVertices Y) (fun y hy =>
    Classical.byContradiction fun hn => h ⟨y,vertexMem.mp hy,hn⟩)
  omega

-- Pad a prescribed prefix with disjoint singletons, preserving the gap order.
theorem lowPad {ps : List (WalkList n)} {k s t : Nat}
    (hp : pieces G Y ps k s) (ht : s+t ≤ card Y) :
    ∃ qs, pieces G Y (ps ++ qs) (k+t) (s+t) := by
  induction t with
  | zero => exact ⟨[],by simpa using hp⟩
  | succ t ih =>
    obtain ⟨qs,hl,hs,hd,ha⟩ := ih (by omega)
    obtain ⟨v,hv,hv'⟩ := lowFresh (ps ++ qs).flatten (Y := Y) (by omega)
    refine ⟨qs ++ [[v]],?_⟩
    rw [← List.append_assoc]
    refine ⟨by rw [List.length_append,hl];simp [Nat.add_assoc],?_,?_,?_⟩
    · rw [List.flatten_append,List.length_append,hs];simp [Nat.add_assoc]
    · rw [List.flatten_append]
      apply List.nodup_append.mpr
      refine ⟨hd,by simp,?_⟩
      intro a ha b hb
      simp at hb
      exact fun h => hv' ((h.trans hb) ▸ ha)
    intro P hP
    rcases List.mem_append.mp hP with h|h
    · exact ha _ h
    obtain rfl := List.mem_singleton.mp h
    exact pathSingleton G hv

theorem lowDrop (hl : LowVertex c G m x) (y : Fin n) (hi : inside Y (neighbors G x))
    (ht : ∀ z, Y z → adj G y z → X z) : card Y ≤ card X+1 := by
  by_cases h : ∃ a, Y a ∧ ¬ adj G y a
  · obtain ⟨a,ha,hna⟩ := h
    apply lenSubset (distinctVertices Y) (r := a :: vertices X)
    intro z hz
    have hz := vertexMem.mp hz
    by_cases hn : adj G y z
    · exact List.mem_cons_of_mem _ (vertexMem.mpr (ht _ hz hn))
    exact List.mem_cons.mpr (Or.inl (lowUnique hl (hi _ hz) (hi _ ha) hn hna))
  exact Nat.le_succ_of_le (cardMono fun z hz =>
    ht _ hz (Classical.byContradiction (fun hn => h ⟨z,hz,hn⟩)))

theorem lowGap (hl : LowVertex c G m x) {ps : List (WalkList n)} {s : Nat}
    (hp : pieces G (outside (neighbors G x)) ps (m-2+1) s) (i : Nat) (hi : i < m-2) :
    m-2-2 ≤ card (gap G (neighbors G x) ps i) := by
  let U := neighbors G x
  have hu : card U = m-2 := hl.low
  have hi' : i+1 < ps.length := by have := hp.1;omega
  have hP := List.getElem?_eq_getElem (l := ps) (i := i) (by omega)
  have hQ := List.getElem?_eq_getElem hi'
  have h1 := List.getLast?_eq_some_getLast (hp.2.2.2 _ (List.mem_of_getElem? hP)).1
  have h2 := List.head?_eq_some_head (hp.2.2.2 _ (List.mem_of_getElem? hQ)).1
  generalize List.getLast _ _ = a at h1
  generalize List.head _ _ = b at h2
  let T : VSet n := fun z => U z ∧ adj G a z
  have hc := lowDrop hl a (Y := U) (X := T) (fun _ h => h) (fun _ h ha => ⟨h,ha⟩)
  have hd := lowDrop hl b (Y := T) (X := gap G U ps i) (fun _ h => h.1)
    (fun _ h hb => ⟨h.1,_,_,_,_,hP,hQ,h1,h2,h.2,hb⟩)
  change m-2-2 ≤ card (gap G U ps i)
  omega

-- Without an assembly, the endpoints facing x must miss a common neighbor of x.
theorem lowFacing (hl : LowVertex c G m x) (hn : ¬ assembly c (neighbors G x) (m-2))
    {P Q : WalkList n} {y z : Fin n}
    (hp : pathOn G (without (outside (neighbors G x)) x) P)
    (hq : pathOn G (without (outside (neighbors G x)) x) Q)
    (hy : P.head? = some y) (hz : Q.head? = some z)
    (hd : (P ++ Q).Nodup) (hs : P.length+Q.length = 5) :
    ∃ a, neighbors G x a ∧ ¬ adj G y a ∧ ¬ adj G z a := by
  let U := neighbors G x
  let V := outside U
  have hu : card U = m-2 := hl.low
  have hm := hl.trial.2.1
  have hv : m-2+5 ≤ card V := (lowStructure hl).2.1
  have hx : V x := fun h => adjNe h rfl
  have ht : pieces G V [P.reverse,[x],Q] 3 6 := by
    refine ⟨rfl,by simp;omega,?_,?_⟩
    · simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.cons_append,
        List.nil_append]
      rw [List.nodup_append]
      have hr := pathReverse hp
      refine ⟨hr.2.1,List.nodup_cons.mpr ⟨?_,hq.2.1⟩,?_⟩
      · intro h
        exact (hq.2.2.1 _ h).2 rfl
      intro i hi j hj
      rcases List.mem_cons.mp hj with he|h
      · subst j
        exact (hr.2.2.1 _ hi).2
      exact (List.nodup_append.mp hd).2.2 i (List.mem_reverse.mp hi) j h
    intro T hT
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hT
    rcases hT with rfl|rfl|rfl
    · exact pathWiden (pathReverse hp) fun _ h => h.1
    · exact pathSingleton G hx
    exact pathWiden hq fun _ h => h.1
  obtain ⟨qs,hqs⟩ := lowPad ht (t := m-4) (by omega)
  let ps := P.reverse :: [x] :: Q :: qs
  have hb : pieces G V ps (m-2+1) (m-2+4) := by
    rw [show m-2+1 = 3+(m-4) by omega,show m-2+4 = 6+(m-4) by omega]
    exact hqs
  have h0 : ∀ v, U v → adj G y v → gap G U ps 0 v :=
    fun v h ha => ⟨h,P.reverse,[x],y,x,rfl,rfl,by rw [List.getLast?_reverse,hy],rfl,ha,h⟩
  have h1 : ∀ v, U v → adj G z v → gap G U ps 1 v :=
    fun v h ha => ⟨h,[x],Q,x,z,rfl,rfl,rfl,hz,h,ha⟩
  have hl0 := lowDrop hl y (Y := U) (fun _ h => h) h0
  have hl1 := lowDrop hl z (Y := U) (fun _ h => h) h1
  apply Classical.byContradiction
  intro hn'
  apply hn
  change assembly c U (m-2)
  refine ⟨G,ps,hl.repr.1,hb,lowGap hl hb,0,1,by omega,by omega,by decide,by omega,by omega,?_⟩
  apply funext
  intro v
  apply propext
  refine ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),fun h => ?_⟩
  by_cases h' : adj G y v
  · exact Or.inl (h0 v h h')
  exact Or.inr (h1 v h (Classical.byContradiction (fun he => hn' ⟨v,h,h',he⟩)))

theorem lowForceMiss (hl : LowVertex c G m x) (hn : ¬ assembly c (neighbors G x) (m-2))
    {P Q : WalkList n} {y z : Fin n}
    (hp : pathOn G (without (outside (neighbors G x)) x) P)
    (hq : pathOn G (without (outside (neighbors G x)) x) Q)
    (hy : P.head? = some y) (hz : Q.head? = some z)
    (hd : (P ++ Q).Nodup) (hs : P.length+Q.length = 5)
    (ha : neighbors G x a) (hm : ¬ adj G z a) : ¬ adj G y a := by
  obtain ⟨v,hv,h1,h2⟩ := lowFacing hl hn hp hq hy hz hd hs
  rwa [← lowUnique hl hv ha h2 hm]

theorem lowFourPath {b y z d : Fin n} (hb : Y b) (hy : Y y) (hz : Y z) (hd : Y d)
    (h1 : adj G b y) (h2 : adj G y z) (h3 : adj G z d)
    (hn : [b,y,z,d].Nodup) : pathOn G Y [b,y,z,d] := by
  apply pathPrepend (x := y) _ rfl h1 hb (List.nodup_cons.mp hn).1
  apply pathPrepend (x := z) _ rfl h2 hy (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  exact pathPrepend (pathSingleton G hd) rfl h3 hz (by simp [adjNe h3])

theorem lowInitial (hl : LowVertex c G m x) (hn : ¬ assembly c (neighbors G x) (m-2))
    {b y z d : Fin n}
    (hp : pathOn G (without (outside (neighbors G x)) x) [b,y,z,d])
    (ht : 6 ≤ card (without (outside (neighbors G x)) x)) :
    ∃ a, neighbors G x a ∧ ∀ i, without (outside (neighbors G x)) x i →
      i ≠ y → i ≠ z → ¬ adj G i a := by
  let T := without (outside (neighbors G x)) x
  obtain ⟨k,hk,hk'⟩ := lowFresh [b,y,z,d] (Y := T) (by exact Nat.lt_of_lt_of_le (by simp) ht)
  have hq := pathSingleton G hk
  have hd : ([b,y,z,d] ++ [k]).Nodup :=
    List.nodup_append.mpr ⟨hp.2.1,hq.2.1,by simpa using (show ∀ i ∈ [b,y,z,d], i ≠ k from
      fun _ h he => hk' (he ▸ h))⟩
  obtain ⟨a,ha,hb,hm⟩ := lowFacing hl hn hp hq (y := b) (z := k) rfl rfl hd rfl
  refine ⟨a,ha,?_⟩
  intro i hi hy hz
  by_cases h : i = b
  · exact h ▸ hb
  by_cases h' : i = d
  · subst i
    exact lowForceMiss hl hn (pathReverse hp) hq (z := k) rfl rfl
      (by simp at hd ⊢;grind) rfl ha hm
  exact lowForceMiss hl hn (pathSingleton G hi) hp (z := b) rfl rfl
    (List.nodup_cons.mpr ⟨by simp [h,hy,hz,h'],hp.2.1⟩) rfl ha hb

-- After removing y there is another edge besides zd. Orient it toward an endpoint off zd.
theorem lowExtra {y z d : Fin n} (hy : Y y) (hne : z ≠ d)
    (hc : card Y + 1 ≤ countIn G Y) :
    ∃ i j, Y i ∧ Y j ∧ i ≠ y ∧ j ≠ y ∧ j ≠ z ∧ j ≠ d ∧ adj G i j := by
  have hl : degreeIn G Y y < card Y := by
    apply cardStrict _ hy (fun h => adjNe h rfl)
    rintro w ⟨e,he,_,h⟩
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact h.1
    exact h.2
  have hd := lowRemoveCount G Y y
  let H := induced G (without Y y)
  have h2 : 2 ≤ size H := by
    change 2 ≤ countIn G (without Y y)
    omega
  apply Classical.byContradiction
  intro hn
  have he : size H ≤ size (endsIn (verts [z,d])) := by
    apply lenSubset (edgeListNodup H)
    intro e he
    have h := (memEdges _).mp he
    have h1 := h.2.1
    have h2 := h.2.2
    apply (memEdges _).mpr
    constructor
    · simp only [verts,List.mem_cons,List.not_mem_nil,or_false]
      apply Classical.byContradiction
      intro hh
      exact hn ⟨_,_,h2.1,h1.1,h2.2,h1.2,fun h => hh (.inl h),fun h => hh (.inr h),adjSym (edgeAdj h.1)⟩
    simp only [verts,List.mem_cons,List.not_mem_nil,or_false]
    apply Classical.byContradiction
    intro hh
    exact hn ⟨_,_,h1.1,h2.1,h1.2,h2.2,fun h => hh (.inl h),fun h => hh (.inr h),edgeAdj h.1⟩
  rw [cliqueCount,cardList (by simp [hne])] at he
  simp [chooseTwo] at he
  omega

-- Put an internal vertex y at a path end, according to how the extra edge meets zd.
theorem lowInternal (hl : LowVertex c G m x) (hn : ¬ assembly c (neighbors G x) (m-2))
    {b y z d : Fin n}
    (hp : pathOn G (without (outside (neighbors G x)) x) [b,y,z,d])
    (ht : 6 ≤ card (without (outside (neighbors G x)) x))
    (hc : card (without (outside (neighbors G x)) x)+1 ≤
      countIn G (without (outside (neighbors G x)) x))
    (ha : neighbors G x a)
    (hm : ∀ i, without (outside (neighbors G x)) x i → i ≠ y → i ≠ z → ¬ adj G i a) :
    ¬ adj G y a := by
  let T := without (outside (neighbors G x)) x
  have hb : T b := hp.2.2.1 _ (by simp [verts])
  have hy : T y := hp.2.2.1 _ (by simp [verts])
  have hz : T z := hp.2.2.1 _ (by simp [verts])
  have hd : T d := hp.2.2.1 _ (by simp [verts])
  have hyb : adj G y b := adjSym (indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl)
  have hyz : adj G y z := indexAdj (i := 1) hp.2.2.2 hp.2.1 rfl rfl
  have hzd : adj G z d := indexAdj (i := 2) hp.2.2.2 hp.2.1 rfl rfl
  have hnd := hp.2.1
  simp at hnd
  have ext {p q w : Fin n} (h : pathOn G T [y,p,q,w]) (h' : z ∈ [y,p,q,w]) :
      ¬ adj G y a := by
    obtain ⟨k,hk,hk'⟩ := lowFresh [y,p,q,w] (Y := T) (Nat.lt_of_lt_of_le (by simp) ht)
    have hd := h.2.1
    exact lowForceMiss hl hn h (pathSingleton G hk) (z := k) rfl rfl
      (by simp at hk' hd ⊢;grind) rfl ha
      (hm k hk (fun he => hk' (he.symm ▸ List.mem_cons_self)) (fun he => hk' (he.symm ▸ h')))
  obtain ⟨i,j,hi,hj,hiy,hjy,hjz,hjd,hij⟩ := lowExtra hy (adjNe hzd) hc
  have hij' := adjNe hij
  by_cases hid : i = d
  · subst i
    exact ext (lowFourPath hy hz hd hj hyz hzd hij (by simp;grind)) (by simp)
  by_cases hiz : i = z
  · subst i
    by_cases hjb : j = b
    · subst j
      exact ext (lowFourPath hy hb hz hd hyb (adjSym hij) hzd (by simp;grind)) (by simp)
    have hq := pathPrepend (pathSingleton G hb) rfl hyb hy (by simp;grind)
    have hr := pathPrepend (pathSingleton G hj) rfl hij hz (by simp;grind)
    have hs := pathPrepend hr rfl (adjSym hzd) hd (by simp;grind)
    exact lowForceMiss hl hn hq hs (z := d) rfl rfl (by simp;grind) rfl ha
      (hm d hd (by grind) (by grind))
  have hq := pathPrepend (pathSingleton G hd) rfl hzd hz (by simp;grind)
  have hr := pathPrepend hq rfl hyz hy (by simp;grind)
  have hs := pathPrepend (pathSingleton G hj) rfl hij hi (by simp;grind)
  exact lowForceMiss hl hn hr hs (z := i) rfl rfl (by simp;grind) rfl ha (hm i hi hiy hiz)

theorem fourObstruction (hl : LowVertex c G m x)
    (hp : hasPath G (outside (neighbors G x)) 4) :
    let U := neighbors G x
    let V := outside U
    assembly c U (m-2) ∨ ∃ a, U a ∧ (∀ y, V y → y ≠ x → onlyMiss G U y a) ∧
      countIn G (without V x) = card V+2 := by
  intro U V
  by_cases hn : assembly c U (m-2)
  · exact Or.inl hn
  right
  let T := without V x
  have hx : V x := fun h => adjNe h rfl
  have hm := hl.trial.2.1
  have hv : m-2+5 ≤ card V := (lowStructure hl).2.1
  have ht : card T+1 = card V := lowRemoveSize hx
  have ht' : 6 ≤ card T := by omega
  have he : countIn G V = 3 + card (nonfull G U) := (lowStructure hl).2.2.2.1
  have h0 : degreeIn G V x = 0 := (lowStructure hl).2.2.2.2.2
  have h1 : countIn G V ≤ countIn G T + degreeIn G V x := lowRemoveCount G V x
  have h2 : countIn G T ≤ countIn G V := by
    apply lenSubset (edgeListNodup (induced G T))
    intro e he
    have h := (memEdges _).mp he
    exact (memEdges _).mpr ⟨h.1,h.2.1.1,h.2.2.1⟩
  have hcount : countIn G T = 3 + card (nonfull G U) := by omega
  obtain ⟨P,hp,hpl⟩ := hp
  obtain ⟨b,y,z,d,rfl⟩ : ∃ b y z d, P = [b,y,z,d] := by
    match P with
    | [b,y,z,d] => exact ⟨b,y,z,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hpl
  have hby : adj G b y := indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl
  have hzd : adj G z d := indexAdj (i := 2) hp.2.2.2 hp.2.1 rfl rfl
  have hb : V b := hp.2.2.1 _ (by simp [verts])
  have hy : V y := hp.2.2.1 _ (by simp [verts])
  have hz : V z := hp.2.2.1 _ (by simp [verts])
  have hd : V d := hp.2.2.1 _ (by simp [verts])
  have hpath : pathOn G T [b,y,z,d] := by
    refine ⟨hp.1,hp.2.1,?_,hp.2.2.2⟩
    intro i hi
    refine ⟨hp.2.2.1 _ hi,?_⟩
    simp only [verts,List.mem_cons,List.not_mem_nil,or_false] at hi
    intro h
    subst i
    rcases hi with h|h|h|h
    · subst b; exact hy hby
    · subst y; exact hb (adjSym hby)
    · subst z; exact hd hzd
    subst d; exact hz (adjSym hzd)
  obtain ⟨a,ha,hmiss⟩ := lowInitial hl hn hpath ht'
  have hc : card T + 1 ≤ countIn G T := by
    have h : card T ≤ card (nonfull G U) + 2 := by
      apply lenSubset (distinctVertices T) (r := y :: z :: vertices (nonfull G U))
      intro i hi
      have ht := vertexMem.mp hi
      by_cases h : i = y
      · exact List.mem_cons.mpr (Or.inl h)
      apply List.mem_cons_of_mem
      by_cases h' : i = z
      · exact List.mem_cons.mpr (Or.inl h')
      exact List.mem_cons_of_mem _ (vertexMem.mpr
        ⟨ht.1,fun hf => hmiss i ht h h' (adjSym (hf a ha))⟩)
    omega
  have hmy := lowInternal hl hn hpath ht' hc ha hmiss
  have hmz := lowInternal hl hn (b := d) (y := z) (z := y) (d := b)
    (pathReverse hpath) ht' hc ha (fun i h h1 h2 => hmiss i h h2 h1)
  have hmiss' : ∀ i, T i → ¬ adj G i a := by
    intro i hi
    by_cases h : i = y
    · exact h ▸ hmy
    by_cases h' : i = z
    · exact h' ▸ hmz
    exact hmiss i hi h h'
  refine ⟨a,ha,?_,?_⟩
  · intro i hi hix
    have hn := hmiss' i ⟨hi,hix⟩
    refine ⟨ha,fun j hj => ⟨fun h he => hn (he ▸ h),?_⟩⟩
    exact fun h => Classical.byContradiction fun hn' => h (lowUnique hl hj ha hn' hn)
  have eq : nonfull G U = T := by
    apply funext
    intro i
    exact propext ⟨fun h => ⟨h.1,fun he => h.2 (he.symm ▸ (lowStructure hl).2.2.2.2.1)⟩,
      fun h => ⟨h.1,fun hf => hmiss' i h (adjSym (hf _ ha))⟩⟩
  rw [eq] at hcount
  change countIn G T = card V + 2
  omega

theorem sixNineEdges (hs : card Y = 6) (he : 9 ≤ countIn G Y) : hasPath G Y 5 := by
  let H := induced G Y
  by_cases hd : ∃ x, Y x ∧ deg H x ≤ 1
  · obtain ⟨x,hx,h⟩ := hd
    have ht : card (without Y x) = 5 := by have := lowRemoveSize hx;omega
    have h1 : countIn G Y ≤ countIn G (without Y x) + deg H x := lowRemoveCount G Y x
    have hm : missing G (without Y x) ≤ card (without Y x)-3 := by
      unfold missing
      rw [ht,show chooseTwo 5 = 10 by decide]
      omega
    obtain ⟨P,hp,hl⟩ := denseHamilton (by omega) hm
    rw [ht] at hl
    exact ⟨P,⟨by intro h;simp [h] at hl,hp.2.1,fun _ h => (hp.2.2.1 _ h).1,
      (linkSplit (Q := P.take 1) hp.2.2.2).1⟩,hl⟩
  have hd' (x : Fin n) (hx : Y x) : 2 ≤ deg H x :=
    Nat.le_of_not_gt fun h => hd ⟨x,hx,by omega⟩
  have hin {i j : Fin n} (h : adj H i j) : Y j := by
    obtain ⟨e,he,_,hE⟩ := h
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact hE.1
    exact hE.2
  obtain ⟨x,hx⟩ := cardPos (S := Y) (by omega)
  obtain ⟨S,hc,hx'⟩ := componentAt H hx
  have hl : deg H x < card S :=
    cardStrict (fun _ h => hc.2.2 _ _ hx' (hin h) h) hx' (fun h => adjNe h rfl)
  have hl' := hd' x hx
  have h5 : 5 ≤ card S := by
    apply Classical.byContradiction
    intro hn
    let T := diffV Y S
    have ht : card S + card T ≤ card Y :=
      disjointCard (fun _ h h' => h'.2 h) hc.1 (fun _ h => h.1)
    have hb : countIn G Y ≤ chooseTwo (card S) + chooseTwo (card T) := by
      rw [← cliqueCount,← cliqueCount]
      have h := lenSubset (edgeListNodup H) (r := edges (endsIn S) ++ edges (endsIn T))
        (by
          intro e he
          have hg := (memEdges e).mp he
          have h1 := hg.2.1
          have h2 := hg.2.2
          have h3 := hc.2.2 (y := e.val.2) (x := e.val.1)
          have h4 := hc.2.2 (y := e.val.1) (x := e.val.2)
          rw [List.mem_append,memEdges,memEdges]
          by_cases ha : S e.val.1
          · exact Or.inl ⟨ha,h3 ha h2 (edgeAdj hg)⟩
          exact Or.inr ⟨⟨h1,ha⟩,h2,fun h => ha (h4 h h1 (adjSym (edgeAdj hg)))⟩)
      rw [List.length_append] at h
      exact h
    have hc : card S = 3 ∨ card S = 4 := by omega
    have hT : card T = 0 ∨ card T = 1 ∨ card T = 2 ∨ card T = 3 := by omega
    rcases hc with h|h <;> rcases hT with t|t|t|t <;> simp [h,t,chooseTwo] at hb <;> omega
  have hc' : component H (allV n) S :=
    ⟨fun _ _ => trivial,hc.2.1,fun _ _ hi _ h => hc.2.2 _ _ hi (hin h) h⟩
  obtain ⟨P,hp⟩ := getLongest H hx'
  have hlen : 5 ≤ P.length := by
    apply Classical.byContradiction
    intro hn
    have hh := List.head?_eq_some_head hp.1.1
    have ht := List.getLast?_eq_some_getLast hp.1.1
    have h1 := hd' _ (hc.1 _ (hp.1.2.2.1 _ (List.mem_of_head? hh)))
    have h2 := hd' _ (hc.1 _ (hp.1.2.2.1 _ (List.mem_of_getLast? ht)))
    obtain ⟨Q,i,j,hq,hperm,hi,hj,ha⟩ := closeLongest hc' hp hh ht (by omega)
    have := longestSpans hc.2.1 hq hi hj ha
    have := hperm.length_eq
    omega
  obtain ⟨Q,hq,hql⟩ := pathLengthDown hp.1 (by decide) hlen
  exact ⟨Q,⟨hq.1,hq.2.1,fun _ h => hc.1 _ (hq.2.2.1 _ h),fun _ h => (hq.2.2.2 _ h).1⟩,hql⟩

-- Count the two sets of external neighbors of the internal vertices of a 4-path.
theorem lowCrossBound {b y z d : Fin n}
    (hp : pathOn G Y [b,y,z,d])
    (hno : ¬ hasPath G Y 5)
    (hdis : ∀ i j, diffV Y (verts [b,y,z,d]) i → diffV Y (verts [b,y,z,d]) j → ¬ adj G i j) :
    let W := diffV Y (verts [b,y,z,d])
    countIn G Y ≤ 6 + card (n := n) (fun v => W v ∧ adj G y v)
      + card (n := n) (fun v => W v ∧ adj G z v) := by
  intro W
  let P := [b,y,z,d]
  let A := fun t v => W v ∧ adj G t v
  let H := fun t (e : Edge n) => incident e t ∧ A t (other t e)
  have h1 : size (H y) = card (A y) :=
    starCount _ _ (fun h => h.1.2 (by simp [verts]))
  have h2 : size (H z) = card (A z) :=
    starCount _ _ (fun h => h.1.2 (by simp [verts]))
  have h3 : size (endsIn (verts P)) = 6 := by rw [cliqueCountList P hp.2.1];simp [P,chooseTwo]
  have meet {e : Edge n} {u v : Fin n} (hu : Y u) (hv : W v)
      (he : incident e u) (ho : other u e = v) (ha : adj G u v) : H y e ∨ H z e := by
    have h : u ∈ P := Classical.byContradiction fun hn => hdis u v ⟨hu,hn⟩ hv ha
    simp only [P,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h
    · subst u
      exact False.elim (hno ⟨_,pathPrepend hp rfl (adjSym ha) hv.1 hv.2,rfl⟩)
    · subst u
      exact Or.inl ⟨he,ho.symm ▸ (show A y v from ⟨hv,ha⟩)⟩
    · subst u
      exact Or.inr ⟨he,ho.symm ▸ (show A z v from ⟨hv,ha⟩)⟩
    subst u
    exact False.elim (hno ⟨_,pathSnoc hp rfl ha hv.1 hv.2,rfl⟩)
  have h := lenSubset (edgeListNodup (induced G Y))
      (r := edges (endsIn (verts P)) ++ (edges (H y) ++ edges (H z))) (by
    intro e he
    have h := (memEdges _).mp he
    have hn : e.val.2 ≠ e.val.1 := by have := e.property;omega
    simp only [List.mem_append,memEdges]
    by_cases ha : e.val.1 ∈ P
    · by_cases hb : e.val.2 ∈ P
      · exact Or.inl ⟨ha,hb⟩
      exact Or.inr (meet h.2.1 ⟨h.2.2,hb⟩ (.inl rfl) (by simp [other]) (edgeAdj h.1))
    exact Or.inr (meet h.2.2 ⟨h.2.1,ha⟩ (.inr rfl) (by simp [other,hn]) (adjSym (edgeAdj h.1))))
  rw [List.length_append,List.length_append] at h
  change countIn G Y ≤ size (endsIn (verts P)) + (size (H y) + size (H z)) at h
  change countIn G Y ≤ 6 + card (A y) + card (A z)
  omega

theorem lowExtend {b y z d : Fin n} (hp : pathOn G Y [b,y,z,d])
    (hs : 6 ≤ card Y) (he : card Y + 3 ≤ countIn G Y) :
    hasPath G Y 5 ∨ ∃ ps, pieces G Y ps 2 6 := by
  by_cases hno : hasPath G Y 5
  · exact Or.inl hno
  right
  let W := diffV Y (verts [b,y,z,d])
  by_cases h : ∃ i j, W i ∧ W j ∧ adj G i j
  · obtain ⟨i,j,hi,hj,hij⟩ := h
    have hq := pathPrepend (pathSingleton G hj.1) rfl hij hi.1 (by simp [adjNe hij])
    refine ⟨[[b,y,z,d],[i,j]],rfl,rfl,?_,?_⟩
    · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
      apply List.nodup_append.mpr
      refine ⟨hp.2.1,hq.2.1,?_⟩
      intro u hu v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact fun he => hi.2 (he ▸ hu)
      exact fun he => hj.2 (he ▸ hu)
    intro P hP
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hP
    rcases hP with rfl|rfl
    · exact hp
    exact hq
  let A : VSet n := fun v => W v ∧ adj G y v
  let B : VSet n := fun v => W v ∧ adj G z v
  have hu : countIn G Y ≤ 6 + card A + card B :=
    lowCrossBound hp hno (fun i j hi hj hij => h ⟨i,j,hi,hj,hij⟩)
  have hw : card (verts [b,y,z,d]) + card W ≤ card Y :=
    disjointCard (fun _ h h' => h'.2 h) hp.2.2.1 (fun _ h => h.1)
  rw [cardList hp.2.1] at hw
  change 4 + card W ≤ card Y at hw
  have ha : card A ≤ card W := cardMono (fun _ h => h.1)
  have hb : card B ≤ card W := cardMono (fun _ h => h.1)
  obtain ⟨i,j,hi,hj,hij⟩ : ∃ i j, A i ∧ B j ∧ i ≠ j := by
    obtain ⟨u,hu⟩ := cardPos (S := A) (by omega)
    obtain ⟨v,hv⟩ := cardPos (S := B) (by omega)
    apply Classical.byContradiction
    intro hn
    have h1 : card A ≤ 1 :=
      lenSubset (distinctVertices A) (r := [v]) fun i hi => List.mem_singleton.mpr
        (Classical.byContradiction (fun h => hn ⟨i,v,vertexMem.mp hi,hv,h⟩))
    have h2 : card B ≤ 1 :=
      lenSubset (distinctVertices B) (r := [u]) fun j hj => List.mem_singleton.mpr
        (Classical.byContradiction (fun h => hn ⟨u,j,hu,vertexMem.mp hj,Ne.symm h⟩))
    omega
  have hby : adj G b y := indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl
  have hzd : adj G z d := indexAdj (i := 2) hp.2.2.2 hp.2.1 rfl rfl
  have h1 := hp.2.1
  have h2 := hi.1.2
  have h3 := hj.1.2
  simp [verts] at h1 h2 h3
  have hb : Y b := hp.2.2.1 _ (by simp [verts])
  have hy : Y y := hp.2.2.1 _ (by simp [verts])
  have hz : Y z := hp.2.2.1 _ (by simp [verts])
  have hd : Y d := hp.2.2.1 _ (by simp [verts])
  have hP := pathPrepend (pathSingleton G hi.1.1) rfl hi.2 hy (by simp;grind)
  have hQ := pathPrepend (pathSingleton G hj.1.1) rfl hj.2 hz (by simp;grind)
  refine ⟨[[b,y,i],[d,z,j]],rfl,rfl,by simp;grind,?_⟩
  intro P hP'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hP'
  rcases hP' with rfl|rfl
  · exact pathPrepend hP rfl hby hb (by simp;grind)
  exact pathPrepend hQ rfl (adjSym hzd) hd (by simp;grind)

theorem lowOnePath (hp : hasPath G Y 5) : ∃ ps, pieces G Y ps 1 5 := by
  obtain ⟨P,hp,hp'⟩ := hp
  exact ⟨[P],rfl,by simpa using hp',by simpa using hp.2.1,fun Q hQ => (List.mem_singleton.mp hQ).symm ▸ hp⟩

theorem fourEdgeForest (hl : LowVertex c G m x)
    (hp : hasPath G (outside (neighbors G x)) 4)
    (he : countIn G (without (outside (neighbors G x)) x) = card (outside (neighbors G x))+2) :
    ∃ ps, pieces G (without (outside (neighbors G x)) x) ps (m-3) (m+1) := by
  let U := neighbors G x
  let V := outside U
  let T := without V x
  have hx : V x := fun h => adjNe h rfl
  have hm := hl.trial.2.1
  have hu : card U = m-2 := hl.low
  have hv : card U + card V = n := cardOutside U
  have hn' := hl.trial.2.2.1
  have hmin : m-2+5 ≤ card V := by omega
  have ht : card T+1 = card V := lowRemoveSize hx
  change countIn G T = card V+2 at he
  change ∃ ps, pieces G T ps (m-3) (m+1)
  have hsingle (hp : hasPath G T 5) : ∃ ps, pieces G T ps (m-3) (m+1) := by
    obtain ⟨ps,hps⟩ := lowOnePath hp
    obtain ⟨qs,hqs⟩ := lowPad hps (t := m-4) (by omega)
    exact ⟨ps ++ qs,by rw [show m-3 = 1+(m-4) by omega,show m+1 = 5+(m-4) by omega]; exact hqs⟩
  by_cases hm' : m = 4
  · have hn := hl.trial.1.2
    rw [hm',pathStart] at hn
    simp [pairStart] at hn
    exact hsingle (sixNineEdges (by omega) (by omega))
  obtain ⟨P,hp,hpl⟩ := hp
  obtain ⟨b,y,z,d,rfl⟩ : ∃ b y z d, P = [b,y,z,d] := by
    match P with
    | [b,y,z,d] => exact ⟨b,y,z,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hpl
  have hby : adj G b y := indexAdj (i := 0) hp.2.2.2 hp.2.1 rfl rfl
  have hzd : adj G z d := indexAdj (i := 2) hp.2.2.2 hp.2.1 rfl rfl
  have hb : V b := hp.2.2.1 _ (by simp [verts])
  have hy : V y := hp.2.2.1 _ (by simp [verts])
  have hz : V z := hp.2.2.1 _ (by simp [verts])
  have hd : V d := hp.2.2.1 _ (by simp [verts])
  have hpath : pathOn G T [b,y,z,d] := by
    refine ⟨hp.1,hp.2.1,?_,hp.2.2.2⟩
    intro i hi
    refine ⟨hp.2.2.1 _ hi,?_⟩
    simp only [verts,List.mem_cons,List.not_mem_nil,or_false] at hi
    intro h
    subst i
    rcases hi with h|h|h|h
    · subst b; exact hy hby
    · subst y; exact hb (adjSym hby)
    · subst z; exact hd hzd
    subst d; exact hz (adjSym hzd)
  rcases lowExtend hpath (by omega) (by omega) with h | ⟨ps,hps⟩
  · exact hsingle h
  obtain ⟨qs,hqs⟩ := lowPad hps (t := m-5) (by omega)
  exact ⟨ps ++ qs,by rw [show m-3 = 2+(m-5) by omega,show m+1 = 6+(m-5) by omega]; exact hqs⟩

-- The missing vertex a is reserved for the start. Each gap after x accepts any
-- vertex of U other than a, so we can use the vertex list in its given order.
theorem lowAlternate (hl : LowVertex c G m x) (ha : neighbors G x a)
    (hmiss : ∀ y, outside (neighbors G x) y → y ≠ x → onlyMiss G (neighbors G x) y a)
    {ps : List (WalkList n)} (hp : pieces G (without (outside (neighbors G x)) x) ps (m-3) (m+1)) :
    HasRainbowCopy c [2*m] := by
  let U := neighbors G x
  let V := outside U
  let W := without U a
  let qs := [x] :: ps
  have hm := hl.trial.2.1
  have hu : card U = m-2 := hl.low
  have hw : card W+1 = card U := lowRemoveSize ha
  have hv : (vertices W).length = m-3 := by change card W = m-3;omega
  have hx : V x := fun h => adjNe h rfl
  have hqs : ∀ Q ∈ qs, pathOn G V Q := by
    intro Q hQ
    rcases List.mem_cons.mp hQ with h|h
    · subst Q
      exact pathSingleton G hx
    exact pathWiden (hp.2.2.2 _ h) fun _ h => h.1
  have hd : qs.flatten.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,hp.2.2.1⟩
    intro h
    obtain ⟨P,hP,hx⟩ := List.mem_flatten.mp h
    exact ((hp.2.2.2 _ hP).2.2.1 _ hx).2 rfl
  let f : Fin (m-3) → Fin n := fun i => (vertices W)[i.val]'(by omega)
  have hf (i : Fin (m-3)) : W (f i) := vertexMem.mp (List.getElem_mem (by omega))
  have hf' : ∀ i j, f i = f j → i = j :=
    fun i j h => Fin.ext ((distinctVertices W).getElem_inj.mp h)
  have hadj {v : Fin n} (h : V v) (i : Fin (m-3)) : adj G v (f i) := by
    by_cases he : v = x
    · subst v
      exact (hf i).1
    exact ((hmiss v h he).2 _ (hf i).1).mpr (hf i).2
  have hg (i : Fin (m-3)) : gap G U qs i.val (f i) := by
    have hl : qs.length = (m-3)+1 := by simp [qs,hp.1]
    have hP := List.getElem?_eq_getElem (l := qs) (i := i.val) (by omega)
    have hQ := List.getElem?_eq_getElem (l := qs) (i := i.val+1) (by omega)
    have hp := hqs _ (List.mem_of_getElem? hP)
    have hq := hqs _ (List.mem_of_getElem? hQ)
    have h1 := List.getLast?_eq_some_getLast hp.1
    have h2 := List.head?_eq_some_head hq.1
    exact ⟨(hf i).1,_,_,_,_,hP,hQ,h1,h2,
      hadj (hp.2.2.1 _ (List.mem_of_getLast? h1)) i,hadj (hq.2.2.1 _ (List.mem_of_head? h2)) i⟩
  obtain ⟨Q,hQ,hhead,hql,hmem⟩ := joinGapPieces f hp.1 hd hqs hg hf'
  have hna : a ∉ Q := by
    intro h
    rcases hmem a h with h|⟨i,h⟩
    · obtain ⟨P,hP,h⟩ := List.mem_flatten.mp h
      exact (hqs _ hP).2.2.1 _ h ha
    exact (hf i).2 h.symm
  have he : ([x] :: ps).flatten.length = m+2 := by simp [hp.2.1]
  have hpath := pathPrepend hQ (x := x) hhead (adjSym ha) trivial hna
  exact repCopy hl.repr (copyPath ⟨_,hpath,by rw [List.length_cons,hql,he];omega⟩)

theorem fourFinish (hl : LowVertex c G m x) (hp : hasPath G (outside (neighbors G x)) 4) :
    HasRainbowCopy c [2*m] := by
  rcases fourObstruction hl hp with h|⟨a,ha,hmiss,he⟩
  · have hm := hl.trial.2.1
    rw [show 2*m = 2*(m-2)+4 by omega]
    exact hallAssembly (by omega) hl.low h
  obtain ⟨_,hps⟩ := fourEdgeForest hl hp he
  exact lowAlternate hl ha hmiss hps

-- The P₄-free branches.
/-- The graph induced on Y has maximum degree at most one. -/
def isMatching (G : Graph n) (Y : VSet n) := ∀ y, Y y → degreeIn G Y y ≤ 1
/-- A three-vertex path and a vertex-disjoint edge inside Y. -/
def forkAndEdge (G : Graph n) (Y : VSet n) :=
  ∃ P Q, pathOn G Y P ∧ P.length = 3 ∧ pathOn G Y Q ∧ Q.length = 2 ∧ apart (verts P) (verts Q)
/-- Vertices of positive degree inside Y. -/
def active (G : Graph n) (Y : VSet n) : VSet n :=
  fun y => Y y ∧ 0 < degreeIn G Y y
/-- A three-vertex clique. -/
def triangle (G : Graph n) (B : VSet n) := card B = 3 ∧ clique G B

theorem noFourEdge {y : Fin n} (hx : Y x) (hy : Y y) (ha : adj G x y) :
    pathOn G Y [x,y] :=
  pathPrepend (pathSingleton G hy) rfl ha hx (by simp [adjNe ha])

theorem noFourFork {y z : Fin n} (hx : Y x) (hy : Y y) (hz : Y z)
    (ha : adj G x y) (hb : adj G y z) (hne : x ≠ z) : pathOn G Y [x,y,z] :=
  pathPrepend (noFourEdge hy hz hb) rfl ha hx (by simp [adjNe ha,hne])

theorem noFourStep {y z w : Fin n} (hp : ¬ hasPath G Y 4) (hx : Y x) (hy : Y y)
    (hz : Y z) (hw : Y w) (ha : adj G x y) (hb : adj G y z) (hc : adj G z w)
    (hne : y ≠ w) : x = z ∨ x = w := by
  apply Classical.byContradiction
  intro h
  have ht := noFourFork hy hz hw hb hc hne
  exact hp ⟨_,pathPrepend ht rfl ha hx (by simp [adjNe ha];grind),rfl⟩

theorem noFourCenter (hp : ¬ hasPath G Y 4) (hx : Y x)
    (hc : ∀ z, Y z → z ≠ x → adj G z x) : star G Y ∨ triangle G Y := by
  by_cases hs : independent G (without Y x)
  · exact .inl ⟨x,hx,hc,hs⟩
  obtain ⟨e,⟨⟨hy,hy'⟩,hz,hz'⟩,he⟩ : ∃ e, endsIn (without Y x) e ∧ G e :=
    Classical.byContradiction fun h => hs fun e h' he => h ⟨e,h',he⟩
  let y := e.val.1
  let z := e.val.2
  have hab : adj G y z := edgeAdj he
  have hay : adj G y x := hc _ hy hy'
  have haz : adj G z x := hc _ hz hz'
  have hmem (w : Fin n) : Y w ↔ w = x ∨ w = y ∨ w = z := by
    refine ⟨fun hw => ?_,by rintro (rfl|rfl|rfl) <;> assumption⟩
    by_cases h : w = x
    · exact .inl h
    exact .inr (noFourStep hp hw hx hy hz (hc w hw h) (adjSym hay) hab (Ne.symm hz'))
  right
  constructor
  · have hY : Y = verts [x,y,z] := by funext w; simp [verts,hmem]
    have hd : [x,y,z].Nodup := by
      simp [Ne.symm (adjNe hay),Ne.symm (adjNe haz),adjNe hab]
    rw [hY,cardList hd]
    rfl
  intro f hf
  have h1 := (hmem _).mp hf.1
  have h2 := (hmem _).mp hf.2
  have hn : f.val.1 ≠ f.val.2 := by have := f.property; omega
  have ha : adj G f.val.1 f.val.2 := by
    rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;> rw [h1,h2] at hn ⊢ <;>
      first | contradiction | assumption | apply adjSym;assumption
  exact edgeOfAdj ha _ (by simp [onEdges,edgeBetween,f.property])

-- The closed neighborhood of the middle vertex of a three-vertex path
-- is closed under adjacency whenever there is no four-vertex path.
theorem noFourClosed {y z : Fin n} (hp : ¬ hasPath G Y 4) (hx : Y x)
    (hy : Y y) (hz : Y z) (ha : adj G x y) (hb : adj G x z) (hne : y ≠ z)
    (i j : Fin n) (hi : i = x ∨ adj G i x) (hi' : Y i) (hj : Y j) (hij : adj G i j) :
    j = x ∨ adj G j x := by
  rcases hi with rfl|hi
  · exact .inr (adjSym hij)
  by_cases h : i = y
  · subst i
    rcases noFourStep hp hj hy hx hz (adjSym hij) hi hb hne with rfl|rfl
    · exact .inl rfl
    exact .inr (adjSym hb)
  rcases noFourStep hp hj hi' hx hy (adjSym hij) hi ha h with rfl|rfl
  · exact .inl rfl
  exact .inr (adjSym ha)

theorem noFourConnected (hp : ¬ hasPath G Y 4) (hg : connected G Y) :
    star G Y ∨ triangle G Y := by
  by_cases h : ∃ x y z, Y x ∧ Y y ∧ Y z ∧ adj G x y ∧ adj G x z ∧ y ≠ z
  · obtain ⟨x,y,z,hx,hy,hz,ha,hb,hne⟩ := h
    have hh : inside Y (fun i => i = x ∨ adj G i x) :=
      propagate hg hx (Or.inl rfl) (noFourClosed hp hx hy hz ha hb hne)
    exact noFourCenter hp hx (fun i hi hne => (hh i hi).resolve_left hne)
  obtain ⟨x,hx⟩ := hg.1
  have hh : inside Y (fun i => i = x ∨ adj G i x) := by
    refine propagate (T := fun i => i = x ∨ adj G i x) hg hx (Or.inl rfl) ?_
    intro i j hi hi' hj ha
    rcases hi with rfl|hi
    · exact .inr (adjSym ha)
    exact .inl (Classical.byContradiction fun hne => h ⟨i,j,x,hi',hj,hx,ha,hi,hne⟩)
  exact noFourCenter hp hx (fun i hi hne => (hh i hi).resolve_left hne)

theorem noFourNeighbor {y : Fin n} (ha : adj (induced G Y) x y) :
    Y y ∧ adj G x y := by
  obtain ⟨e,he,hg,hx,hy⟩ := ha
  exact ⟨by have := pairVertices he; grind,e,he,hg⟩

theorem noFourBranch (hm : ¬ isMatching G Y) :
    ∃ x y z, active G Y x ∧ Y y ∧ Y z ∧ adj G x y ∧ adj G x z ∧ y ≠ z := by
  obtain ⟨x,hx,hd⟩ : ∃ x, Y x ∧ ¬ degreeIn G Y x ≤ 1 :=
    Classical.byContradiction fun h => hm fun x hx =>
      Classical.byContradiction fun h' => h ⟨x,hx,h'⟩
  let N := neighbors (induced G Y) x
  change ¬ card N ≤ 1 at hd
  obtain ⟨y,hy⟩ := cardPos (S := N) (by omega)
  have := lowRemoveSize hy
  obtain ⟨z,hz,hne⟩ := cardPos (S := without N y) (by omega)
  obtain ⟨hy',ha⟩ := noFourNeighbor hy
  obtain ⟨hz',hb⟩ := noFourNeighbor hz
  exact ⟨x,y,z,⟨hx,show 0 < card N by omega⟩,hy',hz',ha,hb,Ne.symm hne⟩

theorem noFourClassification (hp : ¬ hasPath G Y 4) :
    (∀ B, component G Y B → card B = 1 ∨ star G B ∨ triangle G B) ∧
    (isMatching G Y ∨ forkAndEdge G Y ∨ star G (active G Y) ∨ triangle G (active G Y)) := by
  have hsub (S : VSet n) (hi : inside S Y) : ¬ hasPath G S 4 :=
    fun ⟨P,hp',hl⟩ => hp ⟨P,pathWiden hp' hi,hl⟩
  refine ⟨fun B hb => Or.inr (noFourConnected (hsub B hb.1) hb.2.1),?_⟩
  by_cases hm : isMatching G Y
  · exact .inl hm
  by_cases hf : forkAndEdge G Y
  · exact .inr (.inl hf)
  obtain ⟨x,y,z,hx,hy,hz,ha,hb,hne⟩ := noFourBranch hm
  right; right
  apply noFourCenter (hsub (active G Y) (fun _ h => h.1)) hx
  rintro j ⟨hj,hd⟩ hj'
  obtain ⟨i,hi⟩ := cardPos (S := neighbors (induced G Y) j) hd
  obtain ⟨hi',hij⟩ := noFourNeighbor hi
  by_cases h : i = x ∨ i = y ∨ i = z
  · have ht : i = x ∨ adj G i x := by
      rcases h with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (adjSym ha)
      exact .inr (adjSym hb)
    exact (noFourClosed hp hx.1 hy hz ha hb hne i j ht hi' hj (adjSym hij)).resolve_left hj'
  by_cases h' : j = y ∨ j = z
  · rcases h' with rfl|rfl
    · exact adjSym ha
    exact adjSym hb
  apply False.elim
  apply hf
  refine ⟨_,_,noFourFork hy hx.1 hz (adjSym ha) hb hne,rfl,noFourEdge hj hi' hij,rfl,?_⟩
  simp only [apart,verts,List.mem_cons,List.not_mem_nil]
  grind

/-- The vertex has at most one nonneighbor in U. -/
def gapReady (R : Graph n) (U : VSet n) (v : Fin n) :=
  ∀ a b, U a → U b → ¬adj R v a → ¬adj R v b → a = b

theorem lowGapReady (hl : LowVertex c G m x) (v : Fin n) :
    gapReady G (neighbors G x) v :=
  fun _ _ ha hb h1 h2 => lowUnique hl ha hb h1 h2

theorem padPieces {R : Graph n} {V W : VSet n} {ps : List (WalkList n)} {k s t : Nat}
    (hw : inside W V) (hn : s+t ≤ card W) (hp : pieces R V ps k s) :
    ∃ ts, pieces R V (ps++ts) (k+t) (s+t) ∧ ∀ P ∈ ts, ∃ v, P = [v] ∧ W v := by
  induction t with
  | zero => exact ⟨[],by simpa using hp,by simp⟩
  | succ t ih =>
    obtain ⟨ts,⟨hl,hs,hd,hp⟩,ht⟩ := ih (by omega)
    have hex : ∃ v, W v ∧ v ∉ (ps ++ ts).flatten := by
      apply Classical.byContradiction
      intro h
      have hc : inside W (verts (ps ++ ts).flatten) := by
        intro v hv
        exact Classical.byContradiction (fun h' => h ⟨v,hv,h'⟩)
      have := cardMono hc
      rw [cardList hd,hs] at this
      omega
    obtain ⟨v,hv,hout⟩ := hex
    refine ⟨ts++[[v]],?_,?_⟩
    · rw [← List.append_assoc]
      refine ⟨by simp only [List.length_append,List.length_singleton];simp at hl;omega,
        ?_,?_,?_⟩
      · rw [List.flatten_append,List.length_append,hs]
        rfl
      · rw [List.flatten_append]
        exact List.nodup_append.mpr ⟨hd,by simp,by
          intro a ha b hb
          have hb' : b = v := by simpa using hb
          exact fun h => hout ((h.trans hb') ▸ ha)⟩
      intro P hP
      rcases List.mem_append.mp hP with h|h
      · exact hp P h
      obtain rfl := List.mem_singleton.mp h
      exact pathSingleton R (hw v hv)
    intro P hP
    rcases List.mem_append.mp hP with h|h
    · exact ht P h
    exact ⟨v,List.mem_singleton.mp h,hv⟩

theorem gapOneLoss {R : Graph n} {U T D : VSet n} {v : Fin n}
    (hr : gapReady R U v) (ht : inside T U)
    (hd : ∀ z, T z → adj R v z → D z) : card T ≤ card D + 1 := by
  by_cases h : ∃ a, T a ∧ ¬adj R v a
  · obtain ⟨a,ha,hn⟩ := h
    have hh : inside (without T a) D := by
      intro b hb
      apply hd b hb.1
      exact Classical.byContradiction (fun h => hb.2 (hr b a (ht _ hb.1) (ht _ ha) h hn))
    have := cardMono hh
    have := removeOneCard ha
    omega
  have hh : inside T D := fun z hz =>
    hd z hz (Classical.byContradiction (fun he => h ⟨z,hz,he⟩))
  exact Nat.le_succ_of_le (cardMono hh)

theorem everyGapSize {R : Graph n} {U V : VSet n} {ps : List (WalkList n)} {s : Nat}
    (hu : card U = r) (hp : pieces R V ps (r+1) s)
    (ht : ∀ P ∈ ps, ∀ v, endpoint P v → gapReady R U v) :
    ∀ i, i < r → r-2 ≤ card (gap R U ps i) := by
  intro i hi
  have hl := hp.1
  have h1 := List.getElem?_eq_getElem (show i < ps.length by omega)
  have h2 := List.getElem?_eq_getElem (show i+1 < ps.length by omega)
  have hm := List.mem_of_getElem? h1
  have hn := List.mem_of_getElem? h2
  have ha := List.getLast?_eq_some_getLast (hp.2.2.2 _ hm).1
  have hb := List.head?_eq_some_head (hp.2.2.2 _ hn).1
  let a := ps[i].getLast (hp.2.2.2 _ hm).1
  let T : VSet n := fun z => U z ∧ adj R a z
  have h3 : card U ≤ card T+1 := gapOneLoss (ht _ hm _ (Or.inr ha))
    (fun _ h => h) (fun _ h h' => ⟨h,h'⟩)
  have h4 : card T ≤ card (gap R U ps i)+1 := gapOneLoss (ht _ hn _ (Or.inl hb))
    (fun _ h => h.1) (fun _ h h' => ⟨h.1,_,_,_,_,h1,h2,ha,hb,h.2,h'⟩)
  omega

theorem assemblyPad {R : Graph n} {U V W : VSet n}
    {A B C : WalkList n} {ps : List (WalkList n)} {k : Nat} {a b d e : Fin n}
    (hu : card U = r) (hw : inside W V) (hn : r+4 ≤ card W)
    (hr : ∀ v, W v → gapReady R U v)
    (hp : pieces R V (A::B::C::ps) k (k+3)) (hk : k ≤ r+1)
    (ht : ∀ P ∈ A::B::C::ps, ∀ v, endpoint P v → gapReady R U v)
    (ha : A.getLast? = some a) (hb : B.head? = some b)
    (hd : B.getLast? = some d) (he : C.head? = some e)
    (fa : full R U a) (fb : full R U b) (fc : full R U d ∨ full R U e) :
    ∃ qs, pieces R V qs (r+1) (r+4) ∧ goodGaps R U qs r := by
  obtain ⟨ts,hp',hs⟩ := padPieces (t := r+1-k) hw (by omega) hp
  rw [show k+(r+1-k) = r+1 by omega,show k+3+(r+1-k) = r+4 by omega] at hp'
  let qs := (A::B::C::ps) ++ ts
  have hall : ∀ P ∈ qs, ∀ v, endpoint P v → gapReady R U v := by
    intro P hP v hv
    rcases List.mem_append.mp hP with h|h
    · exact ht P h v hv
    obtain ⟨w,rfl,hw⟩ := hs P h
    have heq : w = v := by simpa [endpoint] using hv
    exact heq ▸ hr w hw
  have hlen := hp.1
  simp only [List.length_cons] at hlen
  have h0 : gap R U qs 0 = U := by
    funext z
    apply propext
    exact ⟨fun h => h.1,fun hz => ⟨hz,A,B,a,b,rfl,rfl,ha,hb,adjSym (fa z hz),adjSym (fb z hz)⟩⟩
  have h1 : card U ≤ card (gap R U qs 1)+1 := by
    rcases fc with f|f
    · apply gapOneLoss (ht C (by simp) e (Or.inl he)) (fun _ h => h)
      exact fun z hz h => ⟨hz,B,C,d,e,rfl,rfl,hd,he,adjSym (f z hz),h⟩
    apply gapOneLoss (ht B (by simp) d (Or.inr hd)) (fun _ h => h)
    exact fun z hz h => ⟨hz,B,C,d,e,rfl,rfl,hd,he,h,adjSym (f z hz)⟩
  refine ⟨qs,hp',everyGapSize hu hp' hall,0,1,by omega,by omega,by decide,?_,?_,?_⟩
  · rw [h0,hu];omega
  · omega
  rw [h0]
  funext z
  exact propext ⟨fun h => h.elim id (fun h => h.1),Or.inl⟩

theorem matchingSeparate (hm : isMatching G Y) {e f : Edge n}
    (he : induced G Y e) (hf : induced G Y f) (hne : e ≠ f)
    (v : Fin n) (hv : incident e v) (hw : incident f v) : False := by
  let N := neighbors (induced G Y) v
  have hv' : Y v := hv.elim (fun h => h.symm ▸ he.2.1) (fun h => h.symm ▸ he.2.2)
  have h1 : N (other v e) := ⟨e,by simp [recover hv],he⟩
  have h2 : N (other v f) := ⟨f,by simp [recover hw],hf⟩
  have hd : card N ≤ 1 := hm v hv'
  have hlow := lowRemoveSize h1
  by_cases h : other v f = other v e
  · have := recover hw
    rw [h,recover hv] at this
    exact hne (List.cons.inj this).1
  have hx : 0 < card (without N (other v e)) :=
    List.length_pos_of_mem (vertexMem.mpr ⟨h2,h⟩)
  omega

-- Charge a matching edge with a nonfull endpoint to one such endpoint.
theorem matchingBadBound (hm : isMatching G (outside X)) :
    size (fun e => induced G (outside X) e ∧ ¬ endsIn (full G X) e) ≤
      card (nonfull G X) := by
  let H : Graph n := fun e => induced G (outside X) e ∧ ¬ endsIn (full G X) e
  let f := fun e : Edge n => if full G X e.val.1 then e.val.2 else e.val.1
  have hf (e : Edge n) : incident e (f e) := by unfold f incident;split <;> simp
  have hi : ((edges H).map f).Nodup := by
    apply mappedDistinct (edgeListNodup _)
    intro e he g hg hh
    apply Classical.byContradiction
    intro hne
    exact matchingSeparate hm ((memEdges e).mp he).1 ((memEdges g).mp hg).1 hne _
      (hf e) (hh.symm ▸ hf g)
  have hh := lenSubset hi (r := vertices (nonfull G X)) (by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨_,h1,h2⟩,h⟩ := (memEdges _).mp he
    apply vertexMem.mpr
    unfold f
    split
    · rename_i h'
      exact ⟨h2,fun h3 => h ⟨h',h3⟩⟩
    exact ⟨h1,by assumption⟩)
  rw [List.length_map] at hh
  exact hh

theorem matchingThree (hm : isMatching G (outside X))
    (hc : countIn G (outside X) = 3 + card (nonfull G X)) :
    ∃ a b d e f g, [a,b,d,e,f,g].Nodup ∧
      (∀ v ∈ [a,b,d,e,f,g], outside X v ∧ full G X v) ∧
      adj G a b ∧ adj G d e ∧ adj G f g := by
  let H := induced G (outside X)
  let E : Graph n := fun e => H e ∧ endsIn (full G X) e
  let J : Graph n := fun e => H e ∧ ¬ endsIn (full G X) e
  have hs : size H = size E + size J :=
    splitSize _ _ _ (by unfold E J;grind) (by unfold E J;grind)
  have hb : size J ≤ card (nonfull G X) := matchingBadBound hm
  change size H = _ at hc
  have hlen : 3 ≤ (edges E).length := show 3 ≤ size E by omega
  have hn := edgeListNodup E
  have hmem : ∀ e ∈ edges E, E e := fun e h => (memEdges e).mp h
  generalize edges E = L at hlen hn hmem
  match L with
  | [] | [_] | [_,_] => simp at hlen
  | i::j::k::L =>
    have hi := hmem i (by simp)
    have hj := hmem j (by simp)
    have hk := hmem k (by simp)
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    let F (e : Edge n) := [e.val.1,e.val.2]
    have hd (e : Edge n) : (F e).Nodup := by
      have hne : e.val.1 ≠ e.val.2 := by have := e.property; omega
      simp [F,hne]
    have hd' {e f : Edge n} (he : E e) (hf : E f) (hne : e ≠ f) :
        ∀ a ∈ F e, ∀ b ∈ F f, a ≠ b := by
      rintro a ha _ hb rfl
      exact matchingSeparate hm he.1 hf.1 hne a
        (by simpa [F,incident] using ha) (by simpa [F,incident] using hb)
    have hN : (F i ++ (F j ++ F k)).Nodup := by
      refine List.nodup_append.mpr ⟨hd i,List.nodup_append.mpr
        ⟨hd j,hd k,hd' hj hk hn.2.1.1⟩,?_⟩
      intro a ha b hb
      rcases List.mem_append.mp hb with h|h
      · exact hd' hi hj hn.1.1 a ha b h
      exact hd' hi hk hn.1.2.1 a ha b h
    refine ⟨_,_,_,_,_,_,hN,?_,edgeAdj hi.1.1,edgeAdj hj.1.1,edgeAdj hk.1.1⟩
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨hi.1.2.1,hi.2.1⟩
    · exact ⟨hi.1.2.2,hi.2.2⟩
    · exact ⟨hj.1.2.1,hj.2.1⟩
    · exact ⟨hj.1.2.2,hj.2.2⟩
    · exact ⟨hk.1.2.1,hk.2.1⟩
    exact ⟨hk.1.2.2,hk.2.2⟩

theorem matchingAssembly (hl : LowVertex c G m x) (hm : isMatching G (outside (neighbors G x))) :
    assembly c (neighbors G x) (m-2) := by
  obtain ⟨_,hsize,_,hc,_⟩ := lowStructure hl
  obtain ⟨a,b,d,e,f,g,hd,hv,h1,h2,h3⟩ := matchingThree hm hc
  have hu : card (neighbors G x) = m-2 := hl.low
  have hp : pieces G (outside (neighbors G x)) [[a,b],[d,e],[f,g]] 3 (3+3) := by
    refine ⟨rfl,rfl,hd,?_⟩
    intro P hP
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hP
    rcases hP with rfl|rfl|rfl
    · exact noFourEdge (hv _ (by simp)).1 (hv _ (by simp)).1 h1
    · exact noFourEdge (hv _ (by simp)).1 (hv _ (by simp)).1 h2
    exact noFourEdge (hv _ (by simp)).1 (hv _ (by simp)).1 h3
  obtain ⟨qs,hq,hg⟩ := assemblyPad (W := outside (neighbors G x))
    (a := b) (b := d) (d := e) (e := f) hu (fun _ h => h) (by omega)
    (fun v _ => lowGapReady hl v) hp (by have := hl.trial.2.1; omega)
    (fun _ _ v _ => lowGapReady hl v) rfl rfl rfl rfl
    (hv b (by simp)).2 (hv d (by simp)).2 (.inl (hv e (by simp)).2)
  exact ⟨G,qs,hl.repr.1,hq,hg⟩

theorem forkPrepare (hf : forkAndEdge G (outside (neighbors G x))) :
    ∃ a b d e f, pathOn G (without (outside (neighbors G x)) x) [a,b,d] ∧
      pathOn G (without (outside (neighbors G x)) x) [e,f] ∧ [a,b,d,e,f].Nodup := by
  obtain ⟨P,Q,hp,h3,hq,h2,ha⟩ := hf
  obtain ⟨a,P,rfl⟩ := List.exists_cons_of_length_pos (l := P) (by omega)
  simp only [List.length_cons] at h3
  obtain ⟨b,P,rfl⟩ := List.exists_cons_of_length_pos (l := P) (by omega)
  simp only [List.length_cons] at h3
  obtain ⟨d,P,rfl⟩ := List.exists_cons_of_length_pos (l := P) (by omega)
  simp only [List.length_cons] at h3
  obtain rfl := List.eq_nil_of_length_eq_zero (l := P) (by omega)
  obtain ⟨e,Q,rfl⟩ := List.exists_cons_of_length_pos (l := Q) (by omega)
  simp only [List.length_cons] at h2
  obtain ⟨f,Q,rfl⟩ := List.exists_cons_of_length_pos (l := Q) (by omega)
  simp only [List.length_cons] at h2
  obtain rfl := List.eq_nil_of_length_eq_zero (l := Q) (by omega)
  have hab := indexAdj (i := 0) (x := a) (y := b) hp.2.2.2 hp.2.1 rfl rfl
  have hbd := indexAdj (i := 1) (x := b) (y := d) hp.2.2.2 hp.2.1 rfl rfl
  have hef := indexAdj (i := 0) (x := e) (y := f) hq.2.2.2 hq.2.1 rfl rfl
  have hn (u v : Fin n) (h : adj G u v) (hv : outside (neighbors G x) v) : u ≠ x :=
    fun he => hv (he ▸ h)
  have na := hn _ _ hab (hp.2.2.1 b (by simp [verts]))
  have nb := hn _ _ hbd (hp.2.2.1 d (by simp [verts]))
  have nd := hn _ _ (adjSym hbd) (hp.2.2.1 b (by simp [verts]))
  have ne := hn _ _ hef (hq.2.2.1 f (by simp [verts]))
  have nf := hn _ _ (adjSym hef) (hq.2.2.1 e (by simp [verts]))
  refine ⟨a,b,d,e,f,⟨hp.1,hp.2.1,?_,hp.2.2.2⟩,⟨hq.1,hq.2.1,?_,hq.2.2.2⟩,?_⟩
  · exact fun v hv => ⟨hp.2.2.1 _ hv,by simp [verts] at hv;grind⟩
  · exact fun v hv => ⟨hq.2.2.1 _ hv,by simp [verts] at hv;grind⟩
  exact List.nodup_append.mpr ⟨hp.2.1,hq.2.1,fun i hi _ hj h => ha i hi (h.symm ▸ hj)⟩

theorem forkNonfullBound (hl : LowVertex c G m x)
    (hp : ¬ hasPath G (outside (neighbors G x)) 4) :
    card (nonfull G (neighbors G x)) + 4 ≤ card (outside (neighbors G x)) := by
  let U := neighbors G x
  let V := outside U
  obtain ⟨_,hv,_,he,_,hx⟩ := lowStructure hl
  change m-2+5 ≤ card V at hv
  change countIn G V = 3 + card (nonfull G U) at he
  change degreeIn G V x = 0 at hx
  have hr := lowRemoveSize (Y := V) (x := x) (fun h => adjNe h rfl)
  have hc := lowRemoveCount G V x
  obtain ⟨v,hv'⟩ := cardPos (S := without V x) (by omega)
  obtain ⟨P,hP⟩ := getLongest G hv'
  have h3 : P.length ≤ 3 := by
    apply Nat.le_of_not_gt
    intro h
    exact hp (pathLengthDown (pathWiden hP.1 (fun _ h => h.1)) (by decide) h)
  have ho := egPath hP
  have hm := Nat.mul_le_mul_right (card (without V x)) h3
  change card (nonfull G U) + 4 ≤ card V
  omega

theorem forkAssembly (hl : LowVertex c G m x) (hp : ¬ hasPath G (outside (neighbors G x)) 4)
    (hf : forkAndEdge G (outside (neighbors G x))) :
    assembly c (neighbors G x) (m-2) := by
  apply Classical.byContradiction
  intro hn
  let U := neighbors G x
  let V := outside U
  let N := nonfull G U
  have hu : card U = m-2 := hl.low
  have hm := hl.trial.2.1
  have hv : m-2+5 ≤ card V := (lowStructure hl).2.1
  have hbound : card N + 4 ≤ card V := forkNonfullBound hl hp
  obtain ⟨a,b,d,e,f,hP,hQ,hd⟩ := forkPrepare hf
  have hr : pathOn G (without V x) [d,b,a] := pathReverse hP
  have hs : pathOn G (without V x) [f,e] := pathReverse hQ
  obtain ⟨z,hz,ha,he⟩ := lowFacing hl hn (y := a) (z := e) hP hQ rfl rfl hd rfl
  obtain ⟨w,hw,hd',hf'⟩ := lowFacing hl hn (y := d) (z := f) hr hs rfl rfl
    (by simp at hd ⊢;grind) rfl
  have na : N a := ⟨(hP.2.2.1 _ (by simp [verts])).1,fun h => ha (adjSym (h _ hz))⟩
  have nd : N d := ⟨(hP.2.2.1 _ (by simp [verts])).1,fun h => hd' (adjSym (h _ hw))⟩
  have ne : N e := ⟨(hQ.2.2.1 _ (by simp [verts])).1,fun h => he (adjSym (h _ hz))⟩
  have nf : N f := ⟨(hQ.2.2.1 _ (by simp [verts])).1,fun h => hf' (adjSym (h _ hw))⟩
  have h4 : 4 ≤ card N := by
    apply lenSubset (l := [a,d,e,f]) (r := vertices N) (by simp at hd ⊢;grind)
    intro v h
    rw [vertexMem]
    simp at h
    grind
  have h5 : 5 ≤ m := by
    have ht := hl.trial.1.2
    unfold pathStart pairStart at ht
    rw [ite_eq_right (show m ≠ 3 by omega)] at ht
    have hu' : card U + card V = n := cardOutside U
    omega
  have hy : ∃ y, V y ∧ y ≠ x ∧ y ≠ b ∧ full G U y := by
    apply Classical.byContradiction
    intro h
    have hh : card V ≤ (x::b::vertices N).length := by
      apply lenSubset (distinctVertices V)
      intro y hy
      have hV := vertexMem.mp hy
      by_cases h1 : y = x
      · exact List.mem_cons.mpr (Or.inl h1)
      by_cases h2 : y = b
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl h2))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (vertexMem.mpr ⟨hV,fun h3 => h ⟨y,hV,h1,h2,h3⟩⟩))
    change card V ≤ card N+1+1 at hh
    omega
  obtain ⟨y,hy,hyx,hyb,fy⟩ := hy
  have fx : full G U x := (lowStructure hl).2.2.2.2.1
  have hx : V x := fun h => adjNe h rfl
  have hp' : pieces G V [[y],[x],[a,b,d],[e,f]] 4 7 := by
    refine ⟨rfl,rfl,?_,?_⟩
    · have hnn : ¬N y := fun h => h.2 fy
      have hxx : ¬N x := fun h => h.2 fx
      have hbx := (hP.2.2.1 b (by simp [verts])).2
      change [y,x,a,b,d,e,f].Nodup
      simp at hd ⊢
      grind
    intro P h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · exact pathSingleton G hy
    · exact pathSingleton G hx
    · exact pathWiden hP (fun _ h => h.1)
    exact pathWiden hQ (fun _ h => h.1)
  obtain ⟨qs,hqs,hg⟩ := assemblyPad (W := V) (a := y) (b := x) (d := x) (e := a) hu
    (fun _ h => h) (by omega) (fun v _ => lowGapReady hl v) hp' (by omega)
    (fun _ _ v _ => lowGapReady hl v) rfl rfl rfl rfl fy fx (Or.inl fx)
  exact hn ⟨G,qs,hl.repr.1,hqs,hg⟩

theorem starFresh (B : VSet n) (L : WalkList n) (h : L.length < card B) :
    ∃ v, B v ∧ v ∉ L := by
  apply Classical.byContradiction
  intro hn
  have hs : card B ≤ L.length := lenSubset (distinctVertices B)
    (fun v hv => Classical.byContradiction (fun h => hn ⟨v,vertexMem.mp hv,h⟩))
  omega

theorem starFullFresh (G : Graph n) (U B : VSet n) (hb : inside B (outside U))
    (L : WalkList n) (h : L.length + card (nonfull G U) < card B) :
    ∃ v, B v ∧ v ∉ L ∧ full G U v := by
  obtain ⟨v,hv,hn⟩ := starFresh B (L ++ vertices (nonfull G U))
    (by rw [List.length_append];exact h)
  refine ⟨v,hv,fun h => hn (List.mem_append.mpr (Or.inl h)),?_⟩
  exact Classical.byContradiction (fun h =>
    hn (List.mem_append.mpr (Or.inr (vertexMem.mpr ⟨hb v hv,h⟩))))

theorem starDelete {V : VSet n} (v : Fin n) :
    card V ≤ card (without V v) + 1 := by
  by_cases h : V v
  · exact Nat.le_of_eq (removeOneCard h).symm
  have he : without V v = V := by
    funext x
    apply propext
    exact ⟨And.left,fun hx => ⟨hx,fun he => h (he ▸ hx)⟩⟩
  rw [he]
  omega

theorem starActiveEdges (G : Graph n) (V : VSet n) :
    countIn G V = countIn G (active G V) := by
  have he : induced G V = induced G (active G V) := by
    funext e
    apply propext
    refine ⟨fun h => ⟨h.1,⟨h.2.1,?_⟩,⟨h.2.2,?_⟩⟩,fun h => ⟨h.1,h.2.1.1,h.2.2.1⟩⟩
    · exact List.length_pos_of_mem (l := vertices (neighbors (induced G V) e.val.1))
        (vertexMem.mpr (edgeAdj h))
    exact List.length_pos_of_mem (l := vertices (neighbors (induced G V) e.val.2))
      (vertexMem.mpr (adjSym (edgeAdj h)))
  unfold countIn
  rw [he]

theorem swapKeeps {u v : Fin n} {e f : Edge n} (hr : rep c G) (hf : G f)
    (hc : c f = c e) (ha : adj G u v) (hn : f ∉ edgeBetween u v) :
    adj (swapIn c G e) u v := by
  obtain ⟨g,hg,h⟩ := ha
  exact ⟨g,hg,Or.inr ⟨h,fun he => hn (repInject hr.1 h hf (he.trans hc.symm) ▸ hg)⟩⟩

theorem swapGap {U : VSet n} {v : Fin n} (hr : rep c G) (e : Edge n)
    (hv : full G U v) : gapReady (swapIn c G e) U v := by
  intro a b ha hb h1 h2
  obtain ⟨f,hf,hc⟩ := hr.2 e
  have hg (z : Fin n) (hz : U z) (h : ¬adj (swapIn c G e) v z) : f ∈ edgeBetween v z :=
    Classical.byContradiction (fun hn => h (swapKeeps hr hf hc (adjSym (hv z hz)) hn))
  have hp := pairVertices (hg a ha h1)
  have hq := pairVertices (hg b hb h2)
  grind

-- A discarded edge can affect spokes or links into U at only one outside
-- vertex, once the center b has been fixed.
theorem swapException (hr : rep c G) (e : Edge n) (U : VSet n) (b : Fin n) :
    ∃ t, ∀ v, ¬ U v → v ≠ t → ∀ i, U i ∨ i = b → adj G v i → adj (swapIn c G e) v i := by
  obtain ⟨f,hf,hc⟩ := hr.2 e
  by_cases h : ∃ v i, ¬ U v ∧ (U i ∨ i = b) ∧ f ∈ edgeBetween v i
  · obtain ⟨t,j,ht,hj,he⟩ := h
    refine ⟨t,?_⟩
    intro v hv hn i hi ha
    apply swapKeeps hr hf hc ha
    intro h'
    have h1 := pairVertices he
    have h2 := pairVertices h'
    grind
  exact ⟨b,fun v hv _ i hi ha => swapKeeps hr hf hc ha (fun h' => h ⟨v,i,hv,hi,h'⟩)⟩

theorem fullGap {R : Graph n} {U : VSet n} {v : Fin n}
    (h : full R U v) : gapReady R U v :=
  fun a _ ha _ hn _ => False.elim (hn (adjSym (h a ha)))

/-- A feasible ordering of the outside paths for insertion of vertices from U. -/
def starOrder (R : Graph n) (U : VSet n) (r : Nat) :=
  ∃ ps, pieces R (outside U) ps (r+1) (r+4) ∧ goodGaps R U ps r

theorem starOrderFixed {R : Graph n} {U W : VSet n} {a b d x y z : Fin n}
    (hu : card U = r) (hr : 2 ≤ r) (hw : inside W (outside U))
    (hn : r+4 ≤ card W) (hh : ∀ v, W v → gapReady R U v)
    (hd : [d,b,a,x,y,z].Nodup) (ha : ¬ U a) (hb : ¬ U b) (hd' : ¬ U d)
    (hx : ¬ U x) (hy : ¬ U y) (hz : ¬ U z)
    (h1 : adj R d b) (h2 : adj R a b) (h3 : adj R x y)
    (fa : full R U a) (fx : full R U x) (fy : full R U y ∨ full R U z)
    (gd : gapReady R U d) (gy : gapReady R U y) (gz : gapReady R U z) :
    starOrder R U r := by
  have hnd := hd
  simp at hnd
  have hp : pieces R (outside U) [[d,b,a],[x,y],[z]] 3 6 := by
    refine ⟨rfl,rfl,hd,?_⟩
    intro P hP
    simp at hP
    rcases hP with rfl|rfl|rfl
    · have hp1 : pathOn R (outside U) [b,a] :=
        pathPrepend (pathSingleton R ha) rfl (adjSym h2) hb (by simp;grind)
      exact pathPrepend hp1 rfl h1 hd' (by simp;grind)
    · exact pathPrepend (pathSingleton R hy) rfl h3 hx (by simp;grind)
    exact pathSingleton R hz
  refine assemblyPad (a := a) (b := x) (d := y) (e := z) hu hw hn hh hp
    (by omega) ?_ rfl rfl rfl rfl fa fx fy
  intro P hP v hv
  have ga := fullGap fa
  have gx := fullGap fx
  simp at hP
  rcases hP with rfl|rfl|rfl <;> simp [endpoint] at hv <;> grind

theorem starOrderOrient {R : Graph n} {U W : VSet n} {a b d x y z : Fin n}
    (hu : card U = r) (hr : 2 ≤ r) (hw : inside W (outside U))
    (hn : r+4 ≤ card W) (hh : ∀ v, W v → gapReady R U v)
    (hd : [d,b,a,x,y,z].Nodup) (ha : ¬ U a) (hb : ¬ U b) (hd' : ¬ U d)
    (hx : ¬ U x) (hy : ¬ U y) (hz : ¬ U z)
    (h1 : adj R d b) (h2 : adj R a b) (h3 : adj R x y)
    (fa : full R U a) (fxy : full R U x ∨ full R U y)
    (fz : (full R U x ∧ full R U y) ∨ full R U z)
    (gd : gapReady R U d) (gx : gapReady R U x) (gy : gapReady R U y)
    (gz : gapReady R U z) : starOrder R U r := by
  rcases fxy with fx|fy
  · exact starOrderFixed hu hr hw hn hh hd ha hb hd' hx hy hz h1 h2 h3 fa fx
      (fz.imp And.right id) gd gy gz
  exact starOrderFixed hu hr hw hn hh (by simp at hd ⊢;grind) ha hb hd' hy hx hz h1 h2
    (adjSym h3) fa fy (fz.imp And.left id) gd gx gz

-- With three edges, choose y off the star. With more edges, one can
-- afford to remove a full leaf. Reserve two full leaves and a third spoke.
theorem starSpokes {U : VSet n} {b : Fin n}
    (ho : 7 ≤ card (outside U)) (hx : ¬U x) (hi : ¬active G (outside U) x)
    (he : countIn G (outside U) = 3 + card (nonfull G U))
    (hb : active G (outside U) b)
    (ha : ∀ v, active G (outside U) v → v ≠ b → adj G v b)
    (hs : independent G (without (active G (outside U)) b)) :
    ∃ y a z d, [d,b,a,x,y,z].Nodup ∧ ¬U y ∧ ¬U a ∧ ¬U z ∧ ¬U d ∧
      full G U y ∧ full G U a ∧ full G U z ∧ adj G a b ∧ adj G z b ∧ adj G d b := by
  let V := outside U
  let B := active G V
  let L := without B b
  let N := nonfull G U
  have hb' : B b := hb
  have hB : card B = 4 + card N := by
    have h1 : countIn G B = card B - 1 := starEdgeCount ⟨b,hb,ha,hs⟩
    rw [starActiveEdges] at he
    change countIn G B = 3 + card N at he
    omega
  have hL : card L = 3 + card N := by
    have h := removeOneCard hb'
    unfold L
    omega
  have hV : card B < card V := cardStrict (fun _ h => h.1) hx hi
  have hsel : ∃ y, V y ∧ y ≠ x ∧ y ≠ b ∧ full G U y ∧ 3 ≤ card (without L y) := by
    by_cases ho' : card N = 0
    · obtain ⟨y,hy,hn⟩ := starFresh V (x :: vertices B) (by
        change card B + 1 < card V
        change 7 ≤ card V at ho
        omega)
      have hn' : ¬B y := fun h => hn (List.mem_cons_of_mem _ (vertexMem.mpr h))
      have hf : full G U y := by
        apply Classical.byContradiction
        intro h
        have h' : 0 < card N := List.length_pos_of_mem (vertexMem.mpr ⟨hy,h⟩)
        omega
      refine ⟨y,hy,fun h => hn (List.mem_cons.mpr (Or.inl h)),fun h => hn' (h.symm ▸ hb'),hf,?_⟩
      have hle : card L ≤ card (without L y) := cardMono fun v h =>
        ⟨h,fun e => hn' (e ▸ h.1)⟩
      omega
    obtain ⟨y,hy,hn,hf⟩ := starFullFresh G U V (fun _ h => h) [x,b]
      (by change 2 + card N < card V;omega)
    simp at hn
    have h := starDelete (V := L) y
    exact ⟨y,hy,hn.1,hn.2,hf,by omega⟩
  obtain ⟨y,hy,hyx,hyb,fy,h3⟩ := hsel
  let M := without L y
  have hm : inside M V := fun _ h => h.1.1.1
  have hm' : 2 + card N ≤ card M := by
    have h := starDelete (V := L) y
    unfold M
    omega
  obtain ⟨a,ha',_,fa⟩ := starFullFresh G U M hm []
    (by change 0 + card N < card M;omega)
  obtain ⟨z,hz,hza,fz⟩ := starFullFresh G U M hm [a]
    (by change 1 + card N < card M;omega)
  obtain ⟨d,hd,hda⟩ := starFresh M [a,z] h3
  have hne (v : Fin n) (hv : M v) : v ≠ x ∧ v ≠ b ∧ v ≠ y :=
    ⟨fun h => hi (h ▸ hv.1.1),hv.1.2,hv.2⟩
  have hbne : b ≠ x := fun h => hi (h ▸ hb)
  refine ⟨y,a,z,d,?_,hy,hm _ ha',hm _ hz,hm _ hd,fy,fa,fz,
    ha _ ha'.1.1 ha'.1.2,ha _ hz.1.1 hz.1.2,ha _ hd.1.1 hd.1.2⟩
  have h1 := hne _ ha'
  have h2 := hne _ hz
  have h4 := hne _ hd
  simp at hza hda ⊢
  grind

theorem starFromSpokes (hl : LowVertex c G m x) {a b d y z : Fin n} {e : Edge n}
    (he : e ∈ edgeBetween x y) (hnd : [d,b,a,x,y,z].Nodup)
    (hb : ¬neighbors G x b) (hy : ¬neighbors G x y) (ha : ¬neighbors G x a)
    (hz : ¬neighbors G x z) (hd : ¬neighbors G x d)
    (fy : full G (neighbors G x) y) (fa : full G (neighbors G x) a)
    (fz : full G (neighbors G x) z)
    (h1 : adj G a b) (h2 : adj G z b) (h3 : adj G d b) :
    starOrder (swapIn c G e) (neighbors G x) (m-2) := by
  let U := neighbors G x
  let V := outside U
  let R := swapIn c G e
  have hu : card U = m-2 := hl.low
  have hr : 2 ≤ m-2 := by have := hl.trial.2.1;omega
  have hv : m-2+5 ≤ card V := (lowStructure hl).2.1
  have hx : ¬U x := fun h => adjNe h rfl
  have fx : full G U x := (lowStructure hl).2.2.2.2.1
  have hxy : adj R x y := ⟨e,he,Or.inl rfl⟩
  obtain ⟨t,ht⟩ := swapException hl.repr e U b
  have keep (v : Fin n) (hv : V v) (hn : v ≠ t) (hf : full G U v) : full R U v :=
    fun i hi => adjSym (ht _ hv hn i (Or.inl hi) (adjSym (hf _ hi)))
  have gap (v : Fin n) (hv : V v) (hn : v ≠ t) : gapReady R U v := by
    intro i j hi hj hni hnj
    exact lowUnique hl hi hj (fun h => hni (ht _ hv hn i (Or.inl hi) h))
      (fun h => hnj (ht _ hv hn j (Or.inl hj) h))
  have fxy : full R U x ∨ full R U y := by
    by_cases h : x = t
    · exact Or.inr (keep _ hy (by have := adjNe hxy;grind) fy)
    exact Or.inl (keep _ hx h fx)
  -- If xy is affected, z is a full singleton. Otherwise both ends of xy
  -- remain full, and the padding can avoid t entirely.
  by_cases h : t = x ∨ t = y
  · have all (v : Fin n) (hv : V v) : gapReady R U v := by
      by_cases hv' : v = t
      · rcases h with h|h
        · rw [hv',h];exact swapGap hl.repr e fx
        rw [hv',h];exact swapGap hl.repr e fy
      exact gap _ hv hv'
    have hn := hnd
    simp at hn
    exact starOrderOrient hu hr (W := V) (fun _ h => h) (by omega) all hnd ha hb hd hx hy hz
      (ht _ hd (by grind) _ (Or.inr rfl) h3) (ht _ ha (by grind) _ (Or.inr rfl) h1)
      hxy (keep _ ha (by grind) fa) fxy (Or.inr (keep _ hz (by grind) fz))
      (all _ hd) (all _ hx) (all _ hy) (all _ hz)
  let W := without V t
  have hw : m-2+4 ≤ card W := by have := starDelete (V := V) t;unfold W;omega
  have hh (v : Fin n) (hv : W v) : gapReady R U v := gap v hv.1 hv.2
  have fx' := keep x hx (fun he => h (Or.inl he.symm)) fx
  have fy' := keep y hy (fun he => h (Or.inr he.symm)) fy
  have hs : ∃ u w, [w,b,u,x,y].Nodup ∧ W u ∧ W w ∧ full G U u ∧ adj G u b ∧ adj G w b := by
    simp at hnd
    by_cases hn : a = t
    · exact ⟨z,d,by simp;grind,⟨hz,by grind⟩,⟨hd,by grind⟩,fz,h2,h3⟩
    by_cases hn' : d = t
    · exact ⟨a,z,by simp;grind,⟨ha,hn⟩,⟨hz,by grind⟩,fa,h1,h2⟩
    exact ⟨a,d,by simp;grind,⟨ha,hn⟩,⟨hd,hn'⟩,fa,h1,h3⟩
  obtain ⟨u,w,hnd,hu',hw',fu,h1',h3'⟩ := hs
  obtain ⟨j,hj,hjn⟩ := starFresh W [w,b,u,x,y] (by change 5 < card W;omega)
  have hl' : [w,b,u,x,y,j].Nodup := by simp at hnd hjn ⊢;grind
  exact starOrderFixed hu hr (W := W) (fun _ h => h.1) hw hh hl' hu'.1 hb hw'.1 hx hy hj.1
    (ht _ hw'.1 hw'.2 _ (Or.inr rfl) h3') (ht _ hu'.1 hu'.2 _ (Or.inr rfl) h1')
    hxy (keep _ hu'.1 hu'.2 fu) fx' (Or.inl fy') (hh _ hw') (fullGap fy') (hh _ hj)

theorem triangleExchange (hl : LowVertex c G m x)
    (hs : triangle G (active G (outside (neighbors G x)))) :
    let U := neighbors G x
    ∃ y e, ¬ U y ∧ full G U y ∧ e ∈ edgeBetween x y ∧
      starOrder (swapIn c G e) U (m-2) := by
  intro U
  let V := outside U
  let B := active G V
  have hu : card U = m-2 := hl.low
  have hr : 2 ≤ m-2 := by have := hl.trial.2.1;omega
  have hv : m-2+5 ≤ card V := (lowStructure hl).2.1
  have hx : V x := fun h => adjNe h rfl
  have hix : ¬B x := fun h => Nat.ne_of_gt h.2 (lowStructure hl).2.2.2.2.2
  have hc : card B = 3 := hs.1
  have hn : card (nonfull G U) = 0 := by
    have he : countIn G V = 3 + card (nonfull G U) := (lowStructure hl).2.2.2.1
    have hmax : countIn G B ≤ chooseTwo (card B) := by
      rw [← cliqueCount]
      exact sizeMono (fun _ h => h.2)
    rw [hc,show chooseTwo 3 = 3 by decide] at hmax
    have h1 : countIn G V = countIn G B := starActiveEdges G V
    omega
  have hf (v : Fin n) (hv : V v) : full G U v := by
    apply Classical.byContradiction
    intro h
    have : 0 < card (nonfull G U) := List.length_pos_of_mem (vertexMem.mpr ⟨hv,h⟩)
    omega
  obtain ⟨y,hy,hyn⟩ := starFresh V (x :: vertices B) (by change card B + 1 < card V;omega)
  obtain ⟨z,hz,hzn⟩ := starFresh V (x::y::vertices B)
    (by change card B + 1 + 1 < card V;omega)
  simp at hyn hzn
  obtain ⟨e,he⟩ := pairExists (Ne.symm hyn.1)
  have hem : e ∈ edgeBetween x y := by simp [he]
  refine ⟨y,e,hy,hf y hy,hem,?_⟩
  let R := swapIn c G e
  have hxy : adj R x y := ⟨e,hem,Or.inl rfl⟩
  have hgap (v : Fin n) (hv : V v) : gapReady R U v := swapGap hl.repr e (hf v hv)
  obtain ⟨f,hf',hcol⟩ := hl.repr.2 e
  -- The middle of the two-edge path avoids both ends of the discarded edge.
  obtain ⟨b,hb,hbn⟩ := starFresh B [f.val.1,f.val.2] (by change 2 < card B;omega)
  have hstar (v : Fin n) (hv : B v) (hne : v ≠ b) : adj R v b := by
    apply swapKeeps hl.repr hf' hcol
    · obtain ⟨g,hg⟩ := pairExists hne
      have hm : g ∈ edgeBetween v b := by simp [hg]
      refine ⟨g,hm,hs.2 _ ?_⟩
      change endsIn B g
      have := pairVertices hm
      unfold endsIn
      grind
    intro h
    exact hbn (by simpa [incident] using (pairEnds h).2.1)
  obtain ⟨t,ht⟩ := swapException hl.repr e U b
  have keep (v : Fin n) (hv : V v) (hne : v ≠ t) : full R U v :=
    fun i hi => adjSym (ht _ hv hne i (Or.inl hi) (adjSym (hf _ hv i hi)))
  obtain ⟨a,ha,han⟩ := starFresh B [b,t] (by change 2 < card B;omega)
  obtain ⟨d,hd,hdn⟩ := starFresh B [b,a] (by change 2 < card B;omega)
  simp at han hdn
  have hnd : [d,b,a,x,y,z].Nodup := by simp;grind
  have hf1 : full R U x ∨ full R U y := by
    by_cases h : x = t
    · exact Or.inr (keep y hy (by grind))
    exact Or.inl (keep x hx h)
  have hf2 : (full R U x ∧ full R U y) ∨ full R U z := by
    by_cases h : z = t
    · exact Or.inl ⟨keep x hx (by grind),keep y hy (by grind)⟩
    exact Or.inr (keep z hz h)
  exact starOrderOrient hu hr (W := V) (fun _ h => h) (by omega) hgap hnd ha.1 hb.1 hd.1
    hx hy hz (hstar d hd hdn.1) (hstar a ha han.1) hxy (keep a ha.1 han.2) hf1 hf2
    (hgap d hd.1) (hgap x hx) (hgap y hy) (hgap z hz)

theorem starTriangleAssembly (hl : LowVertex c G m x)
    (hs : star G (active G (outside (neighbors G x))) ∨
      triangle G (active G (outside (neighbors G x)))) :
    let U := neighbors G x
    ∃ y e ps, ¬ U y ∧ full G U y ∧ e ∈ edgeBetween x y ∧
      pieces (swapIn c G e) (outside U) ps (m-1) (m+2) ∧
      goodGaps (swapIn c G e) U ps (m-2) := by
  intro U
  have hm := hl.trial.2.1
  have hv : m-2+5 ≤ card (outside U) := (lowStructure hl).2.1
  have hgoal : ∃ y e, ¬ U y ∧ full G U y ∧ e ∈ edgeBetween x y ∧
      starOrder (swapIn c G e) U (m-2) := by
    rcases hs with ⟨b,hb,ha,hi⟩|ht
    · have hx : ¬U x := fun h => adjNe h rfl
      have hix : ¬active G (outside U) x :=
        fun h => Nat.ne_of_gt h.2 (lowStructure hl).2.2.2.2.2
      obtain ⟨y,a,z,d,hnd,hy,ha',hz,hd,fy,fa,fz,h1,h2,h3⟩ :=
        starSpokes (by omega) hx hix (lowStructure hl).2.2.2.1 hb ha hi
      have hne : x ≠ y := by simp at hnd;grind
      obtain ⟨e,he⟩ := pairExists hne
      have hem : e ∈ edgeBetween x y := by simp [he]
      exact ⟨y,e,hy,fy,hem,starFromSpokes hl hem hnd hb.1 hy ha' hz hd fy fa fz h1 h2 h3⟩
    exact triangleExchange hl ht
  obtain ⟨y,e,hy,fy,hem,ps,hp,hg⟩ := hgoal
  rw [show m-2+1=m-1 by omega,show m-2+4=m+2 by omega] at hp
  exact ⟨y,e,ps,hy,fy,hem,hp,hg⟩

theorem equalityMin (ht : equalityTrial c m) (hr : rep c G) (hg : connected G (allV n)) :
    m-1 ≤ minDeg G := by
  have hm := ht.2.1
  have hn := ht.1.1.2.1
  apply minLower (by omega)
  intro v
  have hc : ∃ y, adj G v y := by
    apply Classical.byContradiction
    intro h
    have hs := propagate hg (x := v) (T := fun z => z = v) trivial rfl
      (by rintro i j rfl _ _ ha; exact False.elim (h ⟨_,ha⟩))
    have hle : card (allV n) ≤ 1 :=
      lenSubset (distinctVertices _) (r := [v]) fun z _ => List.mem_singleton.mpr (hs z trivial)
    rw [cardAll] at hle;omega
  obtain ⟨y,hy⟩ := hc
  have hd := triangleLower ht hr hg hy
  have h' : common G v y < deg G v := cardStrict
    (fun _ h => h.1) (x := y) hy (fun h => adjNe h.2 rfl)
  apply Classical.byContradiction
  intro hlow
  have hl : LowVertex c G m v := ⟨ht,hr,hg,by omega⟩
  have hf := ht.1.1.2.2.2
  by_cases hp : hasPath G (outside (neighbors G v)) 4
  · exact hf (fourFinish hl hp)
  have he : card (neighbors G v) = m-2 := hl.low
  apply hf
  rw [show 2*m = 2*(m-2)+4 by omega]
  apply hallAssembly (by omega) he
  rcases (noFourClassification hp).2 with h|h|h
  · exact matchingAssembly hl h
  · exact forkAssembly hl hp h
  obtain ⟨_,e,ps,_,_,_,hc',hh⟩ := starTriangleAssembly hl h
  refine ⟨_,ps,(exchange hr e).1,?_,hh⟩
  rw [show m-2+1 = m-1 by omega,show m-2+4 = m+2 by omega]
  exact hc'

end
end Papers.arxiv_2612_35802
