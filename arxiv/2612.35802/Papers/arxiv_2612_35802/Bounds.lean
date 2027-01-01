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

public import Papers.arxiv_2612_35802.Vines

@[expose] public section

namespace Papers.arxiv_2612_35802

open Classical
noncomputable section
variable {n m : Nat}

/- Checked bounds used by §§3–4 and Appendix A.
   See Stability for FKLV Theorem 2.3 and Inputs for the unused citations. -/
variable {k p q r t : Nat} {G : Graph n} {S : VSet n} {c : Coloring n}

variable {X Y : VSet n} {x y : Fin n}

theorem removeOneCard (hx : X x) : card (without X x)+1 = card X := by
  have hd : (x :: vertices (without X x)).Nodup := by
    simp [without,distinctVertices]
  exact lenAgree hd (distinctVertices X) (by intro v;simp [without];grind)

theorem bipartLoseOne (G : Graph n) (ha : apart X Y) (hx : X x) :
    size (bipart G X Y) ≤ size (bipart G (without X x) Y) +
      card (n := n) (fun y => Y y ∧ adj G x y) := by
  let J : Graph n := fun e => bipart G X Y e ∧ incident e x
  let T : VSet n := fun y => Y y ∧ adj G x y
  have hj : subgraph J (fun e => incident e x ∧ T (other x e)) := by
    intro e h
    refine ⟨h.2,?_,?_⟩
    · have hy := ha _ hx
      have he := h.1.2
      have hi := h.2
      unfold incident at hi
      unfold other
      split <;> grind
    have hi := h.2
    have he := edgeAdj h.1.1
    unfold other
    split
    · rename_i hx
      rw [hx]
      exact he
    rename_i hx
    rw [hi.resolve_left hx]
    exact adjSym he
  have hs : size J ≤ size (n := n) (fun e => incident e x ∧ T (other x e)) :=
    lenSubset (edgeListNodup _) (fun e h => (memEdges e).mpr (hj e ((memEdges e).mp h)))
  rw [starCount x T (fun h => ha _ hx h.1)] at hs
  have hd : ∀ e, bipart G (without X x) Y e → ¬incident e x := by
    intro e h
    have hy := ha _ hx
    unfold bipart without at h
    unfold incident
    grind
  rw [splitSize (bipart G X Y) (bipart G (without X x) Y) J _
    (fun e h hh => hd e h hh.2)]
  · exact Nat.add_le_add_left hs _
  intro e
  unfold J bipart without incident
  grind

theorem bipartMax (G : Graph n) (ha : apart X Y) :
    size (bipart G X Y) ≤ card X*card Y := by
  generalize he : card X = k
  induction k generalizing X with
  | zero =>
    have h : edges (bipart G X Y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e hh
      have hx : ∃ x, X x := ((memEdges _).mp hh).2.elim
        (fun h => ⟨_,h.1⟩) (fun h => ⟨_,h.2⟩)
      obtain ⟨x,hx⟩ := hx
      have ht : 1 ≤ card X := lenSubset (l := [x]) (r := vertices X) (by simp)
        (by intro z hz;obtain rfl := List.mem_singleton.mp hz;exact vertexMem.mpr hx)
      omega
    simp [size,h]
  | succ k ih =>
    obtain ⟨x,hx⟩ := cardPos (S := X) (by omega)
    have hs := bipartLoseOne G ha hx
    have hu := cardMono (S := fun z => Y z ∧ adj G x z) (T := Y) (fun _ h => h.1)
    have h' := ih (X := without X x) (fun _ h => ha _ h.1) (by have := removeOneCard hx;omega)
    rw [Nat.succ_mul]
    omega

theorem bipartFlip (G : Graph n) (X Y : VSet n) :
    bipart G X Y = bipart G Y X := by
  funext e
  simp [bipart,Or.comm]

-- Delete one row and count its surviving edges exactly.
theorem fklvSplit (G : Graph n) (ha : apart X Y) (hx : X x) :
    size (bipart G X Y) = size (bipart G (without X x) Y) +
      card (n := n) (fun y => Y y ∧ adj G x y) := by
  let T : VSet n := fun y => Y y ∧ adj G x y
  have hy := ha _ hx
  change _ = _ + card T
  rw [← starCount x T (fun h => hy h.1)]
  apply splitSize
  · intro e
    constructor
    · intro h
      by_cases hi : incident e x
      · refine Or.inr ⟨hi,?_,⟨e,by simp [recover hi],h.1⟩⟩
        have he := h.2
        unfold incident at hi
        unfold other
        split <;> grind
      left
      unfold incident at hi
      unfold bipart without at *
      grind
    rintro (h|⟨hi,hY,ha⟩)
    · unfold bipart without at *
      grind
    refine ⟨edgeOfAdj ha e (by simp [onEdges,recover hi]),?_⟩
    unfold incident at hi
    unfold other at hY
    split at hY <;> grind
  intro e h h'
  have := h'.1
  unfold incident at this
  unfold bipart without at h
  grind

theorem fklvFull (ha : apart X Y) (hf : ∀ u v, X u → Y v → adj G u v) :
    size (bipart G X Y) = card X * card Y := by
  generalize he : card X = k
  induction k generalizing X with
  | zero =>
    have := bipartMax G ha
    rw [he,Nat.zero_mul] at this
    omega
  | succ k ih =>
    obtain ⟨x,hx⟩ := cardPos (S := X) (by omega)
    have hx' := removeOneCard hx
    have hh : (fun v => Y v ∧ adj G x v) = Y := by
      exact funext fun v => propext ⟨And.left, fun h => ⟨h,hf x v hx h⟩⟩
    rw [fklvSplit G ha hx,hh,Nat.succ_mul]
    rw [ih (X := without X x) (fun _ h => ha _ h.1) (fun _ _ h => hf _ _ h.1) (by omega)]

-- Discard a row with a missing edge whenever possible. This preserves the
-- strict threshold in the form (t - 1) times the row count plus four.
theorem fklvTrim (ht : 4 ≤ t) (ha : apart X Y) (hy : card Y = t) (hx : t+1 ≤ card X)
    (he : (t-1)*card X + 4 ≤ size (bipart G X Y)) :
    ∃ T, inside T X ∧ card T = t+1 ∧ t*(t+1) ≤ size (bipart G T Y) + (t-3) := by
  generalize hm : card X - (t+1) = k
  induction k generalizing X with
  | zero =>
    have hh : card X = t+1 := by omega
    refine ⟨X,fun _ h => h,hh,?_⟩
    rw [hh] at he
    have hv : t*(t+1) = (t-1)*(t+1)+(t+1) := by
      conv => lhs;lhs;rw [show t = t-1+1 by omega]
      rw [Nat.succ_mul]
    omega
  | succ k ih =>
    obtain ⟨x,hx',h⟩ : ∃ x, X x ∧ ((∃ y, Y y ∧ ¬adj G x y) ∨
        ∀ u v, X u → Y v → adj G u v) := by
      by_cases h : ∃ x y, X x ∧ Y y ∧ ¬adj G x y
      · obtain ⟨x,y,hx,hy,h⟩ := h
        exact ⟨x,hx,.inl ⟨y,hy,h⟩⟩
      obtain ⟨x,hx⟩ := cardPos (S := X) (by omega)
      exact ⟨x,hx,.inr (fun u v hu hv => Classical.byContradiction fun hn => h ⟨u,v,hu,hv,hn⟩)⟩
    have ha' : apart (without X x) Y := fun _ h => ha _ h.1
    have hs := removeOneCard hx'
    have he' : (t-1)*card (without X x)+4 ≤ size (bipart G (without X x) Y) := by
      rcases h with ⟨y,hy',hn⟩|h
      · have hlt := cardStrict (S := fun y => Y y ∧ adj G x y)
          (fun _ h => h.1) hy' (fun h => hn h.2)
        rw [fklvSplit G ha hx',← hs,Nat.mul_succ] at he
        omega
      rw [fklvFull ha' (fun u v hu hv => h u v hu.1 hv),hy,Nat.mul_comm (card (without X x)) t]
      conv => rhs;lhs;rw [show t = t-1+1 by omega]
      rw [Nat.succ_mul]
      omega
    obtain ⟨T,hi,hT,hd⟩ := ih ha' (by omega) he' (by omega)
    exact ⟨T,fun _ h => (hi _ h).1,hT,hd⟩

theorem fklvDense (ht : 4 ≤ t) (hn : 2*t+1 ≤ card S) (hh : inH G S (2*t+1) t)
    (he : h (card S) (2*t+1) (t-1) < countIn G S) :
    nearBipartite G S t (t+1) (t-3) := by
  obtain ⟨A,B,hab,hbs,ha,hb,hg⟩ := hh
  let X := diffV S A
  have hi : inside A S := fun v h => hbs v (hab v h)
  have hd : apart X A := fun _ h => h.2
  have hx : card X + t = card S := by
    have h1 := disjointCard hd (fun _ h => h.1) hi
    have h2 := lenSubset (distinctVertices S) (r := vertices X ++ vertices A) (by
      intro v hv
      rw [List.mem_append,vertexMem,vertexMem]
      by_cases h : A v
      · exact Or.inr h
      exact Or.inl ⟨vertexMem.mp hv,h⟩)
    rw [List.length_append] at h2
    change card S ≤ card X + card A at h2
    omega
  have hm (e : Edge n) (h : induced G S e) : meets A e := by
    rcases hg _ h with h|h
    · apply Classical.byContradiction
      intro hm
      have h1 : ¬ A e.val.1 := fun h => hm (.inl h)
      have h2 : ¬ A e.val.2 := fun h => hm (.inr h)
      have he : e.val.2 ≠ e.val.1 := by have := e.property;omega
      have hle : card A < card (without B e.val.1) :=
        cardStrict (fun _ h => ⟨hab _ h,fun hh => h1 (hh ▸ h)⟩) ⟨h.2,he⟩ h2
      have := removeOneCard h.1
      omega
    exact h
  have hbound : countIn G S ≤ chooseTwo t + size (bipart G X A) := by
    have h := lenSubset (edgeListNodup (induced G S))
        (r := edges (endsIn A) ++ edges (bipart G X A)) (by
      intro e he
      have h := (memEdges _).mp he
      have h' := hm _ h
      simp only [List.mem_append,memEdges,bipart,X,diffV,endsIn]
      unfold meets at h'
      unfold induced endsIn at h
      grind)
    rw [List.length_append] at h
    rw [← ha,← cliqueCount]
    exact h
  have hnum : (t-1)*card X+4 ≤ size (bipart G X A) := by
    unfold h at he
    rw [show 2*t+1-(t-1) = t+1+1 by omega,nextChoose,nextChoose,
      show card S+(t-1)-(2*t+1) = card X-2 by omega] at he
    have hmul : (t-1)*card X = (t-1)*(card X-2)+(t-1)+(t-1) := by
      conv => lhs;rhs;rw [show card X = (card X-2)+1+1 by omega]
      rw [Nat.mul_succ,Nat.mul_succ]
    omega
  obtain ⟨T,hT,hcard,hg⟩ := fklvTrim ht hd ha (by omega) hnum
  refine ⟨A,T,hi,fun i h => (hT i h).1,fun i h h' => (hT i h').2 h,ha,hcard,?_⟩
  rwa [bipartFlip]

theorem fklvRow (ha : apart X Y) (hx : X x)
    (hd : card X * card Y ≤ size (bipart G X Y) + k) :
    card Y ≤ card (n := n) (fun v => Y v ∧ adj G x v) + k ∧
    card (without X x) * card Y ≤ size (bipart G (without X x) Y) + k ∧
    ((∀ v, Y v → adj G x v) ∨
      card (without X x) * card Y + 1 ≤ size (bipart G (without X x) Y) + k) := by
  have hv := cardMono (S := fun v => Y v ∧ adj G x v) (T := Y) (fun _ h => h.1)
  have hm := bipartMax G (X := without X x) (Y := Y) (fun _ h => ha _ h.1)
  rw [fklvSplit G ha hx,← removeOneCard hx,Nat.succ_mul] at hd
  refine ⟨by omega,by omega,?_⟩
  by_cases hf : ∀ v, Y v → adj G x v
  · exact .inl hf
  obtain ⟨v,hv⟩ := Classical.not_forall.mp hf
  have hlt := cardStrict (S := fun v => Y v ∧ adj G x v) (T := Y)
    (fun _ h => h.1) (x := v) (Classical.byContradiction (fun h => hv (fun h' => False.elim (h h'))))
    (fun h => hv (fun _ => h.2))
  exact .inr (by omega)

theorem fklvCol (ha : apart X Y) (hy : Y y)
    (hd : card X * card Y ≤ size (bipart G X Y) + k) :
    card X ≤ card (n := n) (fun v => X v ∧ adj G y v) + k ∧
    card X * card (without Y y) ≤ size (bipart G X (without Y y)) + k ∧
    ((∀ v, X v → adj G y v) ∨
      card X * card (without Y y) + 1 ≤ size (bipart G X (without Y y)) + k) := by
  rw [Nat.mul_comm,bipartFlip] at hd
  have h := fklvRow (fun i h h' => ha i h' h) hy hd
  rwa [Nat.mul_comm (card X),bipartFlip]

theorem fklvStep (ha : apart X Y) (hx : X x) (hy : card Y = k)
    (hd : card X * card Y ≤ size (bipart G X Y) + (k-2)) (hk : 2 ≤ k) :
    ∃ w, Y w ∧ adj G x w ∧ card (without X x) * card (without Y w) ≤
      size (bipart G (without X x) (without Y w)) + (k-1-2) := by
  obtain ⟨h1,h2,h3⟩ := fklvRow ha hx hd
  obtain ⟨b,hb,hxb⟩ := cardPos (S := fun v => Y v ∧ adj G x v) (by omega)
  have ha' : apart (without X x) Y := fun _ h => ha _ h.1
  rcases h3 with h3|h3
  · by_cases hf : ∀ w v, Y w → without X x v → adj G w v
    · refine ⟨b,hb,hxb,?_⟩
      rw [fklvFull (X := without X x) (Y := without Y b)
        (fun _ h h' => ha' _ h h'.1) (fun v w hv hw => adjSym (hf w v hw.1 hv))]
      omega
    obtain ⟨w,hw⟩ := Classical.not_forall.mp hf
    obtain ⟨v,hv⟩ := Classical.not_forall.mp hw
    have hw : Y w := Classical.byContradiction fun h => hv (fun h' => False.elim (h h'))
    refine ⟨w,hw,h3 w hw,?_⟩
    rcases (fklvCol ha' hw h2).2.2 with h|h
    · exact False.elim (hv (fun _ => h v))
    omega
  have h' : card (without X x) * card Y ≤ size (bipart G (without X x) Y) + (k-1-2) := by omega
  exact ⟨b,hb,hxb,(fklvCol ha' hb h').2.1⟩

-- In a (k+1)-by-k graph missing at most k-2 edges, prescribe two distinct
-- endpoints on the larger side. Delete the first vertex and a suitable neighbor.
theorem fklvPath (ha : apart X Y) (hx : X x) (hy : X y) (hne : x ≠ y)
    (hX : card X = k+1) (hY : card Y = k)
    (hd : card X * card Y ≤ size (bipart G X Y) + (k-2)) :
    ∃ P, pathOn G (unionV X Y) P ∧ P.head? = some x ∧ P.getLast? = some y ∧
      P.length = 2*k+1 := by
  induction k generalizing X Y x with
  | zero =>
    have h1 : card (without X x) < card X := cardStrict (fun _ h => h.1) hx (fun h => h.2 rfl)
    have h2 : card (without X x) ≥ 1 := lenSubset (l := [y]) (r := vertices (without X x))
      (by simp) (by intro i hi;obtain rfl := List.mem_singleton.mp hi;exact vertexMem.mpr ⟨hy,hne.symm⟩)
    omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨b,hb⟩ := cardPos (S := Y) (by omega)
      have hh : ∀ v, X v → adj G b v := by
        rcases (fklvCol ha hb hd).2.2 with h|h
        · exact h
        have hmax := bipartMax G (Y := without Y b) (X := X) (fun _ h h' => ha _ h h'.1)
        omega
      have h1 : b ≠ y := fun he => ha _ hy (he ▸ hb)
      have h2 : x ≠ b := fun he => ha _ hx (he.symm ▸ hb)
      have hp := pathSingleton G (show unionV X Y y from Or.inl hy)
      have hq := pathPrepend hp rfl (hh _ hy) (Or.inr hb) (by simp [h1])
      exact ⟨_,pathPrepend hq rfl (adjSym (hh _ hx)) (Or.inl hx) (by simp [h2,hne]),rfl,rfl,rfl⟩
    obtain ⟨b,hb,hxb,hd'⟩ := fklvStep ha hx hY hd (by omega)
    have hdeg := (fklvCol ha hb hd).1
    obtain ⟨z,hz,hbz,hzx,hzy⟩ : ∃ z, X z ∧ adj G b z ∧ z ≠ x ∧ z ≠ y := by
      apply Classical.byContradiction
      intro hn
      have hle : card (n := n) (fun v => X v ∧ adj G b v) ≤ 2 := by
        apply lenSubset (distinctVertices _) (r := [x,y])
        intro i hi
        have h := vertexMem.mp hi
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Classical.byContradiction fun h' =>
          hn ⟨i,h.1,h.2,fun he => h' (.inl he),fun he => h' (.inr he)⟩
      omega
    have hx' := removeOneCard hx
    have hb' := removeOneCard hb
    have ha' : apart (without X x) (without Y b) := fun _ h h' => ha _ h.1 h'.1
    obtain ⟨P,hp,hh,hl,hpl⟩ := ih ha' ⟨hz,hzx⟩ ⟨hy,hne.symm⟩ hzy (by omega) (by omega) hd'
    have hp' := pathWiden hp (T := unionV X Y) (fun _ h =>
      h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    have nx : x ∉ P :=
      fun h => (hp.2.2.1 _ h).elim (fun h => h.2 rfl) (fun h => ha _ hx h.1)
    have nb : b ∉ P :=
      fun h => (hp.2.2.1 _ h).elim (fun h => ha _ h.1 hb) (fun h => h.2 rfl)
    have hq := pathPrepend hp' hh hbz (Or.inr hb) nb
    refine ⟨_,pathPrepend hq rfl hxb (Or.inl hx) (by simp [adjNe hxb,nx]),rfl,?_,by simp;omega⟩
    rw [List.getLast?_cons_of_ne_nil hq.1,List.getLast?_cons_of_ne_nil hp.1,hl]

theorem fklvBetween (ht : 4 ≤ t) (ha : apart X Y) (hx : X x) (hy : X y) (hne : x ≠ y)
    (hs : (card X = t+1 ∧ card Y = t-1) ∨ (card X = t ∧ card Y = t))
    (hd : card X * card Y ≤ size (bipart G X Y) + (t-3)) :
    ∃ P, pathOn G (unionV X Y) P ∧ P.head? = some x ∧ P.getLast? = some y ∧
      P.length = 2*t-1 := by
  have hgoal {A B : VSet n} (ha' : apart A B) (haX : inside A X) (hbY : inside B Y)
      (hx' : A x) (hy' : A y) (hc : card A = t) (hb : card B = t-1)
      (hd' : card A * card B ≤ size (bipart G A B) + (t-3)) :
      ∃ P, pathOn G (unionV X Y) P ∧ P.head? = some x ∧ P.getLast? = some y ∧
        P.length = 2*t-1 := by
    obtain ⟨P,hp,h1,h2,hl⟩ := fklvPath ha' hx' hy' hne (by omega) hb hd'
    exact ⟨P,pathWiden hp (fun i h => h.imp (haX i) (hbY i)),h1,h2,by omega⟩
  rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hh := removeOneCard hx
    have hh' := removeOneCard (X := without X x) (x := y) ⟨hy,hne.symm⟩
    obtain ⟨z,hz,hzy⟩ := cardPos (S := without (without X x) y) (by omega)
    have := removeOneCard hz.1
    exact hgoal (A := without X z) (B := Y) (fun _ h => ha _ h.1) (fun _ h => h.1)
      (fun _ h => h) ⟨hx,hz.2.symm⟩ ⟨hy,hzy.symm⟩ (by omega) h2 (fklvRow ha hz.1 hd).2.1
  obtain ⟨z,hz⟩ := cardPos (S := Y) (by omega)
  have := removeOneCard hz
  exact hgoal (A := X) (B := without Y z) (fun _ h h' => ha _ h h'.1) (fun _ h => h)
    (fun _ h => h.1) hx hy h1 (by omega) (fklvCol ha hz hd).2.1

theorem fklvApartContract (G : Graph n) (x y : Fin n) (hx : ¬ X x) (hy : ¬ Y x)
    (h1 : ¬ X y) (h2 : ¬ Y y) :
    bipart (contract G x y) X Y = bipart G X Y := by
  funext e
  unfold bipart contract incident
  apply propext
  grind

theorem fklvNeighbor {v : Fin n} (h : adj (contract G x y) x v) :
    adj G x v ∨ adj G y v := by
  obtain ⟨e,he,_,h⟩ := h
  rcases h with h|⟨ha,h⟩|⟨ha,h⟩
  · exact .inl ⟨e,he,h⟩
  · right
    have hh : e.val.2 = v := by have := e.property; have := pairVertices he;grind
    exact hh ▸ h
  right
  have hh : e.val.1 = v := by have := e.property; have := pairVertices he;grind
  exact hh ▸ adjSym h

theorem fklvUnsplit (ht : 4 ≤ t) (he : adj G x y) (hy : S y)
    (hc : circBelow G S (2*t+1)) (ha : apart X Y)
    (hX : inside X (without S y)) (hY : inside Y (without S y))
    (hx : X x) (hs : (card X = t ∧ card Y = t+1) ∨ (card X = t+1 ∧ card Y = t))
    (hd : card X * card Y ≤ size (bipart (contract G x y) X Y) + (t-3)) :
    ∃ w, (w = x ∨ w = y) ∧ ∀ v, Y v → adj (contract G x y) x v → adj G w v := by
  by_cases h : ∀ v, Y v → adj (contract G x y) x v → adj G x v
  · exact ⟨x,.inl rfl,h⟩
  by_cases h' : ∀ v, Y v → adj (contract G x y) x v → adj G y v
  · exact ⟨y,.inr rfl,h'⟩
  obtain ⟨v,hv⟩ := Classical.not_forall.mp h
  obtain ⟨u,hu⟩ := Classical.not_forall.mp h'
  have hv' : Y v := Classical.byContradiction fun hn => hv fun h => False.elim (hn h)
  have hu' : Y u := Classical.byContradiction fun hn => hu fun h => False.elim (hn h)
  have hva : adj (contract G x y) x v :=
    Classical.byContradiction fun hn => hv fun _ h => False.elim (hn h)
  have hua : adj (contract G x y) x u :=
    Classical.byContradiction fun hn => hu fun _ h => False.elim (hn h)
  have hyv := (fklvNeighbor hva).resolve_left (fun h => hv fun _ _ => h)
  have hxu := (fklvNeighbor hua).resolve_right (fun h => hu fun _ _ => h)
  have hne : u ≠ v := fun h => hv fun _ _ => h ▸ hxu
  have hrow := (fklvRow ha hx hd).2.1
  have hxy := ha _ hx
  have hx' : ¬ X y := fun h => (hX _ h).2 rfl
  have hy' : ¬ Y y := fun h => (hY _ h).2 rfl
  rw [fklvApartContract G x y (fun h => h.2 rfl) hxy (fun h => hx' h.1) hy',
    Nat.mul_comm,bipartFlip] at hrow
  have := removeOneCard hx
  obtain ⟨P,hp,hh,hl,hpl⟩ := fklvBetween ht (Y := without X x)
    (fun _ h h' => ha _ h'.1 h) hu' hv' hne (by omega) hrow
  have hp' : pathOn G S P := pathWiden hp (fun _ h =>
    h.elim (fun h => (hY _ h).1) (fun h => (hX _ h.1).1))
  have nx : x ∉ P := fun h => (hp.2.2.1 _ h).elim hxy (fun h => h.2 rfl)
  have ny : y ∉ P := fun h => (hp.2.2.1 _ h).elim hy' (fun h => hx' h.1)
  have hq := pathPrepend hp' hh hxu (hX _ hx).1 nx
  have hr := pathPrepend hq rfl (adjSym he) hy (by simp [Ne.symm (adjNe he),ny])
  have hlast : (y::x::P).getLast? = some v := by
    rw [List.getLast?_cons_of_ne_nil hq.1,List.getLast?_cons_of_ne_nil hp.1,hl]
  have hcycle : cycleOn G S (y::x::P) := by
    refine ⟨by simp;omega,hr.2.1,hr.2.2.1,?_⟩
    exact linkJoin (P := y::x::P) (Q := [y]) hr.2.2.2 (pathSingleton G hy).2.2.2
      hlast rfl (adjSym hyv)
  have hlt := hc _ hcycle
  simp only [List.length_cons] at hlt
  omega

theorem fklvRestore (ht : 4 ≤ t) (he : adj G x y) (hy : S y)
    (hc : circBelow G S (2*t+1)) (ha : apart X Y)
    (hX : inside X (without S y)) (hY : inside Y (without S y))
    (hx : X x) (hs : (card X = t ∧ card Y = t+1) ∨ (card X = t+1 ∧ card Y = t))
    (hd : card X * card Y ≤ size (bipart (contract G x y) X Y) + (t-3)) :
    ∃ A, inside A S ∧ apart A Y ∧ card A = card X ∧
      card X * card Y ≤ size (bipart G A Y) + (t-3) := by
  obtain ⟨w,hw,hv⟩ := fklvUnsplit ht he hy hc ha hX hY hx hs hd
  let A : VSet n := fun i => without X x i ∨ i = w
  have hw' : S w := hw.elim (fun h => h.symm ▸ (hX _ hx).1) (fun h => h.symm ▸ hy)
  have h1 : ¬ X y := fun h => (hX _ h).2 rfl
  have h2 : ¬ Y y := fun h => (hY _ h).2 rfl
  have h3 : ¬ Y w := fun h => hw.elim (fun h' => ha _ hx (h' ▸ h)) (fun h' => h2 (h' ▸ h))
  have hi : inside A S :=
    fun _ h => h.elim (fun h => (hX _ h.1).1) (fun h => h.symm ▸ hw')
  have ha' : apart A Y :=
    fun _ h h' => h.elim (fun h => ha _ h.1 h') (fun h => h3 (h ▸ h'))
  have hwA : A w := Or.inr rfl
  have hwX : ¬ without X x w :=
    fun h => hw.elim h.2 (fun h' => h1 (h' ▸ h.1))
  have hA : without A w = without X x := by
    apply funext
    intro v
    exact propext ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨Or.inl h,fun he => hwX (he ▸ h)⟩⟩
  have hcard := removeOneCard hwA
  rw [hA,removeOneCard hx] at hcard
  refine ⟨A,hi,ha',hcard.symm,?_⟩
  have hle : card (n := n) (fun v => Y v ∧ adj (contract G x y) x v) ≤
      card (n := n) (fun v => Y v ∧ adj G w v) := cardMono fun _ h => ⟨h.1,hv _ h.1 h.2⟩
  rw [fklvSplit _ ha hx,fklvApartContract G x y (fun h => h.2 rfl)
    (ha _ hx) (fun h => h1 h.1) h2] at hd
  rw [fklvSplit G ha' hwA,hA]
  omega

-- The proof needs only the circumference hypothesis to rule out a split neighborhood.
-- The additional hypotheses record the original contraction setup.
theorem fklvLift (ht : 4 ≤ t) {x y : Fin n} (_hx : S x) (hy : S y) (he : adj G x y)
    (_h1 : twoConnected G S) (_h2 : twoConnected (contract G x y) (without S y))
    (hc : circBelow G S (2*t+1))
    (hb : nearBipartite (contract G x y) (without S y) t (t+1) (t-3)) :
    nearBipartite G S t (t+1) (t-3) := by
  obtain ⟨X,Y,hX,hY,ha,hx',hy',hd⟩ := hb
  have hi : inside X S := fun i h => (hX i h).1
  have hj : inside Y S := fun i h => (hY i h).1
  by_cases hu : X x
  · rw [← show card X * card Y = t*(t+1) by rw [hx',hy']] at hd
    obtain ⟨A,hA,ha',hA',hd'⟩ := fklvRestore ht he hy hc ha hX hY hu (.inl ⟨hx',hy'⟩) hd
    rw [hx',hy'] at hd'
    exact ⟨A,Y,hA,hj,ha',hA'.trans hx',hy',hd'⟩
  by_cases hv : Y x
  · rw [← show card X * card Y = t*(t+1) by rw [hx',hy'],Nat.mul_comm,bipartFlip] at hd
    obtain ⟨B,hB,ha',hB',hd'⟩ := fklvRestore ht he hy hc (fun i h h' => ha i h' h)
      hY hX hv (.inr ⟨hy',hx'⟩) hd
    rw [Nat.mul_comm,bipartFlip,hx',hy'] at hd'
    exact ⟨X,B,hi,hB,fun i h h' => ha' i h' h,hx',hB'.trans hy',hd'⟩
  rw [fklvApartContract G x y hu hv (fun h => (hX _ h).2 rfl) (fun h => (hY _ h).2 rfl)] at hd
  exact ⟨X,Y,hi,hj,ha,hx',hy',hd⟩

-- §4.1 and Appendix A. Erdős–Gallai, Kopylov/BGLS, Ore.
theorem egVertexDelete (G : Graph n) (S : VSet n) (x : Fin n) :
    countIn G S ≤ countIn G (without S x) + degreeIn G S x := by
  let I : Graph n := fun e => induced G S e ∧ incident e x
  have hs : countIn G S = countIn G (without S x) + size I := by
    apply splitSize
    · intro e
      unfold I induced endsIn without incident
      grind
    intro e h h'
    have hh := h'.2
    unfold induced endsIn without at h
    unfold incident at hh
    grind
  rw [hs]
  exact Nat.add_le_add_left (incidentBound _ _) _

theorem egComponentSplit {B : VSet n} (hb : component (induced G S) (allV n) B)
    (hs : inside B S) :
    countIn G S = countIn G B + countIn G (diffV S B) ∧
      card S = card B + card (diffV S B) := by
  constructor
  · apply splitSize
    · intro e
      constructor
      · intro h
        have ha := edgeAdj h
        by_cases h1 : B e.val.1
        · exact Or.inl ⟨h.1,h1,hb.2.2 _ _ h1 trivial ha⟩
        exact Or.inr ⟨h.1,⟨h.2.1,h1⟩,h.2.2,fun h2 => h1 (hb.2.2 _ _ h2 trivial (adjSym ha))⟩
      rintro (h|h)
      · exact ⟨h.1,hs _ h.2.1,hs _ h.2.2⟩
      exact ⟨h.1,h.2.1.1,h.2.2.1⟩
    exact fun _ h h' => h'.2.1.2 h.2.1
  change (vertices S).length = (vertices B).length + (vertices (diffV S B)).length
  rw [← List.length_append]
  refine lenAgree (distinctVertices _) (List.nodup_append.mpr
    ⟨distinctVertices _,distinctVertices _,?_⟩) ?_
  · rintro i hi j hj rfl
    exact (vertexMem.mp hj).2 (vertexMem.mp hi)
  intro v
  simp [diffV]
  have := hs v
  grind

theorem egHighComponent {B : VSet n}
    (hb : component (induced G S) (allV n) B) (hs : inside B S)
    (hl : ∀ P, pathOn G S P → P.length ≤ k)
    (hd : ∀ x, S x → k ≤ 2 * degreeIn G S x) :
    2*countIn G B + card B ≤ k * card B := by
  obtain ⟨z,hz⟩ := hb.2.1.1
  obtain ⟨P,hp⟩ := getLongest (induced G S) hz
  have hlen : P.length ≤ k := hl P
    ⟨hp.1.1,hp.1.2.1,fun v h => hs v (hp.1.2.2.1 v h),fun e h => (hp.1.2.2.2 e h).1⟩
  have hh := List.head?_eq_some_head hp.1.1
  have ht := List.getLast?_eq_some_getLast hp.1.1
  have h1 := hd _ (hs _ (hp.1.2.2.1 _ (List.mem_of_head? hh)))
  have h2 := hd _ (hs _ (hp.1.2.2.1 _ (List.mem_of_getLast? ht)))
  unfold degreeIn at h1 h2
  obtain ⟨Q,i,j,hq,he,hx,hy,ha⟩ := closeLongest hb hp hh ht (by omega)
  have hle := longestSpans hb.2.1 hq hx hy ha
  rw [← he.length_eq] at hle
  have hmax : countIn G B ≤ chooseTwo (card B) := by
    rw [← cliqueCount]
    exact lenSubset (edgeListNodup (induced G B)) (r := edges (endsIn B))
      (fun e h => (memEdges _).mpr ((memEdges _).mp h).2)
  have hmul := Nat.mul_le_mul_right (card B) (show card B ≤ k by omega)
  have hsq := twiceChoose (card B)
  omega

theorem egPathBound (hl : ∀ P, pathOn G S P → P.length ≤ k) :
    2*countIn G S + card S ≤ k * card S := by
  generalize he : card S = t
  induction t using Nat.strongRecOn generalizing S with
  | ind t ih =>
    by_cases hem : t = 0
    · have h : edges (induced G S) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e h
        have hh : 0 < card S := List.length_pos_of_mem
          (vertexMem.mpr ((memEdges _).mp h).2.1)
        omega
      simp [hem,countIn,size,h]
    by_cases hlow : ∃ x, S x ∧ 2*degreeIn G S x < k
    · obtain ⟨x,hx,hd⟩ := hlow
      have hs : card (without S x)+1 = t := by
        have hh : (x :: vertices (without S x)).Nodup := by simp [without,distinctVertices]
        rw [← he]
        exact lenAgree hh (distinctVertices S) (by intro v;simp [without];grind)
      have hbound := ih (card (without S x)) (by omega) (S := without S x)
        (fun _ hp => hl _ (pathWiden hp (fun _ h => h.1))) rfl
      have hdel := egVertexDelete G S x
      rw [← hs,Nat.mul_succ]
      omega
    obtain ⟨x,hx⟩ := cardPos (S := S) (by omega)
    obtain ⟨B,hb,hbx⟩ := componentAt (induced G S) (S := allV n) (x := x) trivial
    have hs : inside B S := by
      apply propagate hb.2.1 hbx hx
      rintro i j _ _ _ ⟨e,hm,_,h1,h2⟩
      rcases (pairEnds hm).2.1 with rfl|rfl
      · exact h1
      exact h2
    have hh := egHighComponent hb hs hl (fun z hz =>
      Nat.le_of_not_gt (fun h => hlow ⟨z,hz,h⟩))
    obtain ⟨h1,h2⟩ := egComponentSplit hb hs
    have hpos : 0 < card B := List.length_pos_of_mem (vertexMem.mpr hbx)
    have hbound := ih (card (diffV S B)) (by omega) (S := diffV S B)
      (fun _ hp => hl _ (pathWiden hp (fun _ h => h.1))) rfl
    rw [← he,h2,Nat.mul_add k]
    omega

theorem egPath {P : WalkList n} (hl : longest G S P) :
    2*countIn G S + card S ≤ P.length * card S :=
  egPathBound hl.2

-- A missing join between two linked lists can be repaired by reversing a middle segment.
-- Count the last vertex of A among the first set of candidates. Its successor is y,
-- which is never a neighbor of y, so the joint index still witnesses two real edges.
theorem egCross {A B : WalkList n} {x y u v : Fin n}
    (ha : linked G A) (hb : linked G B) (hd : (A++B).Nodup)
    (hu : A.head? = some u) (hx : A.getLast? = some x)
    (hy : B.head? = some y) (hv : B.getLast? = some v)
    (hs : adj G x y ∨ (inside (neighbors G x) (verts (A++B)) ∧
      inside (neighbors G y) (verts (A++B)) ∧ (A++B).length < deg G x + deg G y)) :
    ∃ Q, (A++B).Perm Q ∧ linked G Q ∧ Q.head? = some u ∧ Q.getLast? = some v := by
  by_cases he : adj G x y
  · exact ⟨_,List.Perm.refl _,linkJoin ha hb hx hy he,by simp [List.head?_append,hu],
      by simp [List.getLast?_append,hv]⟩
  obtain ⟨hs,ht,hl⟩ := hs.resolve_left he
  let T : VSet n := fun z => z = x ∨ neighbors G x z
  have hx' : ¬ neighbors G x x := fun h => adjNe h rfl
  have hT := cardStrict (S := neighbors G x) (T := T) (fun _ h => .inr h) (.inl rfl) hx'
  change deg G x < card T at hT
  have hi : card T ≤ hits T (A++B).dropLast + 1 := by
    apply lenSubset (distinctVertices T) (r := v :: (A++B).dropLast.filter
      (fun z => @decide (T z) (Classical.propDecidable _)))
    intro w hw
    have h := vertexMem.mp hw
    have hm : w ∈ A++B := h.elim
      (fun h => h.symm ▸ List.mem_append.mpr (.inl (List.mem_of_getLast? hx))) (hs w)
    have ht : (A++B).getLast? = some v := by simp [List.getLast?_append,hv]
    obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp ht
    rw [ht] at hm ⊢
    simp only [List.mem_append,List.mem_singleton] at hm
    rcases hm with hm|hm
    · rw [List.dropLast_concat]
      exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hm,@decide_eq_true _ (Classical.propDecidable _) h⟩))
    exact List.mem_cons.mpr (.inl hm)
  have hj : deg G y ≤ hits (neighbors G y) (A++B).tail + 1 := by
    apply lenSubset (distinctVertices _) (r := u :: (A++B).tail.filter
      (fun z => decide (neighbors G y z)))
    intro w hw
    have h := vertexMem.mp hw
    have hm : w ∈ A++B := ht w h
    have hh : (A++B).head? = some u := by simp [List.head?_append,hu]
    obtain ⟨t,hh⟩ := List.head?_eq_some_iff.mp hh
    rw [hh] at hm ⊢
    simpa [h] using hm
  have hn : A++B ≠ [] := by
    intro h
    have := (List.append_eq_nil_iff.mp h).1
    simp [this] at hu
  obtain ⟨L,R,i,j,hh,h1,h2,h3,h4⟩ := jointIndex
    (neighbors G y) T (A++B) (by omega) hn
  have h3 : neighbors G x i := by
    apply h3.resolve_left
    intro hi
    subst i
    have lengths : A.length = L.length := by
      have hA : 0 < A.length := List.length_pos_of_mem (List.mem_of_getLast? hx)
      have hL : 0 < L.length := List.length_pos_of_mem (List.mem_of_getLast? h1)
      have ha' : (A++B)[A.length-1]? = some x := by
        rw [List.getElem?_append_left (by omega),← List.getLast?_eq_getElem?,hx]
      have hl' : (A++B)[L.length-1]? = some x := by
        rw [hh,List.getElem?_append_left (by omega),← List.getLast?_eq_getElem?,h1]
      have := indexUnique hd ha' hl'
      omega
    have hy' : (A++B)[A.length]? = some y := by
      rw [List.getElem?_append_right (by omega),Nat.sub_self,← List.head?_eq_getElem?,hy]
    rw [hh,lengths,List.getElem?_append_right (by omega),Nat.sub_self,
      ← List.head?_eq_getElem?,h2] at hy'
    exact adjNe h4 (Option.some.inj hy').symm
  have hLh : L.head? = some u := by
    have h : (L++R).head? = some u := by rw [← hh];simp [List.head?_append,hu]
    cases L with
    | nil => simp at h1
    | cons _ _ => exact h
  have hr : R.getLast? = some v := by
    have h : (L++R).getLast? = some v := by rw [← hh];simp [List.getLast?_append,hv]
    have hn : R ≠ [] := by intro h;rw [h] at h2;contradiction
    have he := List.getLast?_eq_some_getLast hn
    simp [List.getLast?_append,he] at h
    exact he.trans (congrArg some h)
  rcases List.append_eq_append_iff.mp hh with ⟨M,rfl,rfl⟩|⟨M,rfl,rfl⟩
  · have hm : M ≠ [] := by
      intro h
      subst M
      simp [hx] at h1
      subst i
      exact adjNe h3 rfl
    have ht : M.getLast? = some i := by
      have hl := List.getLast?_eq_some_getLast hm
      simp [List.getLast?_append,hl] at h1
      exact hl.trans (congrArg some h1)
    have hs : M.head? = some y := by cases M with
      | nil => contradiction
      | cons _ _ => exact hy
    have hg := linkSplit hb
    have hd' := (List.nodup_append.mp (List.nodup_append.mp hd).2.1).1
    have hw := linkJoin ha (linkReverse hg.1 hd') hx (by rw [List.head?_reverse,ht]) h3
    refine ⟨A++M.reverse++R,?_,linkJoin hw hg.2
      (by simp [List.getLast?_append,List.getLast?_reverse,hs]) h2 h4,
      by simp [List.head?_append,hu],by simp [List.getLast?_append,hr]⟩
    rw [List.append_assoc]
    exact List.Perm.append_left _ ((List.reverse_perm _).symm.append_right _)
  · have hm : M ≠ [] := by
      intro h
      subst M
      simp [hy] at h2
      subst j
      exact adjNe h4 rfl
    have ht : M.getLast? = some x := by
      have hl := List.getLast?_eq_some_getLast hm
      simp [List.getLast?_append,hl] at hx
      exact hl.trans (congrArg some hx)
    have hs : M.head? = some j := by cases M with
      | nil => contradiction
      | cons _ _ => exact h2
    have hg := linkSplit ha
    have hd' := (List.nodup_append.mp (List.nodup_append.mp hd).1).2.1
    have hw := linkJoin hg.1 (linkReverse hg.2 hd') h1
      (by rw [List.head?_reverse,ht]) (adjSym h3)
    exact ⟨L++M.reverse++B,(List.Perm.append_left L (List.reverse_perm M).symm).append_right _,
      linkJoin hw hb (by simp [List.getLast?_append,List.getLast?_reverse,hs]) hy (adjSym h4),
      by simp [List.head?_append,hLh],by simp [List.getLast?_append,hv]⟩

-- Walk backwards from the last vertex of U. Each predecessor can become the
-- first vertex of a permutation preserving the last vertex and all path links.
theorem egReroute {U : WalkList n} {x v : Fin n}
    (h : linked G U) (hd : U.Nodup) (hx : U.head? = some x) (hv : U.getLast? = some v)
    (he : adj G x v) (hdeg : ∀ z ∈ U, U.length < 2*deg G z)
    (hmax : ∀ Q, U.Perm Q → linked G Q → Q.getLast? = some v →
      ∀ z, Q.head? = some z → inside (neighbors G z) (verts U)) :
    ∀ z ∈ U, z ≠ v → inside (neighbors G z) (verts U) := by
  have hg := hmax U (List.Perm.refl _) h hv x hx
  have step (A B : WalkList n) (u : Fin n) (hu : A.getLast? = some u)
      (hU : U = A++B) (hne : u ≠ v) : inside (neighbors G u) (verts U) := by
    induction B generalizing A u with
    | nil =>
      rw [hU,List.append_nil,hu] at hv
      exact False.elim (hne (Option.some.inj hv))
    | cons y B ih =>
      have hy : y ∈ U := by simp [hU]
      have ha : A.head? = some x := by
        rw [hU] at hx
        cases A with
        | nil => simp at hu
        | cons _ _ => exact hx
      have hb : (y::B).getLast? = some v := by
        have hn := List.getLast?_eq_some_getLast (by simp : y::B ≠ [])
        rw [hU,List.getLast?_append,hn] at hv
        rw [hn]
        exact hv
      have hp : U.Perm (A.reverse ++ y::B) := by
        rw [hU]
        exact (List.reverse_perm A).symm.append_right _
      have hs := linkSplit (G := G) (P := A) (Q := y::B) (hU ▸ h)
      have hn := (List.nodup_append.mp (show (A++y::B).Nodup from hU ▸ hd)).1
      have ht : adj G x y ∨ (inside (neighbors G x) (verts (A.reverse++y::B)) ∧
          inside (neighbors G y) (verts (A.reverse++y::B)) ∧
          (A.reverse++y::B).length < deg G x + deg G y) := by
        by_cases h' : y = v
        · exact .inl (h'.symm ▸ he)
        have hi := ih (A++[y]) y (by simp) (by simpa using hU) h'
        have hl := hp.length_eq
        have h1 := hdeg x (List.mem_of_head? hx)
        have h2 := hdeg y hy
        exact .inr ⟨fun w hw => hp.mem_iff.mp (hg w hw),
          fun w hw => hp.mem_iff.mp (hi w hw),by omega⟩
      obtain ⟨Q,hq,h1,h2,h3⟩ := egCross (linkReverse hs.1 hn) hs.2 (hp.nodup hd)
        (by rw [List.head?_reverse,hu]) (by rw [List.getLast?_reverse,ha]) rfl hb ht
      exact hmax Q (hp.trans hq) h1 h3 u h2
  intro z hz hn
  obtain ⟨A,B,hU⟩ := List.mem_iff_append.mp hz
  exact step (A++[z]) B z (by simp) (by simpa using hU) hn

-- Maximize the length of a longest path's initial segment whose ends are adjacent.
-- Every possible first vertex has all its neighbors in this segment.
theorem egSegment (hk : 2 ≤ k) (ht : 0 < card S)
    (hi : ∀ x y, adj G x y → S y) (hl : ∀ Q, cycleOn G S Q → Q.length ≤ k)
    (hd : ∀ x, S x → k < 2 * deg G x) :
    ∃ X : VSet n, inside X S ∧ 2 ≤ card X ∧ card X ≤ k ∧ ∃ v, X v ∧
      ∀ z, X z → z ≠ v → inside (neighbors G z) X := by
  let F := fun i => ∃ (U V : WalkList n) (x v : Fin n), longest G S (U++V) ∧
    U.head? = some x ∧ U.getLast? = some v ∧ adj G x v ∧ U.length = i
  have hex : ∃ i, F i := by
    obtain ⟨z,hz⟩ := cardPos ht
    obtain ⟨P,hp⟩ := getLongest G hz
    obtain ⟨x,hx⟩ : ∃ x, P.head? = some x := ⟨_,List.head?_eq_some_head hp.1.1⟩
    have hh := hd x (hp.1.2.2.1 _ (List.mem_of_head? hx))
    unfold deg at hh
    obtain ⟨v,hv⟩ := cardPos (S := neighbors G x) (by omega)
    have h : v ∈ P := by
      apply Classical.byContradiction
      intro hn
      have := hp.2 _ (pathPrepend hp.1 hx (adjSym hv) (hi _ _ hv) hn)
      simp at this;omega
    obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp h
    refine ⟨_,U++[v],V,x,v,by simpa using hp,?_,by simp,hv,rfl⟩
    cases U <;> exact hx
  have hb (i) (h : F i) : i ≤ k := by
    obtain ⟨U,V,x,v,hp,hx,hv,ha,rfl⟩ := h
    by_cases hg : 3 ≤ U.length
    · apply hl
      refine ⟨hg,(List.nodup_append.mp hp.1.2.1).1,
        fun _ h => hp.1.2.2.1 _ (List.mem_append.mpr (.inl h)),?_⟩
      unfold cycleGraph
      rw [List.take_one,hx]
      exact linkJoin (linkSplit hp.1.2.2.2).1
        (P := U) (Q := [x]) (by simp [linked,subgraph,pathGraph,onEdges,pathEdges]) hv rfl (adjSym ha)
    omega
  obtain ⟨i,hf,hmax⟩ := attain F k hex hb
  have hlen := hb i hf
  obtain ⟨U,V,x,v,hp,hx,hv,ha,rfl⟩ := hf
  have hu : inside (verts U) S := fun _ h => hp.1.2.2.1 _ (List.mem_append.mpr (.inl h))
  have hn := (List.nodup_append.mp hp.1.2.1).1
  have ht : 2 ≤ card (verts U) :=
    lenSubset (l := [x,v]) (r := vertices (verts U)) (by simp [adjNe ha]) (by
      intro y hy
      simp at hy
      rcases hy with rfl|rfl
      · exact vertexMem.mpr (List.mem_of_head? hx)
      exact vertexMem.mpr (List.mem_of_getLast? hv))
  have hg := linkSplit (G := G) (P := U) (Q := V) hp.1.2.2.2
  refine ⟨verts U,hu,ht,by rw [cardList hn];exact hlen,v,List.mem_of_getLast? hv,?_⟩
  apply egReroute hg.1 hn hx hv ha (fun z hz => Nat.lt_of_le_of_lt hlen (hd z (hu z hz)))
  intro Q he hq hlast z hz w hw
  have hp' := longestPerm hp (he.append_right V) (by
    by_cases hh : V = []
    · simpa [hh] using hq
    have ht := List.head?_eq_some_head hh
    have ha' : adj G v (V.head hh) := by
      have hu : 0 < U.length := List.length_pos_of_mem (List.mem_of_head? hx)
      apply indexAdj (i := U.length-1) hp.1.2.2.2 hp.1.2.1
      · rw [List.getElem?_append_left (by omega),← List.getLast?_eq_getElem?,hv]
      rw [show U.length-1+1 = U.length by omega,List.getElem?_append_right (by omega),
        Nat.sub_self,← List.head?_eq_getElem?,ht]
    exact linkJoin hq hg.2 hlast ht ha')
  have hh : (Q++V).head? = some z := by simp [List.head?_append,hz]
  have hmem : w ∈ Q++V := by
    apply Classical.byContradiction
    intro h
    have := hp'.2 _ (pathPrepend hp'.1 hh (adjSym hw) (hi _ _ hw) h)
    simp at this;omega
  rcases List.mem_append.mp hmem with h|h
  · exact he.mem_iff.mpr h
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp h
  have h := hmax _ ⟨Q++A++[w],B,z,w,by simpa using hp',
    by simp [List.head?_append,hz],by simp,hw,rfl⟩
  have := he.length_eq
  simp only [List.length_append,List.length_singleton] at h
  omega

-- Either discard a low-degree vertex, or discard the segment except for its
-- last vertex. No edge incident to the discarded vertices leaves the segment.
theorem egCycleBound (hk : 2 ≤ k) (ht : 0 < card S)
    (hl : ∀ Q, cycleOn G S Q → Q.length ≤ k) :
    2*countIn G S + k ≤ k * card S := by
  generalize he : card S = t
  induction t using Nat.strongRecOn generalizing S with
  | ind t ih =>
    by_cases hsmall : t ≤ k
    · have hmax : countIn G S ≤ chooseTwo (card S) := by
        rw [← cliqueCount]
        exact lenSubset (edgeListNodup (induced G S)) (r := edges (endsIn S))
          (fun e h => (memEdges _).mpr ((memEdges _).mp h).2)
      have hs := twiceChoose t
      have hh := Nat.mul_le_mul_right (t-1) hsmall
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at hh
      have hpos := Nat.mul_le_mul_left k (show 1 ≤ t by omega)
      rw [Nat.mul_one] at hpos
      rw [he] at hmax
      omega
    by_cases hlow : ∃ x, S x ∧ 2*degreeIn G S x ≤ k
    · obtain ⟨x,hx,hd⟩ := hlow
      have hs : card (without S x)+1 = t := by
        have hh : (x :: vertices (without S x)).Nodup := by simp [without,distinctVertices]
        rw [← he]
        exact lenAgree hh (distinctVertices S) (by intro v;simp [without];grind)
      have hb := ih _ (by omega : card (without S x) < t) (S := without S x) (by omega)
        (fun Q h => hl Q ⟨h.1,h.2.1,fun _ hv => (h.2.2.1 _ hv).1,h.2.2.2⟩) rfl
      have hdel := egVertexDelete G S x
      rw [← hs,Nat.mul_succ]
      omega
    have hi : ∀ x y, adj (induced G S) x y → S y := by
      rintro x y ⟨e,hh,_,h1,h2⟩
      rcases (pairEnds hh).2.1 with rfl|rfl
      · exact h1
      exact h2
    obtain ⟨X,hX,h2,hk',v,hv,hclosed⟩ := egSegment hk ht hi
      (fun Q h => hl Q ⟨h.1,h.2.1,h.2.2.1,fun e he => (h.2.2.2 e he).1⟩)
      (fun x hx => Nat.lt_of_not_ge (fun h => hlow ⟨x,hx,h⟩))
    let R : VSet n := fun w => S w ∧ (w = v ∨ ¬X w)
    have hR : card X + card R = t+1 := by
      have hs : card (without X v) + 1 = card X := by
        have hh : (v :: vertices (without X v)).Nodup := by simp [without,distinctVertices]
        exact lenAgree hh (distinctVertices X) (by intro z;simp [without];grind)
      have h : card (without X v) + card R = card S := by
        change (vertices (without X v)).length + (vertices R).length = _
        rw [← List.length_append]
        refine lenAgree (List.nodup_append.mpr ⟨distinctVertices _,distinctVertices _,?_⟩)
          (distinctVertices S) ?_
        · rintro a ha b hb rfl
          have ht := vertexMem.mp ha
          have hr := vertexMem.mp hb
          exact hr.2.elim ht.2 (fun hh => hh ht.1)
        intro z
        have := hX z
        simp [R,without]
        grind
      omega
    have hb := ih _ (by omega : card R < t) (S := R) (by omega)
      (fun Q h => hl Q ⟨h.1,h.2.1,fun _ hv => (h.2.2.1 _ hv).1,h.2.2.2⟩) rfl
    have hle : countIn G S ≤ chooseTwo (card X) + countIn G R := by
      rw [← cliqueCount]
      have h := lenSubset (edgeListNodup (induced G S)) (r := edges (endsIn X) ++ edges (induced G R))
        (by
          intro e he
          have hg := (memEdges _).mp he
          have hh := edgeAdj hg
          rw [List.mem_append,memEdges,memEdges]
          by_cases hX' : endsIn X e
          · exact .inl hX'
          refine .inr ⟨hg.1,⟨hg.2.1,?_⟩,hg.2.2,?_⟩
          · by_cases h : e.val.1 = v
            · exact .inl h
            exact .inr (fun hx => hX' ⟨hx,hclosed _ hx h _ hh⟩)
          by_cases h : e.val.2 = v
          · exact .inl h
          exact .inr (fun hx => hX' ⟨hclosed _ hx h _ (adjSym hh),hx⟩))
      rw [List.length_append] at h
      exact h
    have hmul := congrArg (k * ·) hR
    rw [Nat.mul_add,Nat.mul_succ] at hmul
    have hs := twiceChoose (card X)
    have hh := Nat.mul_le_mul_right (card X-1) hk'
    have hpos := Nat.mul_le_mul_left k (show 1 ≤ card X by omega)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at hh
    rw [Nat.mul_one] at hpos
    omega

theorem egCycle {P : WalkList n} (hl : longestCycle G S P) :
    2*countIn G S ≤ P.length * (card S-1) := by
  have h := cardMono hl.1.2.2.1
  rw [cardList hl.1.2.1] at h
  have hk := hl.1.1
  have := egCycleBound (by omega : 2 ≤ P.length) (by omega : 0 < card S) hl.2
  rw [Nat.mul_sub,Nat.mul_one]
  omega

-- Complete G maximally subject to the circumference restriction.
theorem saturate {k : Nat} (hc : twoConnected G S) (hf : circBelow G S k) :
    ∃ H, subgraph G H ∧ twoConnected H S ∧ circBelow H S k ∧
      ∀ x y, S x → S y → x ≠ y → ¬ adj H x y →
        ∃ P, pathOn H S P ∧ P.head? = some x ∧ P.getLast? = some y ∧ k ≤ P.length := by
  let p := fun m => ∃ H, subgraph G H ∧ circBelow H S k ∧ size H = m
  obtain ⟨_,⟨H,hsub,hcirc,rfl⟩,hmax⟩ := attain p (size (complete n)) ⟨_,G,fun _ h => h,hf,rfl⟩
    (by
      rintro _ ⟨R,_,_,rfl⟩
      exact lenSubset (edgeListNodup R) (fun e _ => (memEdges e).mpr trivial))
  have hconn {U : VSet n} (h : connected G U) : connected H U := by
    refine ⟨h.1,?_⟩
    intro x y hx hy
    obtain ⟨P,hp,ha,hb⟩ := h.2 _ _ hx hy
    exact ⟨P,⟨hp.1,hp.2.1,hp.2.2.1,fun e he => hsub e (hp.2.2.2 e he)⟩,ha,hb⟩
  refine ⟨H,hsub,⟨hc.1,hconn hc.2.1,fun z hz => hconn (hc.2.2 z hz)⟩,hcirc,?_⟩
  intro x y _ _ hxy hno
  obtain ⟨e,he⟩ := pairExists hxy
  have he' : e ∈ edgeBetween x y := by simp [he]
  have hne : ¬ H e := fun h => hno ⟨e,he',h⟩
  let R : Graph n := fun f => H f ∨ f = e
  have hs : size H < size R := by
    apply lenSubset (l := e::edges H) (List.nodup_cons.mpr
      ⟨fun h => hne ((memEdges e).mp h),edgeListNodup H⟩)
    intro f h
    exact (memEdges f).mpr ((List.mem_cons.mp h).symm.imp_left (memEdges f).mp)
  obtain ⟨W,hw,hw'⟩ : ∃ W, cycleOn R S W ∧ k ≤ W.length := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le_of_gt hs (hmax _ ⟨R,fun f h => Or.inl (hsub f h),
      fun W hw => Nat.lt_of_not_ge (fun h' => h ⟨W,hw,h'⟩),rfl⟩)
  have hew : cycleGraph W e := by
    apply Classical.byContradiction
    intro h
    apply Nat.not_lt_of_ge hw' (hcirc W ⟨hw.1,hw.2.1,hw.2.2.1,?_⟩)
    exact fun f hf => (hw.2.2.2 f hf).resolve_right (fun h' => h (h' ▸ hf))
  have hwa : cycleOn R (allV n) W := ⟨hw.1,hw.2.1,fun _ _ => trivial,hw.2.2.2⟩
  obtain ⟨P,a,b,hp,hperm,h₁,h₂,hab⟩ := openAtEdge hwa hew
  have hl := hperm.length_eq
  have hnot := endNotAdjacent hp.2.1 (hl ▸ hw.1) h₁ h₂ hab
  have hp' : pathOn H S P := by
    refine ⟨hp.1,hp.2.1,fun z hz => hw.2.2.1 _ (hperm.mem_iff.mpr hz),?_⟩
    exact fun f hf => (hp.2.2.2 f hf).resolve_right (fun h' => hnot (h' ▸ hf))
  have hv := pairVertices he'
  have hv' := pairVertices hab
  have horder : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by grind
  rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨P,hp',h₁,h₂,by omega⟩
  exact ⟨P.reverse,⟨by simpa using hp'.1,(List.reverse_perm _).symm.nodup hp.2.1,
    fun _ h => hp'.2.2.1 _ (List.mem_reverse.mp h),linkReverse hp'.2.2.2 hp'.2.1⟩,
    by rw [List.head?_reverse,h₂],by rw [List.getLast?_reverse,h₁],
    by rw [List.length_reverse];omega⟩

theorem saturateCliqueLink {B : VSet n} {P : WalkList n}
    (hb : clique G B) (hi : inside (verts P) B) : linked G P :=
  fun e he => hb e ⟨hi _ (pathEnds he _ (.inl rfl)),hi _ (pathEnds he _ (.inr rfl))⟩

-- A clique of order k−1 has an external path between two of its vertices:
-- leave at x, then use connectivity after deleting x to return to the clique.
theorem saturatedCliqueBound {k : Nat} (hk : 5 ≤ k) (hn : k ≤ card S)
    (hc : twoConnected G S) (hf : circBelow G S k) {B : VSet n}
    (hi : inside B S) (hb : clique G B) : card B ≤ k-2 := by
  apply Classical.byContradiction
  intro hbig
  have hlt : card B < k := by
    have he : inside (verts (vertices B)) B := fun _ h => vertexMem.mp h
    apply hf (vertices B)
    refine ⟨show 3 ≤ card B by omega,distinctVertices _,fun i h => hi i (he _ h),?_⟩
    apply saturateCliqueLink hb
    intro i h
    rcases List.mem_append.mp h with h|h
    · exact he i h
    exact he i (List.mem_of_mem_take h)
  obtain ⟨v,hv⟩ := cardPos (S := B) (by omega)
  obtain ⟨x,y,hx,hy,hy',hxy⟩ : ∃ x y, B x ∧ S y ∧ ¬ B y ∧ adj G x y := by
    apply Classical.byContradiction
    intro h
    have hsub : inside S B := propagate hc.2.1 (hi v hv) hv
      (fun i j hh _ hj he => Classical.byContradiction (fun h' => h ⟨i,j,hh,hj,h',he⟩))
    have := cardMono hsub
    omega
  obtain ⟨t,ht,htx⟩ : ∃ t, B t ∧ t ≠ x := by
    apply Classical.byContradiction
    intro h
    have hle : card B ≤ 1 := lenSubset (distinctVertices B) (r := [x]) (fun i hi =>
      List.mem_singleton.mpr (Classical.byContradiction (fun h' => h ⟨i,vertexMem.mp hi,h'⟩)))
    omega
  obtain ⟨P,hp,hpy,hpt⟩ := (hc.2.2 x (hi x hx)).2 y t
    ⟨hy,(adjNe hxy).symm⟩ ⟨hi t ht,htx⟩
  obtain ⟨Q,z,hq,hqy,hqz,hz,honly,_⟩ := vineCut (X := B) hp hpy ⟨_,List.mem_of_getLast? hpt,ht⟩
  have hlen : 2 ≤ Q.length := by
    have hne : y ≠ z := fun h => hy' (h ▸ hz)
    obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp hqy
    cases T with
    | nil => exact (hne (Option.some.inj hqz)).elim
    | cons _ _ => simp
  have hpath : pathOn G S (x::Q) := pathPrepend (pathWiden hq (fun _ h => h.1)) hqy hxy
    (hi x hx) (fun h => (hq.2.2.1 _ h).2 rfl)
  let U := vertices (without (without B x) z)
  have hU (w : Fin n) : w ∈ U ↔ (B w ∧ w ≠ x) ∧ w ≠ z := vertexMem
  have hcard : card B ≤ U.length+2 := by
    apply lenSubset (distinctVertices B) (r := x::z::U)
    intro w hw
    simp only [List.mem_cons,hU]
    have := vertexMem.mp hw
    grind
  have hnd : ((x::Q) ++ U).Nodup := by
    refine List.nodup_append.mpr ⟨hpath.2.1,distinctVertices _,?_⟩
    rintro i hi w hw rfl
    obtain ⟨⟨hw,hne⟩,hne'⟩ := (hU i).mp hw
    exact hne' (honly i ((List.mem_cons.mp hi).resolve_left hne) hw)
  apply Nat.not_le_of_gt (hf ((x::Q) ++ U) ?_) (by rw [List.length_append,List.length_cons];omega)
  refine ⟨by rw [List.length_append,List.length_cons];omega,hnd,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact hpath.2.2.1 _ h
    exact hi _ ((hU _).mp h).1.1
  · have hcU : inside (verts (U ++ [x])) B := by
      intro w hw
      rcases List.mem_append.mp hw with h|h
      · exact ((hU _).mp h).1.1
      exact (List.mem_singleton.mp h).symm ▸ hx
    have wh := List.head?_eq_some_head (show U ++ [x] ≠ [] by simp)
    generalize (U ++ [x]).head (by simp) = w at wh
    have hw : B w := hcU _ (List.mem_of_head? wh)
    have hzw : z ≠ w := by
      intro h
      subst w
      rcases List.mem_append.mp (List.mem_of_head? wh) with h|h
      · exact ((hU _).mp h).2 rfl
      exact (hq.2.2.1 z (List.mem_of_getLast? hqz)).2 (List.mem_singleton.mp h)
    obtain ⟨e,he⟩ := pairExists hzw
    have he' : e ∈ edgeBetween z w := by simp [he]
    have had : adj G z w := ⟨e,he',hb e (by have := pairVertices he';unfold endsIn;grind)⟩
    have hlast : (x::Q).getLast? = some z := by rw [List.getLast?_cons,hqz];rfl
    change linked G (((x::Q) ++ U) ++ [x])
    rw [List.append_assoc]
    exact linkJoin hpath.2.2.2 (saturateCliqueLink hb hcU) hlast wh had

/- Kopylov's disintegration argument. We maximize the order of a path with
   nonadjacent endpoints, subject to endpoint membership in X and Y. -/
/-- Every pair of nonadjacent distinct vertices in S is joined inside S by a path of order at
least k. -/
def longNonedges (G : Graph n) (S : VSet n) (k : Nat) :=
  ∀ x y, S x → S y → x ≠ y → ¬ adj G x y →
    ∃ P, pathOn G S P ∧ P.head? = some x ∧ P.getLast? = some y ∧ k ≤ P.length

/-- A path in S from X to Y with distinct nonadjacent endpoints. -/
def coreRoute (G : Graph n) (S X Y : VSet n) (P : WalkList n) :=
  pathOn G S P ∧ ∃ x y, P.head? = some x ∧ P.getLast? = some y ∧ X x ∧ Y y ∧
    x ≠ y ∧ ¬ adj G x y

theorem coreReverse {P : WalkList n} (hp : coreRoute G S X Y P) :
    coreRoute G S Y X P.reverse := by
  obtain ⟨h,x,y,hh,he,hx,hy,hne,hn⟩ := hp
  exact ⟨vineReversePath h,y,x,by rw [List.head?_reverse,he],by rw [List.getLast?_reverse,hh],
    hy,hx,hne.symm,fun h => hn (adjSym h)⟩

theorem coreNeighborIn {P : WalkList n} {x y : Fin n} (hk : 5 ≤ k) (hf : circBelow G S k)
    (hi : inside X S) (hp : pathOn G S P) (hh : P.head? = some x)
    (he : P.getLast? = some y) (hy : Y y) (hl : k ≤ P.length)
    (hm : ∀ Q, coreRoute G S X Y Q → Q.length ≤ P.length) :
    degreeIn G X x ≤ degreeIn G (verts P) x := by
  apply cardMono
  rintro z ⟨e,hg,ha,hu⟩
  have ht := pairVertices hg
  have hz : X z := by unfold endsIn at hu; grind
  have hx : x ∈ P := List.mem_of_head? hh
  have hmem : z ∈ P := by
    apply Classical.byContradiction
    intro hnot
    have hnew := pathPrepend hp hh (adjSym ⟨e,hg,ha⟩) (hi z hz) hnot
    have hlast : (z::P).getLast? = some y := by
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
      exact he
    have hne : z ≠ y := fun h => hnot (h.symm ▸ List.mem_of_getLast? he)
    by_cases h : adj G z y
    · have hc := kpClose hnew rfl hlast (adjSym h) (by rw [List.length_cons];omega)
      have := hf _ hc
      rw [List.length_cons] at this
      omega
    have := hm _ ⟨hnew,z,y,rfl,hlast,hz,hy,hne,h⟩
    rw [List.length_cons] at this
    omega
  exact ⟨e,hg,ha,by unfold endsIn verts; grind⟩

theorem coreAdjacency (hk : 5 ≤ k) (hc : twoConnected G S) (hf : circBelow G S k)
    (hs : longNonedges G S k) (hi : inside X S) (hj : inside Y S)
    (hd : ∀ x y, X x → Y y → x ≠ y → ¬adj G x y → k ≤ degreeIn G X x + degreeIn G Y y) :
    ∀ x y, X x → Y y → x ≠ y → adj G x y := by
  intro a b ha hb hab
  apply Classical.byContradiction
  intro hn
  obtain ⟨P,hP,hA,hB,hk'⟩ := hs a b (hi _ ha) (hj _ hb) hab hn
  obtain ⟨_,⟨Q,hQ,rfl⟩,hmax⟩ := attain
    (fun i => ∃ U, coreRoute G S X Y U ∧ U.length = i) n
    ⟨_,P,⟨hP,a,b,hA,hB,ha,hb,hab,hn⟩,rfl⟩ (by
      rintro i ⟨U,hU,rfl⟩
      rw [← cardList hU.1.2.1]
      exact cardLe _)
  have hlen := Nat.le_trans hk' (hmax _ ⟨P,⟨hP,a,b,hA,hB,ha,hb,hab,hn⟩,rfl⟩)
  obtain ⟨hq,x,y,hh,he,hx,hy,hne,hno⟩ := hQ
  have h1 := coreNeighborIn hk hf hi hq hh he hy hlen (fun _ h => hmax _ ⟨_,h,rfl⟩)
  have hh' : Q.reverse.head? = some y := by rw [List.head?_reverse,he]
  have he' : Q.reverse.getLast? = some x := by rw [List.getLast?_reverse,hh]
  have h2 := coreNeighborIn hk hf hj (vineReversePath hq) hh' he' hx
    (by simpa) (by
      intro U h
      have := hmax _ ⟨_,coreReverse h,rfl⟩
      simpa using this)
  have hv : verts Q.reverse = verts Q := by funext z; simp [verts]
  rw [hv] at h2
  have h3 := hd x y hx hy hne hno
  obtain ⟨A,hcy,hbound⟩ := kopylovPathCycle hc hq hh he hne
  have := hf A hcy
  omega

theorem coreCliqueMin {x : Fin n} (hx : X x) (hc : clique G X) :
    card X ≤ degreeIn G X x + 1 := by
  have hi : inside (without X x) (neighbors (induced G X) x) := by
    rintro y ⟨hy,hn⟩
    obtain ⟨e,he⟩ := pairExists hn.symm
    have ht : e ∈ edgeBetween x y := by simp [he]
    have h := pairVertices ht
    have hu : endsIn X e := by unfold endsIn;grind
    exact ⟨e,ht,hc e hu,hu⟩
  rw [←removeOneCard hx]
  exact Nat.add_le_add_right (cardMono hi) 1

theorem coreComplete (hh : ∀ x y, X x → X y → x ≠ y → adj G x y) : clique G X := by
  rintro e ⟨hx,hy⟩
  exact edgeOfAdj (hh _ _ hx hy (by have := e.property;omega)) _
    (by simp [onEdges,edgeBetween,e.property])

-- Repeatedly delete a vertex of degree at most z, preserving the prescribed
-- condition on the remaining set, until exactly k-z vertices remain.
theorem deleteToCoreBound {k z : Nat} (P : VSet n → Prop)
    (hp : P S) (hn : k-z ≤ card S)
    (hd : ∀ U, P U → k-z < card U →
      ∃ v, U v ∧ degreeIn G U v ≤ z ∧ P (without U v)) :
    countIn G S ≤ h (card S) k z := by
  generalize he : card S = t
  induction t using Nat.strongRecOn generalizing S with
  | ind t ih =>
    by_cases ht : t = k-z
    · have hb : countIn G S ≤ chooseTwo (card S) := by
        rw [← cliqueCount]
        exact lenSubset (edgeListNodup (induced G S)) (r := edges (endsIn S))
          (fun e h => (memEdges _).mpr ((memEdges _).mp h).2)
      rw [he,ht] at hb
      unfold h
      omega
    obtain ⟨v,hv,hdeg,hp'⟩ := hd S hp (by omega)
    have hc := removeOneCard hv
    have hi := ih (card (without S v)) (by omega) (S := without S v) hp' (by omega) rfl
    have hstep : t+z-k = (card (without S v)+z-k)+1 := by omega
    have := egVertexDelete G S v
    unfold h at hi ⊢
    rw [hstep,Nat.mul_succ]
    omega

theorem coreEdgeBound {k z : Nat} {B : VSet n} (hi : inside B S) (hb : card B = k-z)
    (hd : ∀ U, inside B U → inside U S → card B < card U →
      ∃ v, U v ∧ ¬ B v ∧ degreeIn G U v ≤ z) :
    countIn G S ≤ h (card S) k z := by
  refine deleteToCoreBound (fun U => inside B U ∧ inside U S)
    ⟨hi,fun _ h => h⟩ (by rw [← hb]; exact cardMono hi) ?_
  rintro U ⟨hB,hS⟩ hlt
  obtain ⟨v,hv,hout,hdeg⟩ := hd U hB hS (by omega)
  refine ⟨v,hv,hdeg,?_,fun i h => hS _ h.1⟩
  exact fun i h => ⟨hB _ h,fun he => hout (he ▸ h)⟩

theorem noCoreBound {k z : Nat} (hn : k ≤ card S) (hz : z = (k-1)/2)
    (hd : ∀ U, inside U S → 0 < card U → ∃ v, U v ∧ degreeIn G U v ≤ z) :
    countIn G S ≤ h (card S) k z := by
  subst z
  refine deleteToCoreBound (fun U => inside U S) (fun _ h => h) (by omega) ?_
  intro U hi hlt
  obtain ⟨v,hv,hdeg⟩ := hd U hi (by omega)
  exact ⟨v,hv,hdeg,fun _ h => hi _ h.1⟩

theorem kopylovExpand {N k z : Nat} (hn : k ≤ N) (hz : z ≤ k) :
    2*h N k z + 4*k*z + k = k*k + (3*z+2*N+1)*z := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hz
  have := twiceChoose t
  unfold h
  rw [show z+t-z=t by omega,show z+t+s+z-(z+t)=s+z by omega]
  grind

theorem kopylovConvex {N k z : Nat} (hk : 5 ≤ k) (hn : k ≤ N)
    (hl : 2 ≤ z) (hu : z ≤ (k-1)/2) :
    h N k z ≤ max (h N k 2) (h N k ((k-1)/2)) := by
  have h1 := kopylovExpand hn (by omega : z ≤ k)
  have h2 := kopylovExpand hn (by omega : 2 ≤ k)
  have h3 := kopylovExpand hn (by omega : (k-1)/2 ≤ k)
  by_cases hb : 3*(z+2)+2*N+1 ≤ 4*k
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
    have := Nat.mul_le_mul_right s hb
    grind
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have hb' : 4*k ≤ 3*(z+(k-1)/2)+2*N+1 := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu
  rw [ht] at h3 hb' ⊢
  have := Nat.mul_le_mul_right t hb'
  grind

-- Either every nonempty induced subgraph admits a low-degree deletion,
-- or we find a maximum clique of order at least floor((k-1)/2)+2.
theorem kopylovCore (hk : 5 ≤ k) (hc : twoConnected G S) (hf : circBelow G S k)
    (hs : longNonedges G S k) :
    (∀ U, inside U S → 0 < card U → ∃ v, U v ∧ degreeIn G U v ≤ (k-1)/2) ∨
    ∃ B, inside B S ∧ clique G B ∧ (k-1)/2+2 ≤ card B ∧
      ∀ U, inside U S → clique G U → card U ≤ card B := by
  by_cases hd : ∀ U, inside U S → 0 < card U → ∃ v, U v ∧ degreeIn G U v ≤ (k-1)/2
  · exact Or.inl hd
  obtain ⟨X,hX⟩ := Classical.not_forall.mp hd
  have hi : inside X S := Classical.byContradiction (fun h => hX (fun i => (h i).elim))
  have hp : 0 < card X := Classical.byContradiction (fun h => hX (fun _ p => (h p).elim))
  have hmin (x) (hx : X x) : (k-1)/2 < degreeIn G X x :=
    Nat.lt_of_not_ge (fun h => hX (fun _ _ => ⟨x,hx,h⟩))
  have hcl : clique G X := by
    apply coreComplete
    apply coreAdjacency hk hc hf hs hi hi
    intro x y hx hy _ _
    have := hmin x hx
    have := hmin y hy
    omega
  obtain ⟨x,hx⟩ := cardPos hp
  have hsmall : degreeIn G X x < card X := by
    apply cardStrict _ hx (fun h => adjNe h rfl)
    rintro y ⟨e,he,_,ht⟩
    rcases (pairEnds he).2.1 with rfl|rfl
    · exact ht.1
    exact ht.2
  let p := fun i => ∃ B, inside B S ∧ clique G B ∧ card B = i
  obtain ⟨_,⟨B,hb,hcl',rfl⟩,hm⟩ := attain p n ⟨_,X,hi,hcl,rfl⟩
    (by rintro _ ⟨B,_,_,rfl⟩;exact cardLe B)
  have := hm _ ⟨X,hi,hcl,rfl⟩
  have := hmin x hx
  exact Or.inr ⟨B,hb,hcl',by omega,fun U i h => hm _ ⟨U,i,h,rfl⟩⟩

-- Disintegrate at the second threshold k - |B|, keeping B fixed. If no
-- deletion is possible, coreAdjacency lets us enlarge the maximum clique.
theorem kopylovPeel {B U : VSet n} (hk : 5 ≤ k) (hc : twoConnected G S)
    (hf : circBelow G S k) (hs : longNonedges G S k)
    (hb : inside B S) (hcl : clique G B)
    (hm : ∀ W, inside W S → clique G W → card W ≤ card B)
    (hbu : inside B U) (hu : inside U S) (hl : card B < card U) :
    ∃ v, U v ∧ ¬ B v ∧ degreeIn G U v ≤ k-card B := by
  apply Classical.byContradiction
  intro hd
  have ha : ∀ x y, B x → U y → x ≠ y → adj G x y := by
    apply coreAdjacency hk hc hf hs hb hu
    intro x y hx hy hne hno
    have hout : ¬ B y := by
      intro h
      obtain ⟨e,he⟩ := pairExists hne
      have ht : e ∈ edgeBetween x y := by simp [he]
      exact hno ⟨e,ht,hcl e (by have := pairVertices ht; unfold endsIn; grind)⟩
    have hy' : k-card B < degreeIn G U y := Nat.lt_of_not_ge (fun h => hd ⟨y,hy,hout,h⟩)
    have := coreCliqueMin hx hcl
    omega
  obtain ⟨v,hv,hout⟩ : ∃ v, U v ∧ ¬ B v := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le_of_gt hl (cardMono (fun v hv =>
      Classical.byContradiction (fun hn => h ⟨v,hv,hn⟩)))
  let W : VSet n := fun z => B z ∨ z = v
  have hbw : inside B W := fun _ h => Or.inl h
  have hwu : inside W U := fun z h => h.elim (hbu z) (fun e => e.symm ▸ hv)
  apply Nat.not_le_of_gt (cardStrict hbw (Or.inr rfl : W v) hout)
  apply hm W (fun z h => hu z (hwu z h))
  apply coreComplete
  intro x y hx hy hne
  rcases hx with hx|rfl
  · exact ha x y hx (hwu y hy) hne
  rcases hy with hy|rfl
  · exact adjSym (ha y _ hy hv hne.symm)
  exact (hne rfl).elim

-- G. N. Kopylov, On maximal paths and cycles in a graph (1977), Theorem 4.
-- With z = k - ℓ, his f(N,k,ℓ) is h N k z. The two endpoints are z = 2
-- and z = floor((k-1)/2). A path of m edges has m+1 vertices in our lists.
theorem kopylovCycle (hc : twoConnected G S) (hn : k ≤ card S)
    (hk : 5 ≤ k) (hcirc : circBelow G S k) :
    countIn G S ≤ max (h (card S) k 2) (h (card S) k ((k-1)/2)) := by
  obtain ⟨H,hsub,hconn,hf,hs⟩ := saturate hc hcirc
  have hle : countIn G S ≤ countIn H S := by
    apply lenSubset (edgeListNodup (induced G S)) (r := edges (induced H S))
    intro e he
    obtain ⟨hg,ht⟩ := (memEdges _).mp he
    exact (memEdges _).mpr ⟨hsub _ hg,ht⟩
  apply Nat.le_trans hle
  rcases kopylovCore hk hconn hf hs with hd|⟨B,hb,hcl,hl,hm⟩
  · exact Nat.le_trans (noCoreBound hn rfl hd) (Nat.le_max_right _ _)
  have hu := saturatedCliqueBound hk hn hconn hf hb hcl
  apply Nat.le_trans _ (kopylovConvex (z := k-card B) hk hn (by omega) (by omega))
  exact coreEdgeBound hb (by omega) (fun _ => kopylovPeel hk hconn hf hs hb hcl hm)

theorem woodallSquare (z r : Nat) : 2*z*r + z ≤ z*z+r*r+r := by
  rcases Nat.le_total z r with h|h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    have h := Nat.zero_le (s*s)
    grind
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  have h := Nat.le_mul_self s
  grind

theorem woodallH {d z : Nat} (hz : 1 ≤ z) (ht : 2*z ≤ d+1)
    (hq : 1 ≤ q) (r : Nat) :
    h (1+q*d+r) (d+2) z ≤ q*chooseTwo (d+1) + chooseTwo (r+1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hh : z*d ≤ chooseTwo (d+1) := by
    have hx := Nat.mul_le_mul_right d ht
    have ht := twiceChoose (d+1)
    grind
  have hm := Nat.mul_le_mul_left a hh
  have hd := twiceChoose (d+1)
  have hr := twiceChoose (r+1)
  have hw := woodallSquare z r
  have hf := twiceChoose (d+2-z)
  have hp := Nat.mul_le_mul_right (z-1) ht
  have he : d+2-z+z = d+2 := by omega
  have hj : 1+(1+a)*d+r+z-(d+2)+1 = a*d+r+z := by rw [Nat.add_mul];omega
  have h1 := congrArg ((d+2-z)*·) he
  have h2 := congrArg ((d+2)*·) he
  have h3 := congrArg (z*·) he
  have h4 := congrArg (z*·) hj
  have h5 := congrArg ((2*z)*·) (show z-1+1=z by omega)
  have h6 := congrArg ((d+1)*·) (show z-1+1=z by omega)
  unfold h
  grind

/-- Sum of the clique contributions from full blocks and the remainder in Woodall's bound. -/
def woodallValue (d a : Nat) :=
  (a/d)*chooseTwo (d+1)+chooseTwo (a%d+1)

theorem woodallValueEq {a d : Nat} (he : a = q*d+r) (hr : r < d) :
    woodallValue d a = q*chooseTwo (d+1)+chooseTwo (r+1) := by
  obtain ⟨h1,h2⟩ := (Nat.div_mod_unique (by omega : 0 < d)).mpr
    (show r+d*q = a ∧ r < d from ⟨by rw [Nat.mul_comm];omega,hr⟩)
  unfold woodallValue
  rw [h1,h2]

theorem woodallAdd {d a b : Nat} (hd : 0 < d) :
    woodallValue d a + woodallValue d b ≤ woodallValue d (a+b) := by
  let i := a/d
  let j := b/d
  let s := a%d
  let t := b%d
  have ha : s+i*d = a := Nat.mod_add_div' a d
  have hb : t+j*d = b := Nat.mod_add_div' b d
  have hs : s < d := Nat.mod_lt a hd
  have ht : t < d := Nat.mod_lt b hd
  change i*chooseTwo (d+1)+chooseTwo (s+1)+(j*chooseTwo (d+1)+chooseTwo (t+1)) ≤ _
  have h1 := twiceChoose (s+1)
  have h2 := twiceChoose (t+1)
  by_cases hp : s+t < d
  · rw [woodallValueEq (by rw [Nat.add_mul];omega : a+b=(i+j)*d+(s+t)) hp,Nat.add_mul]
    have h3 := twiceChoose (s+t+1)
    have := Nat.zero_le (s*t)
    grind
  have he : a+b = (i+j+1)*d+(s+t-d) := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
  rw [woodallValueEq he (by omega),Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have h3 := twiceChoose (d+1)
  have h4 := twiceChoose (s+t-d+1)
  have h5 := Nat.mul_le_mul_right (d-s) (Nat.le_of_lt ht)
  have h6 := congrArg (t*·) (show d-s+s=d by omega)
  have h7 := congrArg (d*·) (show d-s+s=d by omega)
  have h8 := congrArg ((s+t-d)*·) (show s+t-d+d=s+t by omega)
  have h9 := congrArg (d*·) (show s+t-d+d=s+t by omega)
  have h10 := congrArg ((s+t)*·) (show s+t-d+d=s+t by omega)
  grind

theorem woodallCut (hn : 3 ≤ card S) (hc : ¬twoConnected G S) :
    ∃ A B, inside A S ∧ inside B S ∧ 2 ≤ card A ∧ 2 ≤ card B ∧
      card A + card B = card S + 1 ∧ countIn G S ≤ countIn G A + countIn G B := by
  have hx : ∃ x, S x ∧ ¬connected G (without S x) := by
    apply Classical.byContradiction
    intro h
    have hn' : ∀ x, S x → connected G (without S x) :=
      fun x hx => Classical.byContradiction (fun h' => h ⟨x,hx,h'⟩)
    apply hc
    refine ⟨hn,⟨cardPos (by omega),?_⟩,hn'⟩
    intro u v hu hv
    have hz : ∃ z, S z ∧ u ≠ z ∧ v ≠ z := by
      apply Classical.byContradiction
      intro h
      have hl : card S ≤ 2 := lenSubset (distinctVertices S) (r := [u,v])
        (by intro w hw;have hh : S w := vertexMem.mp hw;simp;grind)
      omega
    obtain ⟨z,hz,h1,h2⟩ := hz
    obtain ⟨P,hp,h1,h2⟩ := (hn' z hz).2 u v ⟨hu,h1⟩ ⟨hv,h2⟩
    exact ⟨P,pathWiden hp (fun _ h => h.1),h1,h2⟩
  obtain ⟨x,hx,hc⟩ := hx
  let T := without S x
  have ht : card T + 1 = card S := by
    have hh : (x :: vertices T).Nodup := by simp [T,without,distinctVertices]
    exact lenAgree hh (distinctVertices S) (by intro z;simp [T,without];grind)
  obtain ⟨z,hz⟩ := cardPos (S := T) (by omega)
  obtain ⟨D,hD,hz'⟩ := componentAt G hz
  have hlt : card D < card T := by
    have h : ∃ w, T w ∧ ¬D w := by
      apply Classical.byContradiction
      intro h
      have he : D = T := by
        funext v
        exact propext ⟨hD.1 _,fun hv => Classical.byContradiction (fun h' => h ⟨v,hv,h'⟩)⟩
      rw [he] at hD
      exact hc hD.2.1
    obtain ⟨w,hw,hh⟩ := h
    exact cardStrict hD.1 hw hh
  have hpos : 0 < card D := List.length_pos_of_mem (vertexMem.mpr hz')
  let A := diffV S D
  let B : VSet n := fun v => D v ∨ v = x
  have ha : card A + card D = card S := by
    change (vertices A).length + (vertices D).length = _
    rw [← List.length_append]
    refine lenAgree (List.nodup_append.mpr ⟨distinctVertices _,distinctVertices _,?_⟩)
      (distinctVertices S) ?_
    · rintro a ha b hb rfl
      exact (vertexMem.mp ha).2 (vertexMem.mp hb)
    intro v
    have hs : D v → S v := fun h => (hD.1 _ h).1
    simp [A,diffV]
    grind
  have hb : card D + 1 = card B := by
    have hh : (x :: vertices D).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (hD.1 _ (vertexMem.mp h)).2 rfl,distinctVertices D⟩
    exact lenAgree hh (distinctVertices B) (by intro z;simp [B,Or.comm])
  refine ⟨A,B,fun _ h => h.1,fun _ h => h.elim (fun h => (hD.1 _ h).1)
    (fun h => h.symm ▸ hx),by omega,by omega,by omega,?_⟩
  have hl := lenSubset (edgeListNodup (induced G S))
    (r := edges (induced G A) ++ edges (induced G B)) (by
      intro e he
      have hg := (memEdges _).mp he
      have hh := edgeAdj hg.1
      rw [List.mem_append,memEdges,memEdges]
      by_cases hl : D e.val.1
      · refine .inr ⟨hg.1,.inl hl,?_⟩
        by_cases hy : e.val.2 = x
        · exact .inr hy
        exact .inl (hD.2.2 _ _ hl ⟨hg.2.2,hy⟩ hh)
      by_cases hr : D e.val.2
      · refine .inr ⟨hg.1,?_,.inl hr⟩
        by_cases hy : e.val.1 = x
        · exact .inr hy
        exact .inl (hD.2.2 _ _ hr ⟨hg.2.1,hy⟩ (adjSym hh))
      exact .inl ⟨hg.1,⟨hg.2.1,hl⟩,hg.2.2,hr⟩)
  rw [List.length_append] at hl
  exact hl

theorem woodallInd {d : Nat} (hd : 0 < d) (hs : 0 < card S)
    (hc : circBelow G S (d+2)) :
    countIn G S ≤ woodallValue d (card S-1) := by
  generalize he : card S = a
  induction a using Nat.strongRecOn generalizing S with
  | ind a ih =>
    let q := (a-1)/d
    let r := (a-1)%d
    have hq : r + q*d = a-1 := Nat.mod_add_div' _ _
    have hr : r < d := Nat.mod_lt _ hd
    have hw : woodallValue d (a-1) = q*chooseTwo (d+1)+chooseTwo (r+1) := rfl
    by_cases hsmall : a ≤ d+1
    · have hmax : countIn G S ≤ chooseTwo (card S) := by
        rw [← cliqueCount]
        exact lenSubset (edgeListNodup (induced G S)) (r := edges (endsIn S))
          (fun e h => (memEdges _).mpr ((memEdges _).mp h).2)
      rw [he] at hmax
      by_cases h : a-1 < d
      · rw [woodallValueEq (q := 0) (by simp : a-1 = 0*d+(a-1)) h,
          Nat.zero_mul,Nat.zero_add,show a-1+1 = a by omega]
        exact hmax
      rw [woodallValueEq (by simp;omega : a-1 = 1*d+0) hd,Nat.one_mul]
      rw [show a = d+1 by omega] at hmax
      omega
    by_cases hshort : d ≤ 2
    · have h := egCycleBound (by omega : 2 ≤ d+1) hs
        (G := G) (fun Q hh => Nat.le_of_lt_succ (hc Q hh))
      rw [he] at h
      rw [hw]
      have h' : d = 1 ∨ d = 2 := by omega
      rcases h' with h'|h' <;> have h'' : r = 0 ∨ r = 1 := by omega
      all_goals
        rcases h'' with h''|h'' <;> rw [h',h''] at hq ⊢
        all_goals rw [h'] at h
        all_goals simp [chooseTwo] <;> omega
    by_cases h2 : twoConnected G S
    · have h := kopylovCycle h2 (by omega : d+2 ≤ card S) (by omega) hc
      have hq' : 1 ≤ q := by
        by_cases hq' : q = 0
        · rw [hq',Nat.zero_mul] at hq
          omega
        exact Nat.pos_of_ne_zero hq'
      have hN : card S = 1+q*d+r := by omega
      rw [hN] at h
      rw [hw]
      exact Nat.le_trans h (Nat.max_le.mpr
        ⟨woodallH (by omega) (by omega) hq' r,woodallH (by omega) (by omega) hq' r⟩)
    obtain ⟨A,B,ha,hb,h1,h2,h3,h4⟩ := woodallCut (by omega) h2
    have hA := ih _ (by omega : card A < a) (S := A) (by omega)
      (fun Q h => hc Q ⟨h.1,h.2.1,fun _ hv => ha _ (h.2.2.1 _ hv),h.2.2.2⟩) rfl
    have hB := ih _ (by omega : card B < a) (S := B) (by omega)
      (fun Q h => hc Q ⟨h.1,h.2.1,fun _ hv => hb _ (h.2.2.1 _ hv),h.2.2.2⟩) rfl
    rw [show a-1 = (card A-1)+(card B-1) by omega]
    exact Nat.le_trans h4 (Nat.le_trans (Nat.add_le_add hA hB) (woodallAdd hd))

theorem woodall (hk : 3 ≤ k) (hd : card S = 1+q*(k-2)+r) (hr : r < k-2)
    (hc : circBelow G S k) : countIn G S ≤ q*chooseTwo (k-1)+chooseTwo (r+1) := by
  have h := woodallInd (by omega : 0 < k-2) (by omega : 0 < card S)
    (G := G) (by rw [show k-2+2 = k by omega];exact hc)
  rw [woodallValueEq (by omega : card S-1=q*(k-2)+r) hr,show k-2+1=k-1 by omega] at h
  exact h

theorem coneNotLast (x : Fin n) : x.castSucc ≠ Fin.last n :=
  fun he => Nat.ne_of_lt x.isLt (congrArg Fin.val he)

theorem coneSkip : skip (Fin.last n) = (Fin.castSucc : Fin n → Fin (n+1)) := by
  funext x
  apply Fin.ext
  simp [skip]

/-- Lift an old edge when adjoining a universal vertex. -/
def coneEdge (e : Edge n) : Edge (n+1) :=
  ⟨(e.val.1.castSucc,e.val.2.castSucc),e.property⟩

theorem coneEdgePath (p : WalkList n) :
    pathEdges (p.map Fin.castSucc) = (pathEdges p).map coneEdge := by
  have hs : skipEdge (Fin.last n) = (coneEdge : Edge n → Edge (n+1)) := by
    funext e
    unfold skipEdge coneEdge
    simp [coneSkip]
  have hl := liftPath (Fin.last n) p
  rw [coneSkip,hs] at hl
  exact hl

theorem coneOldEdge (e : Edge n) : cone G (coneEdge e) ↔ G e := by
  constructor
  · rintro (h|⟨x,y,hx,hy,ha⟩)
    · rcases h with h|h
      · exact False.elim (coneNotLast e.val.1 h.symm)
      · exact False.elim (coneNotLast e.val.2 h.symm)
    have h1 : e.val.1 = x := Fin.castSucc_inj.mp hx
    have h2 : e.val.2 = y := Fin.castSucc_inj.mp hy
    subst x y
    exact edgeOfAdj ha e (by simp [onEdges,edgeBetween,e.property])
  exact fun he => Or.inr ⟨_,_,rfl,rfl,edgeAdj he⟩

theorem conePullVertex {x : Fin (n+1)} (hx : x ≠ Fin.last n) :
    ∃ y : Fin n, y.castSucc = x := by
  obtain ⟨y,hy⟩ := skipOnto hx
  rw [coneSkip] at hy
  exact ⟨y,hy⟩

theorem conePullWalk {p : WalkList (n+1)} (hp : Fin.last n ∉ p) :
    ∃ q : WalkList n, q.map Fin.castSucc = p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,rfl⟩ := conePullVertex (x := x) (fun h => hp (List.mem_cons.mpr (Or.inl h.symm)))
    obtain ⟨ys,rfl⟩ := ih (fun h => hp (List.mem_cons_of_mem _ h))
    exact ⟨y::ys,rfl⟩

theorem coneConnectedLast (G : Graph n) {T : VSet (n+1)} (ht : T (Fin.last n)) :
    connected (cone G) T := by
  obtain ⟨B,hb,hx⟩ := componentAt (cone G) ht
  have he : T = B := by
    funext y
    apply propext
    refine ⟨fun hy => ?_,hb.1 y⟩
    by_cases h : Fin.last n = y
    · exact h ▸ hx
    obtain ⟨e,he⟩ := pairExists h
    have hm : e ∈ edgeBetween (Fin.last n) y := by simp [he]
    exact hb.2.2 _ _ hx hy ⟨e,hm,Or.inl (pairEnds hm).1⟩
  exact he.symm ▸ hb.2.1

theorem conePullCard (S : VSet (n+1)) (hs : S (Fin.last n)) :
    card (n := n) (fun x => S x.castSucc) + 1 = card S := by
  let T : VSet n := fun x => S x.castSucc
  have hn (x : Fin n) : x.castSucc ≠ Fin.last n := fun he => Nat.ne_of_lt x.isLt (congrArg Fin.val he)
  have hd : (Fin.last n :: (vertices T).map Fin.castSucc).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,mappedDistinct (distinctVertices T)
      (fun _ _ _ _ he => Fin.castSucc_inj.mp he)⟩
    simp [hn]
  have hl := lenAgree hd (distinctVertices S) (by
    intro x
    induction x using Fin.lastCases with
    | last => simp [hs]
    | cast i => simp [hn,T,Fin.castSucc_inj])
  rw [List.length_cons,List.length_map] at hl
  exact hl

/-- Lift a vertex set and include the new universal vertex. -/
def coneSet (S : VSet n) : VSet (n+1) :=
  fun z => z = Fin.last n ∨ ∃ v, S v ∧ v.castSucc = z

theorem coneSetCast {v : Fin n} : coneSet S v.castSucc ↔ S v := by
  simp [coneSet,coneNotLast,Fin.castSucc_inj]

theorem coneSetCard (S : VSet n) : card (coneSet S) = card S + 1 := by
  rw [← conePullCard _ (.inl rfl)]
  have h : (fun v : Fin n => coneSet S v.castSucc) = S := by
    funext v
    exact propext coneSetCast
  rw [h]

theorem coneSetCount (G : Graph n) (S : VSet n) :
    countIn G S + card S ≤ countIn (cone G) (coneSet S) := by
  let T := without (coneSet S) (Fin.last n)
  let J : Graph (n+1) := fun e => incident e (Fin.last n) ∧ T (other (Fin.last n) e)
  have hT : card T = card S := by
    have h : (Fin.last n :: vertices T).Nodup := by simp [T,without,distinctVertices]
    have h' := lenAgree h (distinctVertices (coneSet S))
      (by intro x; simp [T,without,coneSet];grind)
    change card T + 1 = card (coneSet S) at h'
    rw [coneSetCard] at h'
    exact Nat.succ.inj h'
  have hJ : size J = card S := (starCount _ T (fun h => h.2 rfl)).trans hT
  have hi : ((edges (induced G S)).map coneEdge).Nodup := by
    apply mappedDistinct (edgeListNodup _)
    intro x _ y _ h
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.castSucc_inj.mp (congrArg (fun e : Edge (n+1) => e.val.1) h)
    · exact Fin.castSucc_inj.mp (congrArg (fun e : Edge (n+1) => e.val.2) h)
  have hd : ((edges (induced G S)).map coneEdge ++ edges J).Nodup := by
    refine List.nodup_append.mpr ⟨hi,edgeListNodup _,?_⟩
    rintro e he f hf rfl
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
    rcases ((memEdges _).mp hf).1 with h|h
    · exact coneNotLast g.val.1 h.symm
    exact coneNotLast g.val.2 h.symm
  have h := lenSubset hd (r := edges (induced (cone G) (coneSet S))) (by
    intro e he
    apply (memEdges _).mpr
    rcases List.mem_append.mp he with he|he
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      obtain ⟨hg,h1,h2⟩ := (memEdges _).mp hf
      exact ⟨(coneOldEdge f).mpr hg,coneSetCast.mpr h1,coneSetCast.mpr h2⟩
    obtain ⟨he,ht,_⟩ := (memEdges _).mp he
    refine ⟨Or.inl he,?_⟩
    have hs : coneSet S (Fin.last n) := .inl rfl
    unfold other at ht
    unfold incident at he
    unfold endsIn
    split at ht <;> grind)
  rw [List.length_append,List.length_map] at h
  rw [← hJ]
  exact h

theorem coneSetTwo (hg : connected G S) (hn : 2 ≤ card S) :
    twoConnected (cone G) (coneSet S) := by
  refine ⟨by rw [coneSetCard];omega,coneConnectedLast G (.inl rfl),?_⟩
  intro z _
  by_cases h : Fin.last n = z
  · subst z
    obtain ⟨a,ha⟩ := hg.1
    refine ⟨⟨a.castSucc,coneSetCast.mpr ha,coneNotLast a⟩,?_⟩
    intro i j hi hj
    obtain ⟨u,rfl⟩ := conePullVertex hi.2
    obtain ⟨v,rfl⟩ := conePullVertex hj.2
    obtain ⟨q,hp,h1,h2⟩ := hg.2 u v (coneSetCast.mp hi.1) (coneSetCast.mp hj.1)
    refine ⟨q.map Fin.castSucc,⟨by simp [hp.1],mappedDistinct hp.2.1
      (fun _ _ _ _ he => Fin.castSucc_inj.mp he),?_,?_⟩,
      by simp [h1],by simp [h2]⟩
    · intro w hw
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
      exact ⟨coneSetCast.mpr (hp.2.2.1 _ hl),coneNotLast l⟩
    intro e he
    unfold pathGraph onEdges at he
    rw [coneEdgePath] at he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact (coneOldEdge f).mpr (hp.2.2.2 _ hf)
  exact coneConnectedLast G ⟨.inl rfl,h⟩

theorem coneSetCirc (hno : ¬hasPath G S (p+1)) :
    circBelow (cone G) (coneSet S) (p+2) := by
  have short {P : WalkList (n+1)} (hd : P.Nodup) (hl : linked (cone G) P)
      (hx : Fin.last n ∉ P) (hs : inside (verts P) (coneSet S)) : P.length < p+1 := by
    obtain ⟨q,rfl⟩ := conePullWalk hx
    rw [List.length_map]
    apply Nat.lt_of_not_ge
    intro h
    apply hno
    apply pathLengthDown _ (by omega) h
    refine ⟨by intro he; simp [he] at h,?_,?_,?_⟩
    · simpa [List.Nodup,List.pairwise_map,Ne,Fin.castSucc_inj] using hd
    · intro w hw
      have h' := hs w.castSucc (List.mem_map.mpr ⟨_,hw,rfl⟩)
      exact coneSetCast.mp h'
    intro e he
    apply (coneOldEdge e).mp
    apply hl
    unfold pathGraph onEdges
    rw [coneEdgePath]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  intro P h
  have h' : cycleOn (cone G) (allV (n+1)) P := ⟨h.1,h.2.1,fun _ _ => trivial,h.2.2.2⟩
  by_cases hx : Fin.last n ∈ P
  · obtain ⟨q,hq,he,h1⟩ := cycleStart h' hx
    obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp h1
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hq.2.1
    have hl := (linkSplit (P := [Fin.last n]) (Q := r) hq.2.2.2).2
    have := short hd hl hn (fun _ hr => h.2.2.1 _ (he.mem_iff.mpr (List.mem_cons.mpr (.inr hr))))
    rw [he.length_eq,List.length_cons]
    omega
  have := short h.2.1 (openCycle h').1.2.2.2 hx h.2.2.1
  omega

theorem fsAvoidSmall {P : WalkList n} (hp : pathOn G (allV n) P)
    (hs : card S < P.length) (he : ∀ e, G e → endsIn S e ∨ endsIn (outside S) e) :
    ∀ z ∈ P, ¬ S z := by
  intro z hz h
  have hl : inside (verts P) S := by
    apply propagate (pathVertexConnected hp) hz h
    rintro i j hi _ _ ⟨e,hg,hf⟩
    have := pairVertices hg
    have hh := he e hf
    unfold endsIn outside at hh
    grind
  have hle := cardMono hl
  rw [cardList hp.2.1] at hle
  omega

theorem fsLowerGraph {L : WalkList n} (hk : 2 ≤ k) (hd : L.length = q*(k-1)+r)
    (hr : r < k-1) (hl : L.Nodup) :
    ∃ H : Graph n, size H = q*chooseTwo (k-1)+chooseTwo r ∧
      subgraph H (endsIn (verts L)) ∧ ¬hasPath H (allV n) k := by
  induction q generalizing L with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add] at hd ⊢
    refine ⟨endsIn (verts L),by rw [cliqueCount,cardList hl,hd],fun _ h => h,?_⟩
    rintro ⟨P,hp,hk'⟩
    have hn := fsAvoidSmall hp (S := verts L) (by rw [cardList hl];omega)
      (fun _ h => .inl h)
    match P with
    | [] | [_] => simp at hk';omega
    | x::y::t =>
      obtain ⟨e,he,h⟩ := indexAdj (i := 0) (x := x) (y := y) hp.2.2.2 hp.2.1 rfl rfl
      apply hn x (by simp)
      rcases (pairEnds he).1 with h'|h'
      · exact h'.symm ▸ h.1
      exact h'.symm ▸ h.2
  | succ q ih =>
    let U := L.take (k-1)
    let V := L.drop (k-1)
    have he : L = U++V := (List.take_append_drop _ _).symm
    rw [Nat.succ_mul] at hd
    have hu : U.length = k-1 := by unfold U;rw [List.length_take,Nat.min_eq_left (by omega)]
    have hv : V.length = q*(k-1)+r := by unfold V;rw [List.length_drop];omega
    rw [he] at hl
    obtain ⟨hU,hV,ha⟩ := List.nodup_append.mp hl
    obtain ⟨H,hH,hsub,hno⟩ := ih hv hV
    have ho : subgraph H (endsIn (outside (verts U))) := by
      intro e h
      have hs := hsub e h
      exact ⟨fun h => ha _ h _ hs.1 rfl,fun h => ha _ h _ hs.2 rfl⟩
    let J : Graph n := fun e => H e ∨ endsIn (verts U) e
    refine ⟨J,?_,?_,?_⟩
    · rw [splitSize J H (endsIn (verts U)) (fun _ => Iff.rfl)
        (fun e hh hu => (ho e hh).1 hu.1),hH,cliqueCount,cardList hU,hu,Nat.succ_mul]
      omega
    · intro e h
      rw [he]
      rcases h with h|h
      · exact ⟨List.mem_append.mpr (.inr (hsub _ h).1),List.mem_append.mpr (.inr (hsub _ h).2)⟩
      exact ⟨List.mem_append.mpr (.inl h.1),List.mem_append.mpr (.inl h.2)⟩
    rintro ⟨P,hp,hk'⟩
    have hn := fsAvoidSmall hp (S := verts U) (by rw [cardList hU];omega)
      (fun e h => h.elim (fun h => .inr (ho _ h)) .inl)
    refine hno ⟨P,⟨hp.1,hp.2.1,hp.2.2.1,?_⟩,hk'⟩
    intro e hg
    exact (hp.2.2.2 e hg).resolve_right (fun h => hn _ (pathEnds hg _ (.inl rfl)) h.1)

theorem fsLower (hk : 2 ≤ k) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    q*chooseTwo (k-1)+chooseTwo r ≤ exPath n k := by
  obtain ⟨H,hH,_,hno⟩ := fsLowerGraph hk (L := vertices (allV n))
    (by change card (allV n) = _;rw [cardAll,hd]) hr (distinctVertices _)
  have hcap : size H ≤ n*n := by
    have hsize : size H ≤ size (complete n) :=
      lenSubset (edgeListNodup _) (fun e _ => (memEdges e).mpr trivial)
    rw [completeCount] at hsize
    have := twiceChoose n
    omega
  have h := Nat.le_refl (exPath n k)
  unfold exPath maxUpTo at h
  rw [← hH]
  exact ((scanBound _ _ _ _).mp h).2 _ (List.mem_range.mpr (Nat.lt_succ_of_le hcap))
    ⟨H,rfl,hno⟩

theorem fsUpper (hk : 2 ≤ k) (hd : card S = q*(k-1)+r) (hr : r < k-1)
    (hno : ¬ hasPath G S k) :
    countIn G S ≤ q*chooseTwo (k-1)+chooseTwo r := by
  have hc := coneSetCirc (p := k-1) (G := G) (S := S)
    (by rw [show k-1+1=k by omega];exact hno)
  have hi := coneSetCount G S
  have h := woodall (by omega) (q := q) (r := r)
    (by rw [coneSetCard,hd,show k-1+2-2=k-1 by omega];omega)
    (by omega) hc
  rw [show k-1+2-1=k-1+1 by omega,nextChoose,nextChoose,Nat.mul_add] at h
  omega

theorem faudreeSchelp (hk : 2 ≤ k) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    exPath n k = q*chooseTwo (k-1)+chooseTwo r := by
  apply Nat.le_antisymm _ (fsLower hk hd hr)
  unfold exPath maxUpTo
  rw [scanBound]
  refine ⟨Nat.zero_le _,?_⟩
  rintro _ _ ⟨H,rfl,hno⟩
  have h := fsUpper hk (q := q) (by rw [cardAll];exact hd) hr hno
  have he : induced H (allV n) = H := by
    funext e
    simp [induced,endsIn,allV]
  rw [countIn,he] at h
  exact h

theorem coneHShift {N z : Nat} (hp : p ≤ N) (hz : z ≤ p) :
    h (N+1) (p+2) (z+1) = h N p z + N := by
  have h1 := twiceChoose (p-z+1)
  have h2 := twiceChoose (p-z)
  unfold h
  rw [show p+2-(z+1)=p-z+1 by omega,show N+1+(z+1)-(p+2)=N+z-p by omega,
    Nat.succ_mul]
  rw [Nat.succ_mul (p-z),Nat.mul_succ (p-z)] at h1
  omega

theorem connectedPathBound (hc : connected G S) (hp : 4 ≤ p) (hb : p+1 ≤ card S)
    (hno : ¬ hasPath G S (p+1)) :
    countIn G S ≤ max (h (card S) p 1) (h (card S) p ((p-1)/2)) := by
  have hh := kopylovCycle (coneSetTwo hc (by omega)) (by rw [coneSetCard];omega)
    (by omega) (coneSetCirc hno)
  have hl := coneSetCount G S
  rw [coneSetCard,show (p+2-1)/2 = (p-1)/2+1 by omega,
    coneHShift (by omega) (by omega),coneHShift (by omega) (by omega)] at hh
  omega

theorem ore (hs : 3 ≤ card S)
    (hd : ∀ x y, S x → S y → x ≠ y → ¬ adj G x y →
      card S ≤ degreeIn G S x + degreeIn G S y) : hasCycle G S (card S) := by
  let H := induced G S
  have hin : ∀ u v, adj H u v → S v := by
    rintro u v ⟨e,h,_,he⟩
    rcases (pairEnds h).2.1 with rfl|rfl
    · exact he.1
    exact he.2
  have had : ∀ u v, S u → S v → adj G u v → adj H u v := by
    rintro u v hu hv ⟨e,h,he⟩
    have := pairVertices h
    exact ⟨e,h,he,by unfold endsIn;grind⟩
  obtain ⟨z,hz⟩ := cardPos (S := S) (by omega)
  obtain ⟨B,hb,hz'⟩ := componentAt H hz
  have heq : B = S := by
    apply funext
    intro y
    apply propext
    refine ⟨hb.1 _,fun hy => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hne : z ≠ y := fun h => hn (h ▸ hz')
    have hno : ¬ adj H z y := fun h => hn (hb.2.2 _ _ hz' hy h)
    have hsum : card S ≤ deg H z + deg H y :=
      hd z y hz hy hne (fun h => hno (had z y hz hy h))
    have ha : apart (neighbors H z) (neighbors H y) := by
      intro v hv hw
      have hv' := hb.2.2 _ _ hz' (hin _ _ hv) hv
      exact hn (hb.2.2 _ _ hv' hy (adjSym hw))
    have h1 : inside (neighbors H z) (without S z) :=
      fun _ h => ⟨hin _ _ h,(adjNe h).symm⟩
    have h2 : inside (neighbors H y) (without S z) := by
      intro v h
      refine ⟨hin _ _ h,?_⟩
      intro eq
      subst v
      exact hno (adjSym h)
    have hle : deg H z + deg H y ≤ card (without S z) := disjointCard ha h1 h2
    have hlt : card (without S z) < card S :=
      cardStrict (fun _ h => h.1) hz (fun h => h.2 rfl)
    omega
  subst B
  have hc : component H (allV n) S :=
    ⟨fun _ _ => trivial,hb.2.1,fun _ _ _ _ h => hin _ _ h⟩
  obtain ⟨P,hp⟩ := getLongest H hz
  have hlen : 2 ≤ P.length := by
    have ht : ∃ y, S y ∧ z ≠ y := by
      apply Classical.byContradiction
      intro h
      have hu : card S ≤ 1 := lenSubset (distinctVertices S) (r := [z])
        (fun v hv => List.mem_singleton.mpr (by
          apply Classical.byContradiction
          intro hn
          exact h ⟨v,vertexMem.mp hv,Ne.symm hn⟩))
      omega
    obtain ⟨y,hy,hne⟩ := ht
    obtain ⟨Q,hq,h1,h2⟩ := hb.2.1.2 _ _ hz hy
    apply Nat.le_trans _ (hp.2 _ hq)
    match Q with
    | [] => simp at h1
    | [v] => simp at h1 h2;grind
    | v::u::t => simp
  have hlen' : P.length ≤ card S := by
    rw [← cardList hp.1.2.1]
    exact cardMono hp.1.2.2.1
  have hl := List.head?_eq_some_head hp.1.1
  have hr := List.getLast?_eq_some_getLast hp.1.1
  have hcycle : ∃ Q i j, longest H S Q ∧ P.Perm Q ∧ Q.head? = some i ∧
      Q.getLast? = some j ∧ adj H j i := by
    have hx := hp.1.2.2.1 _ (List.mem_of_head? hl)
    have hy := hp.1.2.2.1 _ (List.mem_of_getLast? hr)
    by_cases h : adj G (P.head hp.1.1) (P.getLast hp.1.1)
    · exact ⟨P,_,_,hp,List.Perm.refl _,hl,hr,adjSym (had _ _ hx hy h)⟩
    have hne : P.head hp.1.1 ≠ P.getLast hp.1.1 := by
      intro he
      rw [List.head?_eq_getElem?,he] at hl
      rw [List.getLast?_eq_getElem?] at hr
      have := indexUnique hp.1.2.1 hl hr
      omega
    exact closeLongest hc hp hl hr (Nat.le_trans hlen' (hd _ _ hx hy hne h))
  obtain ⟨Q,i,j,hq,hperm,h1,h2,ha⟩ := hcycle
  have hlq := longestSpans hb.2.1 hq h1 h2 ha
  have hle := hperm.length_eq
  refine ⟨Q,⟨by omega,hq.1.2.1,hq.1.2.2.1,?_⟩,by omega⟩
  have hh : linked H (Q ++ Q.take 1) := by
    rw [List.take_one,h1]
    exact linkJoin hq.1.2.2.2 (Q := [i])
      (by simp [linked,subgraph,pathGraph,onEdges,pathEdges]) h2 rfl ha
  exact fun e he => (hh e he).1

-- Appendix A, Hall's theorem for finite lists of choices.
/-- Union of the available sets indexed by I in the distinct representatives problem. -/
def hallChoices (A : Fin r → VSet n) (I : VSet r) : VSet n :=
  fun x => ∃ i, I i ∧ A i x

theorem hallCardPos {I : VSet r} {i : Fin r} (hi : I i) : 0 < card I := by
  have h : inside (verts [i]) I := fun j hj => (List.mem_singleton.mp hj).symm ▸ hi
  have h' := cardMono h
  rw [cardList (by simp)] at h'
  exact h'

theorem hallSubset (z : Fin n) (k : Nat) (T : VSet r) (A : Fin r → VSet n)
    (ht : card T ≤ k) (hh : ∀ I, inside I T → card I ≤ card (hallChoices A I)) :
    ∃ f : Fin r → Fin n, (∀ i, T i → A i (f i)) ∧
      ∀ i j, T i → T j → f i = f j → i = j := by
  induction k generalizing T A with
  | zero =>
    have h (i : Fin r) (hi : T i) : False := by have := hallCardPos hi; omega
    exact ⟨fun _ => z,fun i hi => (h i hi).elim,fun i _ hi => (h i hi).elim⟩
  | succ k ih =>
    by_cases hex : ∃ i, T i
    case neg =>
      exact ⟨fun _ => z,fun i hi => (hex ⟨i,hi⟩).elim,fun i _ hi => (hex ⟨i,hi⟩).elim⟩
    by_cases htight : ∃ I, inside I T ∧ 0 < card I ∧ card I < card T ∧
        card I = card (hallChoices A I)
    · -- A proper tight set uses up all its available choices.
      obtain ⟨I,hI,hpos,hlt,heq⟩ := htight
      let U := hallChoices A I
      let J := diffV T I
      let D := fun i => diffV (A i) U
      have hJ : inside J T := fun _ h => h.1
      have hdis : apart I J := fun _ hi hj => hj.2 hi
      have hj := disjointCard hdis hI hJ
      have hrest (R : VSet r) (hr : inside R J) : card R ≤ card (hallChoices D R) := by
        have hd := disjointCard (S := I) (T := R) (B := unionV I R)
          (fun i hi h => hdis i hi (hr i h)) (fun _ h => Or.inl h) (fun _ h => Or.inr h)
        have hsum := hh (unionV I R) (fun i h => h.elim (hI i) (fun h => hJ i (hr i h)))
        have hle : card (hallChoices A (unionV I R)) ≤ card U + card (hallChoices D R) := by
          have h := lenSubset (distinctVertices (hallChoices A (unionV I R)))
            (r := vertices U ++ vertices (hallChoices D R)) (by
              intro x hx
              obtain ⟨i,hi,hix⟩ := vertexMem.mp hx
              rw [List.mem_append,vertexMem,vertexMem]
              by_cases hu : U x
              · exact Or.inl hu
              have hir := hi.resolve_left (fun h => hu ⟨i,h,hix⟩)
              exact Or.inr ⟨i,hir,hix,hu⟩)
          rw [List.length_append] at h
          exact h
        change card I = card U at heq
        omega
      obtain ⟨f,hf,hfi⟩ := ih I A (by omega) (fun R hr => hh R (fun i hi => hI i (hr i hi)))
      obtain ⟨g,hg,hgi⟩ := ih J D (by omega) hrest
      refine ⟨fun i => if I i then f i else g i,?_,?_⟩
      · intro i hi
        by_cases h : I i
        · simpa [h] using hf i h
        simpa [h] using (hg i ⟨hi,h⟩).1
      intro i j hi hj he
      by_cases h₁ : I i <;> by_cases h₂ : I j <;> simp only [h₁,h₂,ite_true,ite_false] at he
      · exact hfi i j h₁ h₂ he
      · exact ((hg j ⟨hj,h₂⟩).2 ⟨i,h₁,he ▸ hf i h₁⟩).elim
      · exact ((hg i ⟨hi,h₁⟩).2 ⟨j,h₂,he.symm ▸ hf j h₂⟩).elim
      exact hgi i j ⟨hi,h₁⟩ ⟨hj,h₂⟩ he
    -- In the strict case, reserve any available choice for one index.
    obtain ⟨i,hi⟩ := hex
    have hsing := hh (verts [i]) (fun j hj => (List.mem_singleton.mp hj).symm ▸ hi)
    rw [cardList (by simp),List.length_singleton] at hsing
    obtain ⟨x,j,hj,hjx⟩ := cardPos hsing
    have hix : A i x := (List.mem_singleton.mp hj) ▸ hjx
    let J := without T i
    let D := fun j => without (A j) x
    have hlt : card J < card T := cardStrict (fun _ h => h.1) hi (fun h => h.2 rfl)
    have hrest (R : VSet r) (hr : inside R J) : card R ≤ card (hallChoices D R) := by
      by_cases hzero : card R = 0
      · omega
      have hrT : inside R T := fun j h => (hr j h).1
      have hr' := cardMono hr
      have h := hh R hrT
      have hne : card R ≠ card (hallChoices A R) :=
        fun he => htight ⟨R,hrT,by omega,by omega,he⟩
      have hle : card (hallChoices A R) ≤ card (hallChoices D R)+1 := by
        apply lenSubset (distinctVertices _) (r := x::vertices (hallChoices D R))
        intro y hy
        obtain ⟨j,hj,hjy⟩ := vertexMem.mp hy
        rw [List.mem_cons,vertexMem]
        by_cases he : y = x
        · exact Or.inl he
        exact Or.inr ⟨j,hj,hjy,he⟩
      omega
    obtain ⟨g,hg,hgi⟩ := ih J D (by omega) hrest
    refine ⟨fun j => if j = i then x else g j,?_,?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j;simpa using hix
      simpa [h] using (hg j ⟨hj,h⟩).1
    intro j l hj hl he
    by_cases h₁ : j = i <;> by_cases h₂ : l = i
    · exact h₁.trans h₂.symm
    · have h' : x = g l := by simpa [h₁,h₂] using he
      exact ((hg l ⟨hl,h₂⟩).2 h'.symm).elim
    · have h' : g j = x := by simpa [h₁,h₂] using he
      exact ((hg j ⟨hj,h₁⟩).2 h').elim
    exact hgi j l ⟨hj,h₁⟩ ⟨hl,h₂⟩ (by simpa [h₁,h₂] using he)

theorem hall (A : Fin r → VSet n)
    (hh : ∀ I : VSet r, card I ≤ card (n := n) (fun x => ∃ i, I i ∧ A i x)) :
    ∃ f : Fin r → Fin n, (∀ i, A i (f i)) ∧ ∀ i j, f i = f j → i = j := by
  cases r with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ r =>
    have h := hh (allV (r+1))
    rw [cardAll] at h
    obtain ⟨z,_⟩ := cardPos (Nat.lt_of_lt_of_le (Nat.succ_pos _) h)
    obtain ⟨f,hf,hfi⟩ := hallSubset z (r+1) (allV _) A (cardLe _) (fun I _ => hh I)
    exact ⟨f,fun i => hf i trivial,fun i j => hfi i j trivial trivial⟩

/- §3.1, (3.2). A partition lists all nonempty classes exactly once. -/
/-- A candidate partition presented as a list of vertex sets. -/
abbrev Parts (n : Nat) := List (VSet n)
/-- Distinct nonempty, pairwise disjoint parts covering all host vertices. -/
def partition (P : Parts n) :=
  P.Nodup ∧ (∀ S ∈ P, ∃ x, S x) ∧ (∀ x, ∃ S ∈ P, S x) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T → apart S T
/-- Edges with no part containing both endpoints. -/
def crossing (P : Parts n) : Graph n := fun e => ¬ ∃ S ∈ P, endsIn S e
/-- Number of colors represented on edges between parts. -/
def crossCount (c : Coloring n) (P : Parts n) := (colors c (crossing P)).length
/-- The number of vertices minus the number of parts plus the number of crossing colors. -/
def cost (c : Coloring n) (P : Parts n) := n - P.length + crossCount c P
/-- Largest possible size of a rainbow forest. -/
def rankColors (c : Coloring n) := maxUpTo n fun j =>
  ∃ G, forest G ∧ rainbow c G ∧ size G = j
/-- A partition into the connected components of G. -/
def componentsOf (G : Graph n) (P : Parts n) :=
  partition P ∧ ∀ S ∈ P, component G (allV n) S
/-- Largest excess of the resulting component count over the number of deleted colors. -/
def colorDefect (c : Coloring n) := maxUpTo n fun j =>
  ∃ (I : List Nat) (P : Parts n), I.Nodup ∧ componentsOf (discard c (complete n) I) P ∧
    j + I.length = P.length

-- Internal consequences for long paths and cycles.
/-- A rainbow representative of the noncrossing colors that connects every part internally. -/
def internalRep (c : Coloring n) (P : Parts n) (G : Graph n) :=
  partition P ∧ rainbow c G ∧ (∀ S ∈ P, connected G S) ∧
  (∀ e, G e → ¬ crossing P e ∧ c e ∉ colors c (crossing P)) ∧
  ∀ e, c e ∉ colors c (crossing P) → ∃ f, G f ∧ c f = c e

theorem acyclicEndpointBound {x : Fin n} {t : WalkList n} (hp : longest G S (x::t))
    (hno : ¬ ∃ P, cycleOn G (allV n) P) : degreeIn G S x ≤ 1 := by
  have ht : inside (neighbors (induced G S) x) (verts (t.take 1)) := by
    intro y hy
    obtain ⟨e,he,hg,hS⟩ := hy
    have ha : adj G y x := adjSym ⟨e,he,hg⟩
    have hy' : S y := by
      rcases (pairEnds he).2.1 with rfl|rfl
      · exact hS.1
      exact hS.2
    have hmem : y ∈ x::t := by
      apply Classical.byContradiction
      intro h
      have := hp.2 _ (pathPrepend hp.1 rfl ha hy' h)
      simp only [List.length_cons] at this;omega
    have hu := (List.mem_cons.mp hmem).resolve_left (adjNe ha)
    cases t with
    | nil => simp at hu
    | cons w u =>
      rcases List.mem_cons.mp hu with rfl|hu
      · simp [verts]
      obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hu
      let Q := x::w::(U ++ [y])
      have hq : x::w::(U ++ y::V) = Q ++ V := by simp [Q]
      rw [hq] at hp
      have hh : linked G Q := (linkSplit (P := Q) (Q := V) (G := G) hp.1.2.2.2).1
      have hr : Q.getLast? = some y := by
        change ((x::w::U) ++ [y]).getLast? = some y
        rw [List.getLast?_append];rfl
      apply False.elim
      apply hno
      refine ⟨Q,⟨by simp [Q],(List.nodup_append.mp hp.1.2.1).1,fun _ _ => trivial,?_⟩⟩
      exact linkJoin hh (Q := [x])
        (by simp [linked,subgraph,pathGraph,onEdges,pathEdges]) hr rfl ha
  have hh := cardMono ht
  rw [cardList ((List.nodup_cons.mp hp.1.2.1).2.sublist (List.take_sublist _ _)),
    List.length_take] at hh
  exact Nat.le_trans hh (Nat.min_le_left _ _)

theorem connectedEnlarge {H : Graph n} (hc : connected G S)
    (hi : ∀ e, G e → endsIn S e → H e) : connected H S := by
  refine ⟨hc.1,?_⟩
  intro x y hx hy
  obtain ⟨P,hp,hh,ht⟩ := hc.2 _ _ hx hy
  refine ⟨P,⟨hp.1,hp.2.1,hp.2.2.1,?_⟩,hh,ht⟩
  intro e he
  exact hi _ (hp.2.2.2 _ he)
    ⟨hp.2.2.1 _ (pathEnds he _ (.inl rfl)),hp.2.2.1 _ (pathEnds he _ (.inr rfl))⟩

theorem forestUpper (hf : forest G) (hs : ∃ x, S x) : countIn G S + 1 ≤ card S := by
  generalize he : card S = t
  induction t using Nat.strongRecOn generalizing S with
  | ind t ih =>
    obtain ⟨z,hz⟩ := hs
    have hpos : 0 < card S := List.length_pos_of_mem (vertexMem.mpr hz)
    by_cases h : t = 1
    · have hle : countIn G S ≤ chooseTwo (card S) := by
        rw [← cliqueCount]
        exact lenSubset (edgeListNodup (induced G S)) (r := edges (endsIn S))
          (fun e h => (memEdges _).mpr ((memEdges _).mp h).2)
      rw [he,h] at hle
      change countIn G S ≤ 0 at hle
      omega
    obtain ⟨P,hp⟩ := getLongest G hz
    obtain ⟨x,U,rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
    have hx : S x := hp.1.2.2.1 _ (by simp [verts])
    have hc : card (without S x) + 1 = card S := by
      have hh : (x :: vertices (without S x)).Nodup := by simp [without,distinctVertices]
      exact lenAgree hh (distinctVertices S) (by intro v; simp [without];grind)
    have hle := ih (card (without S x)) (by omega) (S := without S x) (cardPos (by omega)) rfl
    have hd := acyclicEndpointBound hp (by
      rintro ⟨Q,hq⟩
      exact Nat.not_lt_of_ge hq.1 (hf Q hq))
    have := egVertexDelete G S x
    omega

theorem forestCount (hf : forest G) (hs : ∃ x, S x) :
    countIn G S + 1 ≤ card S ∧ (countIn G S + 1 = card S → connected G S) := by
  refine ⟨forestUpper hf hs,?_⟩
  intro he
  obtain ⟨x,hx⟩ := hs
  obtain ⟨B,hb,hbx⟩ := componentAt (induced G S) (S := allV n) (x := x) trivial
  have hsub : inside B S := by
    apply propagate hb.2.1 hbx hx
    rintro i j _ _ _ ⟨e,hm,_,h1,h2⟩
    rcases (pairEnds hm).2.1 with rfl|rfl
    · exact h1
    exact h2
  have hcon : connected G B := connectedEnlarge hb.2.1 (fun _ h _ => h.1)
  have heq : S = B := by
    funext y
    apply propext
    refine ⟨fun hy => ?_,hsub _⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨h1,h2⟩ := egComponentSplit hb hsub
    have hu := forestUpper hf (S := B) ⟨x,hbx⟩
    have hv := forestUpper hf (S := diffV S B) ⟨y,hy,hn⟩
    omega
  rw [heq]
  exact hcon

-- Sum the tree bound over a subfamily and retain the equality condition.
theorem forestPartSum {P A : Parts n} {U : VSet n}
    (hp : partition P) (hf : forest G) (hd : A.Nodup)
    (ha : ∀ S ∈ A, S ∈ P) (hu : ∀ x, U x ↔ ∃ S ∈ A, S x) :
    let H : Graph n := fun e => G e ∧ ∃ S ∈ A, endsIn S e
    size H + A.length ≤ card U ∧
      (size H + A.length = card U → ∀ S ∈ A, connected G S) := by
  induction A generalizing U with
  | nil =>
    have hem : (completeEdges n).filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    simp [size,edges,hem]
  | cons S A ih =>
    intro H
    let V : VSet n := fun x => ∃ D ∈ A, D x
    let J : Graph n := fun e => G e ∧ ∃ D ∈ A, endsIn D e
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    have hs := ha S (by simp)
    have hA : ∀ D ∈ A, D ∈ P := fun D h => ha D (List.mem_cons_of_mem _ h)
    have hdis : apart S V := by
      rintro x hx ⟨D,hD,hx'⟩
      exact hp.2.2.2 S hs D (hA D hD) (by intro he; subst D; contradiction) _ hx hx'
    have hv : ∀ x, U x ↔ S x ∨ V x := by intro x; simp [hu,V]
    have hc : card U = card S + card V := by
      change (vertices U).length = (vertices S).length + (vertices V).length
      rw [← List.length_append]
      refine lenAgree (distinctVertices _) (List.nodup_append.mpr
        ⟨distinctVertices _,distinctVertices _,?_⟩) (by intro x;simp [hv])
      rintro x hx y hy rfl
      exact hdis x (vertexMem.mp hx) (vertexMem.mp hy)
    have he : size H = countIn G S + size J := by
      apply splitSize
      · intro e
        simp only [H,J,induced,List.mem_cons]
        grind
      rintro e he ⟨_,D,hD,h'⟩
      exact hdis _ he.2.1 ⟨D,hD,h'.1⟩
    obtain ⟨hl,hcon⟩ := ih (U := V) hnd hA (fun _ => Iff.rfl)
    change size J + A.length ≤ card V at hl
    obtain ⟨hs',hscon⟩ := forestCount hf (hp.2.1 S hs)
    rw [he,hc,List.length_cons]
    refine ⟨by omega,?_⟩
    intro heq D hD
    rcases List.mem_cons.mp hD with rfl|hD
    · exact hscon (by omega)
    exact hcon (show size J + A.length = card V by omega) _ hD

theorem forestPartitionCount {P : Parts n} (hp : partition P) (hf : forest G) :
    size (fun e => G e ∧ ¬ crossing P e) + P.length ≤ n ∧
      (size (fun e => G e ∧ ¬ crossing P e) + P.length = n → ∀ S ∈ P, connected G S) := by
  have h := forestPartSum (U := allV n) hp hf hp.1 (fun _ h => h)
    (fun x => iff_of_true trivial (hp.2.2.1 x))
  simpa only [cardAll,crossing,not_not] using h

theorem rainbowCrossCount {P : Parts n} (hr : rainbow c G) :
    size (fun e => G e ∧ crossing P e) ≤ crossCount c P ∧
      (size (fun e => G e ∧ crossing P e) = crossCount c P →
        ∀ e, crossing P e → ∃ f, G f ∧ crossing P f ∧ c f = c e) := by
  let H : Graph n := fun e => G e ∧ crossing P e
  let L := (edges H).map c
  have hd : L.Nodup := mappedDistinct (edgeListNodup H)
    (fun _ h _ h' => repInject hr ((memEdges _).mp h).1 ((memEdges _).mp h').1)
  have hs : ∀ i ∈ L, i ∈ colors c (crossing P) := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (memColors _).mpr ⟨e,((memEdges _).mp he).2,rfl⟩
  have hlen : L.length = size H := List.length_map _
  have hle : L.length ≤ crossCount c P := lenSubset hd hs
  change size H ≤ crossCount c P ∧ (size H = crossCount c P → _)
  refine ⟨by omega,?_⟩
  intro heq e he
  have hm : c e ∈ L := by
    apply Classical.byContradiction
    intro hn
    have h : (c e :: L).length ≤ crossCount c P :=
      lenSubset (List.nodup_cons.mpr ⟨hn,hd⟩) (r := colors c (crossing P)) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact (memColors _).mpr ⟨e,he,rfl⟩
        exact hs i hi)
    rw [List.length_cons] at h
    omega
  obtain ⟨f,hf,he'⟩ := List.mem_map.mp hm
  exact ⟨f,((memEdges _).mp hf).1,((memEdges _).mp hf).2,he'⟩

theorem partitionEdgeSplit (G : Graph n) (P : Parts n) :
    size G = size (fun e => G e ∧ ¬ crossing P e) + size (fun e => G e ∧ crossing P e) :=
  splitSize _ _ _ (by grind) (fun _ h h' => h.2 h'.2)

theorem forestCost {P : Parts n} (hp : partition P) (hf : forest G) (hr : rainbow c G) :
    size G ≤ cost c P := by
  have := (forestPartitionCount hp hf).1
  have := (rainbowCrossCount (P := P) hr).1
  rw [partitionEdgeSplit G P,cost]
  omega

theorem tightPartition {P : Parts n} (hp : partition P) (he : cost c P = rankColors c)
    (hf : forest G) (hr : rainbow c G) (hm : size G = rankColors c) :
    (∀ S ∈ P, connected G S) ∧ (∀ e, crossing P e → ∃ f, G f ∧ crossing P f ∧ c f = c e) ∧
    ∃ R, internalRep c P R ∧ ∀ e, G e → ¬ crossing P e → R e := by
  obtain ⟨hi,hcon⟩ := forestPartitionCount hp hf
  obtain ⟨hx,hcov⟩ := rainbowCrossCount (P := P) hr
  rw [partitionEdgeSplit G P] at hm
  unfold cost at he
  have hS := hcon (by omega)
  have hC := hcov (by omega)
  obtain ⟨D,hd,hG⟩ := extendRainbow hr
  let R : Graph n := fun e => D e ∧ ¬ crossing P e
  have hR : ∀ e, G e → ¬ crossing P e → R e := fun e hg hn => ⟨hG e hg,hn⟩
  refine ⟨hS,hC,R,⟨hp,?_,?_,?_,?_⟩,hR⟩
  · exact rainbowOf (fun _ _ h h' => repInject hd.1 h.1 h'.1)
  · intro S hs
    exact connectedEnlarge (hS S hs) (fun e hg hb => hR _ hg (fun h => h ⟨S,hs,hb⟩))
  · intro e h
    refine ⟨h.2,?_⟩
    intro hi
    obtain ⟨f,hf,he'⟩ := (memColors _).mp hi
    obtain ⟨g,hg,hg',heq⟩ := hC f hf
    have : g = e := repInject hd.1 (hG g hg) h.1 (heq.trans he')
    exact h.2 (this ▸ hg')
  intro e hn
  obtain ⟨f,hf,he'⟩ := hd.2 e
  exact ⟨f,⟨hf,fun h => hn ((memColors _).mpr ⟨f,h,he'⟩)⟩,he'⟩

theorem partitionSize {P : Parts n} (hp : partition P) (hn : 0 < n) : P.length ≤ n := by
  let f : VSet n → Fin n := fun S => if h : S ∈ P then Classical.choose (hp.2.1 S h) else ⟨0,hn⟩
  have hf : ∀ S ∈ P, S (f S) := by
    intro S h
    simp only [f,h,↓reduceDIte]
    exact Classical.choose_spec (hp.2.1 S h)
  have hh := mappedDistinct (f := f) hp.1 (by
    intro S hs T ht he
    apply Classical.byContradiction
    intro h
    exact hp.2.2.2 S hs T ht h _ (hf S hs) (he.symm ▸ hf T ht))
  have := lenSubset hh (r := List.finRange n) fun z _ => List.mem_finRange z
  simpa using this

theorem rankAttained (c : Coloring n) :
    ∃ G, forest G ∧ rainbow c G ∧ size G = rankColors c := by
  let p := fun j => ∃ G, forest G ∧ rainbow c G ∧ size G = j
  have hz : p 0 := by
    refine ⟨fun _ => False,?_,rainbowOf (by simp),by simp [size,edges]⟩
    intro q hq
    obtain ⟨hl,hd,_,he⟩ := hq
    match q with
    | [] | [_] => simp
    | x::y::t =>
      obtain ⟨e,h⟩ := pairExists (x := x) (y := y) (by simp at hd;grind)
      exact False.elim (he e (by simp [cycleGraph,pathGraph,onEdges,pathEdges,h]))
  have hw (l : List Nat) (k : Nat) (hk : p k) :
      p (l.foldl (fun a b => if p b then max a b else a) k) := by
    induction l generalizing k with
    | nil => exact hk
    | cons x l ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · rename_i hx
        rcases Nat.le_total k x with h|h
        · rw [Nat.max_eq_right h];exact hx
        rw [Nat.max_eq_left h];exact hk
      exact hk
  exact hw (List.range (n+1)) 0 hz

theorem uncrossUnique {P : Parts n} (hp : partition P) {U V : VSet n}
    (hu : U ∈ P) (hv : V ∈ P) {x : Fin n} (hx : U x) (hy : V x) : U = V :=
  Classical.byContradiction (fun h => hp.2.2.2 U hu V hv h x hx hy)

theorem uncrossMerge {P : Parts n} (hp : partition P) {e : Edge n} (he : crossing P e) :
    ∃ R : Parts n, partition R ∧ R.length+1 = P.length ∧ ¬ crossing R e ∧
      ∀ f, crossing R f → crossing P f := by
  obtain ⟨U,hu,hx⟩ := hp.2.2.1 e.val.1
  obtain ⟨V,hv,hy⟩ := hp.2.2.1 e.val.2
  have hne : U ≠ V := fun h => he ⟨U,hu,hx,h.symm ▸ hy⟩
  let T := (P.erase U).erase V
  let W := unionV U V
  have ht {S : VSet n} : S ∈ T ↔ S ≠ V ∧ S ≠ U ∧ S ∈ P := by
    unfold T
    rw [(hp.1.erase U).mem_erase_iff,hp.1.mem_erase_iff]
  have hdis (S : VSet n) (hs : S ∈ T) : apart W S := by
    obtain ⟨hsv,hsu,hs'⟩ := ht.mp hs
    intro z hz h
    rcases hz with h'|h'
    · exact hsu (uncrossUnique hp hs' hu h h')
    exact hsv (uncrossUnique hp hs' hv h h')
  have hw : W e.val.1 := Or.inl hx
  have hw' : W e.val.2 := Or.inr hy
  have hsub (S : VSet n) (hs : S ∈ P) : ∃ A ∈ W::T, inside S A := by
    by_cases h : S = U
    · subst S;exact ⟨W,by simp,fun _ h => Or.inl h⟩
    by_cases h' : S = V
    · subst S;exact ⟨W,by simp,fun _ h => Or.inr h⟩
    exact ⟨S,List.mem_cons_of_mem _ (ht.mpr ⟨h',h,hs⟩),fun _ h => h⟩
  refine ⟨W::T,?_,?_,fun h => h ⟨W,by simp,hw,hw'⟩,?_⟩
  · refine ⟨List.nodup_cons.mpr ⟨fun h => hdis W h _ hw hw,(hp.1.erase U).erase V⟩,?_,?_,?_⟩
    · intro S hs
      rcases List.mem_cons.mp hs with rfl|h
      · exact ⟨_,hw⟩
      exact hp.2.1 S (ht.mp h).2.2
    · intro z
      obtain ⟨S,hs,hz⟩ := hp.2.2.1 z
      obtain ⟨A,ha,hi⟩ := hsub S hs
      exact ⟨A,ha,hi z hz⟩
    · intro S hs A ha h
      rcases List.mem_cons.mp hs with rfl|hs <;> rcases List.mem_cons.mp ha with rfl|ha
      · exact (h rfl).elim
      · exact hdis A ha
      · exact fun z hz hw => hdis S hs z hw hz
      exact hp.2.2.2 S (ht.mp hs).2.2 A (ht.mp ha).2.2 h
  · have h1 := (List.perm_cons_erase hu).length_eq
    have h2 := (List.perm_cons_erase (hp.1.mem_erase_iff.mpr ⟨hne.symm,hv⟩)).length_eq
    unfold T
    rw [List.length_cons] at h1 h2 ⊢
    omega
  · rintro f hf ⟨S,hs,h⟩
    obtain ⟨A,ha,hi⟩ := hsub S hs
    exact hf ⟨A,ha,hi _ h.1,hi _ h.2⟩

-- Splitting one part suffices to recover the unit lost in a merge.
theorem uncrossSplit {P M : Parts n} (hp : partition P) (hm : partition M)
    {e : Edge n} (he : crossing P e) (he' : ¬ crossing M e) :
    ∃ N : Parts n, partition N ∧ N.length = M.length+1 ∧
      ∀ f, crossing N f → crossing M f ∨ crossing P f := by
  obtain ⟨U,hu,hx⟩ := hp.2.2.1 e.val.1
  obtain ⟨C,hc,hcx,hcy⟩ := Classical.not_not.mp he'
  let T := M.erase C
  let A : VSet n := fun x => C x ∧ U x
  let B := diffV C U
  have ha : A e.val.1 := ⟨hcx,hx⟩
  have hb : B e.val.2 := ⟨hcy,fun h => he ⟨U,hu,hx,h⟩⟩
  have hab : apart A B := fun _ h k => k.2 h.2
  have ha' : inside A C := fun _ h => h.1
  have hb' : inside B C := fun _ h => h.1
  have ht {S : VSet n} : S ∈ T ↔ S ≠ C ∧ S ∈ M := hm.1.mem_erase_iff
  have hdis (S : VSet n) (hs : S ∈ T) : apart C S :=
    hm.2.2.2 C hc S (ht.mp hs).2 (ht.mp hs).1.symm
  have hcover (z : Fin n) (hz : C z) : A z ∨ B z := by
    by_cases h : U z
    · exact Or.inl ⟨hz,h⟩
    exact Or.inr ⟨hz,h⟩
  refine ⟨A::B::T,?_,?_,?_⟩
  · have han : A ∉ B::T := by
      intro h
      rcases List.mem_cons.mp h with h|h
      · exact hab _ ha (h ▸ ha)
      exact hdis A h _ hcx ha
    have hbn : B ∉ T := fun h => hdis B h _ hcy hb
    refine ⟨List.nodup_cons.mpr ⟨han,List.nodup_cons.mpr ⟨hbn,hm.1.erase _⟩⟩,?_,?_,?_⟩
    · intro S hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl|rfl|hs
      · exact ⟨_,ha⟩
      · exact ⟨_,hb⟩
      exact hm.2.1 _ (ht.mp hs).2
    · intro z
      obtain ⟨S,hs,hz⟩ := hm.2.2.1 z
      by_cases h : S = C
      · rcases hcover z (h ▸ hz) with hz'|hz'
        · exact ⟨A,by simp,hz'⟩
        exact ⟨B,by simp,hz'⟩
      exact ⟨S,by simp only [List.mem_cons];exact Or.inr (Or.inr (ht.mpr ⟨h,hs⟩)),hz⟩
    · intro S hs D hd hne z hz hz'
      simp only [List.mem_cons] at hs hd
      rcases hs with rfl|rfl|hs <;> rcases hd with rfl|rfl|hd
      · exact hne rfl
      · exact hab z hz hz'
      · exact hdis D hd z (ha' _ hz) hz'
      · exact hab z hz' hz
      · exact hne rfl
      · exact hdis D hd z (hb' _ hz) hz'
      · exact hdis S hs z (ha' _ hz') hz
      · exact hdis S hs z (hb' _ hz') hz
      exact hm.2.2.2 _ (ht.mp hs).2 _ (ht.mp hd).2 hne z hz hz'
  · have h := (List.perm_cons_erase hc).length_eq
    unfold T
    simp only [List.length_cons] at h ⊢
    omega
  · intro f hf
    by_cases h : crossing M f
    · exact Or.inl h
    right
    rintro ⟨D,hd,h₁,h₂⟩
    obtain ⟨S,hs,hs₁,hs₂⟩ := Classical.not_not.mp h
    by_cases hsc : S = C
    · subst S
      by_cases hdu : D = U
      · subst D
        exact hf ⟨A,by simp,⟨hs₁,h₁⟩,hs₂,h₂⟩
      have hno := hp.2.2.2 D hd U hu hdu
      exact hf ⟨B,by simp,⟨hs₁,hno _ h₁⟩,hs₂,hno _ h₂⟩
    exact hf ⟨S,by simp only [List.mem_cons];exact Or.inr (Or.inr (ht.mpr ⟨hsc,hs⟩)),hs₁,hs₂⟩

theorem uncrossPartitions {P Q : Parts n} (hp : partition P) (hq : partition Q) :
    ∃ M J : Parts n, partition M ∧ partition J ∧ P.length + Q.length ≤ M.length + J.length ∧
      (∀ e, crossing M e → crossing P e ∨ crossing Q e) ∧
      (∀ e, crossing J e → crossing P e ∧ crossing Q e) := by
  generalize hk : P.length = k
  induction k using Nat.strongRecOn generalizing P with
  | ind k ih =>
    by_cases hex : ∃ e, crossing P e ∧ ¬ crossing Q e
    case neg =>
      refine ⟨Q,P,hq,hp,by omega,fun _ h => Or.inr h,?_⟩
      exact fun e h => ⟨h,Classical.byContradiction (fun h' => hex ⟨e,h,h'⟩)⟩
    obtain ⟨e,he,hq'⟩ := hex
    obtain ⟨R,hr,hln,her,hsub⟩ := uncrossMerge hp he
    obtain ⟨M,J,hm,hj,hlen,hM,hJ⟩ := ih R.length (by omega) hr rfl
    have hem : ¬ crossing M e := fun h => (hM e h).elim her hq'
    obtain ⟨N,hn,hnl,hN⟩ := uncrossSplit hp hm he hem
    refine ⟨N,J,hn,hj,by omega,?_,fun f h => ⟨hsub f (hJ f h).1,(hJ f h).2⟩⟩
    intro f h
    rcases hN f h with h'|h'
    · exact (hM f h').imp_left (hsub f)
    exact Or.inl h'

theorem singletonParts (n : Nat) : ∃ P : Parts n, partition P ∧ P.length = n := by
  let f : Fin n → VSet n := fun i j => j = i
  refine ⟨(List.finRange n).map f,⟨?_,?_,?_,?_⟩,by simp⟩
  · apply mappedDistinct (List.nodup_finRange n)
    intro i _ j _ he
    exact show f j i from he ▸ (show f i i from rfl)
  · intro S hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨i,rfl⟩
  · exact fun i => ⟨f i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,rfl⟩
  intro S hs T ht hne
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  intro v hv hv'
  exact hne (congrArg f ((show v = i from hv).symm.trans hv'))

theorem forestAddCrossing {P : Parts n} {e : Edge n} (hp : partition P) (hf : forest G)
    (hi : ∀ f, G f → ¬ crossing P f) (he : crossing P e) :
    forest (fun f => f = e ∨ G f) := by
  intro Q hq
  by_cases h : cycleGraph Q e
  · obtain ⟨U,x,y,hu,heq,hh,ht,hxy⟩ := openAtEdge hq h
    have hne := endNotAdjacent hu.2.1 (by rw [← heq.length_eq];exact hq.1) hh ht hxy
    have hpath : pathOn G (allV n) U := by
      refine ⟨hu.1,hu.2.1,hu.2.2.1,?_⟩
      intro f hF
      exact (hu.2.2.2 f hF).resolve_left (fun h => hne (h ▸ hF))
    obtain ⟨A,hA,hx⟩ := hp.2.2.1 x
    have hy : A y := by
      apply pathPropagate hpath hh ht hx
      rintro i j hi' _ _ ⟨f,hf,hg⟩
      have hn := hi f hg
      unfold crossing at hn
      obtain ⟨B,hB,h1,h2⟩ := Classical.byContradiction hn
      have := pairVertices hf
      have hm : B i ∧ B j := by grind
      by_cases he : A = B
      · subst B; exact hm.2
      exact False.elim (hp.2.2.2 A hA B hB he i hi' hm.1)
    apply False.elim
    apply he
    exact ⟨A,hA,by have := pairVertices hxy;unfold endsIn;grind⟩
  exact hf Q ⟨hq.1,hq.2.1,hq.2.2.1,
    fun f hf => (hq.2.2.2 f hf).resolve_left (fun he => h (he ▸ hf))⟩

theorem spanningParts (H : Graph n) :
    ∃ F P, subgraph F H ∧ forest F ∧ partition P ∧ n ≤ size F + P.length ∧
      ∀ e, H e → ¬ crossing P e := by
  have aux (P : Parts n) (hp : partition P) (G : Graph n) (hs : subgraph G H)
      (hf : forest G) (hi : ∀ e, G e → ¬ crossing P e) (hl : n ≤ size G + P.length) :
      ∃ F R, subgraph F H ∧ forest F ∧ partition R ∧ n ≤ size F + R.length ∧
        ∀ e, H e → ¬ crossing R e := by
    generalize he : P.length = k
    induction k using Nat.strongRecOn generalizing P G with
    | ind k ih =>
      by_cases ha : ∃ e, H e ∧ crossing P e
      · obtain ⟨e,hH,hc⟩ := ha
        obtain ⟨R,hr,hR,hne,hsub⟩ := uncrossMerge hp hc
        let J : Graph n := fun f => f = e ∨ G f
        have hs' : subgraph J H := by
          rintro f (rfl|h)
          · exact hH
          exact hs _ h
        have hi' : ∀ f, J f → ¬ crossing R f := by
          rintro f (rfl|h)
          · exact hne
          exact fun h' => hi _ h (hsub _ h')
        have hm : size G + 1 ≤ size J := by
          have hd : (e :: edges G).Nodup :=
            List.nodup_cons.mpr ⟨fun h => hi _ ((memEdges e).mp h) hc,edgeListNodup _⟩
          exact lenSubset hd (r := edges J) fun f h =>
            (memEdges _).mpr ((List.mem_cons.mp h).imp_right ((memEdges f).mp))
        exact ih R.length (by omega) R hr J hs' (forestAddCrossing hp hf hi hc)
          hi' (by omega) rfl
      exact ⟨G,P,hs,hf,hp,hl,fun e h he => ha ⟨e,h,he⟩⟩
  obtain ⟨P,hp,hP⟩ := singletonParts n
  refine aux P hp (fun _ => False) (fun _ h => h.elim) ?_ (fun _ h => h.elim) (by omega)
  intro Q hq
  obtain ⟨hl,hd,_,he⟩ := hq
  match Q with
  | [] | [_] => simp
  | x::y::t =>
    obtain ⟨e,h⟩ := pairExists (x := x) (y := y) (by simp at hd;grind)
    exact False.elim (he e (by simp [cycleGraph,pathGraph,onEdges,pathEdges,h]))

/- The graphic and color matroid min-max theorem in the form of (3.2).
   Thin the host one edge at a time while preserving all partition lower
   bounds. If two edges of a color are both indispensable, uncrossing the
   tight partitions witnessing this would lose that color on the coarser partition. -/
/-- Distinct colors occurring on edges of H between parts. -/
def crossingPalette (c : Coloring n) (H : Graph n) (P : Parts n) : List Nat :=
  colors c (fun e => H e ∧ crossing P e)

/-- The partition inequality for a rainbow forest of at least k edges in H. -/
def partitionLower (c : Coloring n) (H : Graph n) (k : Nat) :=
  ∀ P, partition P → k + P.length ≤ n + (crossingPalette c H P).length

theorem paletteSplitBound {a b d u : List Nat} (hd : d.Nodup) (hu : u.Nodup)
    (hm : ∀ i ∈ d, i ∈ a ∨ i ∈ b) (hj : ∀ i ∈ u, i ∈ a ∧ i ∈ b) :
    d.length + u.length ≤ a.length + b.length := by
  let keep : Nat → Bool := fun i => decide (i ∈ a)
  have he (l : List Nat) : (l.filter keep).length + (l.filter fun i => !keep i).length =
      l.length := by
    induction l with
    | nil => simp
    | cons x l ih => cases h : keep x <;> simp [List.filter,h] <;> omega
  have hs := lenSubset hd (r := a ++ b.filter (fun i => !keep i)) (by
    intro x hx
    by_cases ha : x ∈ a
    · simp [ha]
    simp [keep,ha,(hm x hx).resolve_left ha])
  have ht := lenSubset hu (r := b.filter keep) (by
    intro x hx
    simp [keep,(hj x hx).1,(hj x hx).2])
  rw [List.length_append] at hs
  have := he b
  omega

variable {H : Graph n}

theorem indispensableCrossing {e : Edge n} (hl : partitionLower c H k)
    (hd : ¬ partitionLower c (fun g => H g ∧ g ≠ e) k) :
    ∃ P, partition P ∧ k + P.length = n + (crossingPalette c H P).length ∧
      c e ∈ crossingPalette c H P ∧
      ∀ f, H f → crossing P f → c f = c e → f = e := by
  let D : Graph n := fun g => H g ∧ g ≠ e
  obtain ⟨P,hp⟩ := Classical.not_forall.mp hd
  obtain ⟨hp,hx⟩ := Classical.not_imp.mp hp
  change ¬ k + P.length ≤ n + (crossingPalette c D P).length at hx
  have hs (i) (hi : i ∈ crossingPalette c H P) :
      i = c e ∨ i ∈ crossingPalette c D P := by
    obtain ⟨f,⟨hf,hf'⟩,rfl⟩ := (memColors i).mp hi
    by_cases he : f = e
    · exact Or.inl (congrArg c he)
    exact Or.inr ((memColors _).mpr ⟨f,⟨⟨hf,he⟩,hf'⟩,rfl⟩)
  have h1 := hl P hp
  have h2 := lenSubset (show (crossingPalette c H P).Nodup from distinctErase _)
    (r := c e :: crossingPalette c D P) (fun _ hi => List.mem_cons.mpr (hs _ hi))
  rw [List.length_cons] at h2
  have h3 : ¬ (∀ i ∈ crossingPalette c H P, i ∈ crossingPalette c D P) := by
    intro h
    have := lenSubset (show (crossingPalette c H P).Nodup from distinctErase _) h
    omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h3
  obtain ⟨hi,hn⟩ := Classical.not_imp.mp hi
  have he := (hs _ hi).resolve_right hn
  subst i
  refine ⟨P,hp,by omega,hi,?_⟩
  intro f hf hf' hc
  exact Classical.byContradiction (fun h => hn ((memColors _).mpr ⟨f,⟨⟨hf,h⟩,hf'⟩,hc⟩))

theorem thinToRainbow {H : Graph n}
    (hl : partitionLower c H k) :
    ∃ R, rainbow c R ∧ partitionLower c R k := by
  induction z : size H using Nat.strongRecOn generalizing H with
  | ind z ih =>
    by_cases h : ∃ e, H e ∧ partitionLower c (fun g => H g ∧ g ≠ e) k
    · obtain ⟨e,he,hd⟩ := h
      let D : Graph n := fun g => H g ∧ g ≠ e
      have hn : e ∉ edges D := fun h => ((memEdges e).mp h).2 rfl
      have hs := lenSubset (List.nodup_cons.mpr ⟨hn,edgeListNodup D⟩)
        (r := edges H) (by
          intro f hf
          apply (memEdges _).mpr
          rcases List.mem_cons.mp hf with rfl|hf
          · exact he
          exact ((memEdges f).mp hf).1)
      rw [List.length_cons] at hs
      exact ih (size D) (by change size D+1 ≤ size H at hs;omega) hd rfl
    refine ⟨H,rainbowOf ?_,hl⟩
    intro e f he hf heq
    apply Classical.byContradiction
    intro hne
    obtain ⟨P,hp,ht,hc,h1⟩ := indispensableCrossing hl (e := e) (fun hg => h ⟨e,he,hg⟩)
    obtain ⟨Q,hq,ht',hc',h2⟩ := indispensableCrossing hl (e := f) (fun hg => h ⟨f,hf,hg⟩)
    obtain ⟨M,J,hm,hj,hsize,hmeet,hjoin⟩ := uncrossPartitions hp hq
    have hmiss : c e ∉ crossingPalette c H J := by
      intro hu
      obtain ⟨g,⟨hg,hg'⟩,hi⟩ := (memColors _).mp hu
      have ⟨hp',hq'⟩ := hjoin g hg'
      exact hne ((h1 g hg hp' hi).symm.trans (h2 g hg hq' (hi.trans heq)))
    have hcmp := paletteSplitBound (a := crossingPalette c H P) (b := crossingPalette c H Q)
      (show (crossingPalette c H M).Nodup from distinctErase _)
      (List.nodup_cons.mpr ⟨hmiss,distinctErase _⟩) (by
        intro i hi
        obtain ⟨g,⟨hg,hg'⟩,rfl⟩ := (memColors _).mp hi
        rcases hmeet g hg' with ha|ha
        · exact Or.inl ((memColors _).mpr ⟨g,⟨hg,ha⟩,rfl⟩)
        exact Or.inr ((memColors _).mpr ⟨g,⟨hg,ha⟩,rfl⟩)) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact ⟨hc,heq.symm ▸ hc'⟩
        obtain ⟨g,⟨hg,hg'⟩,rfl⟩ := (memColors _).mp hi
        have ⟨hp',hq'⟩ := hjoin g hg'
        exact ⟨(memColors _).mpr ⟨g,⟨hg,hp'⟩,rfl⟩,(memColors _).mpr ⟨g,⟨hg,hq'⟩,rfl⟩⟩)
    rw [List.length_cons] at hcmp
    have := hl M hm
    have := hl J hj
    omega

theorem rankBound (hf : forest G) (hr : rainbow c G) : size G ≤ rankColors c := by
  have hu : size G ≤ n := by
    by_cases hn : 0 < n
    · have h := forestUpper hf (S := allV n) ⟨⟨0,hn⟩,trivial⟩
      have he : induced G (allV n) = G := by funext e; simp [induced,endsIn,allV]
      rw [countIn,he,cardAll] at h
      omega
    have h := lenSubset (edgeListNodup G) (r := completeEdges n) (fun e _ => allEdges e)
    have := Nat.le_trans h (completeLength n)
    unfold size
    have hn' : n = 0 := by omega
    rw [show n*n = 0 by simp [hn']] at this
    omega
  exact ((scanBound (fun j => ∃ H, forest H ∧ rainbow c H ∧ size H = j)
    (List.range (n+1)) 0 (rankColors c)).mp (Nat.le_refl _)).2 _ (List.mem_range.mpr (by omega))
      ⟨G,hf,hr,rfl⟩

theorem partitionFormula (c : Coloring n) :
    (∃ P, partition P ∧ cost c P = rankColors c) ∧
    ∀ P, partition P → rankColors c ≤ cost c P := by
  obtain ⟨G,hf,hr,hm⟩ := rankAttained c
  have hl (P : Parts n) (hp : partition P) : rankColors c ≤ cost c P :=
    hm ▸ forestCost hp hf hr
  refine ⟨?_,hl⟩
  apply Classical.byContradiction
  intro h
  have hlow : partitionLower c (complete n) (rankColors c + 1) := by
    intro P hp
    have ht := hl P hp
    have hne : cost c P ≠ rankColors c := fun he => h ⟨P,hp,he⟩
    have he : crossingPalette c (complete n) P = colors c (crossing P) := by
      simp [crossingPalette,complete]
    have hn := (forestPartitionCount hp hf).1
    rw [he]
    unfold cost crossCount at ht hne
    omega
  obtain ⟨H,hH,hk⟩ := thinToRainbow hlow
  obtain ⟨F,P,hsub,hF,hp,hn,hc⟩ := spanningParts H
  have hx := hk P hp
  have hzero : crossingPalette c H P = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨e,⟨he,he'⟩,_⟩ := (memColors _).mp hi
    exact hc e he he'
  rw [hzero,List.length_nil] at hx
  have hle := rankBound hF (c := c)
    (rainbowOf (fun _ _ h1 h2 => repInject hH (hsub _ h1) (hsub _ h2)))
  omega

theorem spanningCriterion (hn : 1 ≤ n) :
    connectedRep c ↔ ∀ P, partition P → P.length ≤ crossCount c P + 1 := by
  let z : Fin n := ⟨0,hn⟩
  constructor
  · rintro ⟨H,hr,hconn⟩ P hp
    obtain ⟨F,Q,hsub,hF,hq,hs,hno⟩ := spanningParts H
    obtain ⟨S,hsQ,hz⟩ := hq.2.2.1 z
    have hall : inside (allV n) S := by
      apply propagate hconn (x := z) trivial hz
      rintro i j hi _ _ ⟨e,he,hH⟩
      obtain ⟨U,hu,hends⟩ := Classical.not_not.mp (hno e hH)
      have hv : U i ∧ U j := by
        have := pairVertices he
        unfold endsIn at hends
        grind
      by_cases heq : S = U
      · exact heq.symm ▸ hv.2
      exact False.elim (hq.2.2.2 S hsQ U hu heq _ hi hv.1)
    have hle : Q.length ≤ 1 := by
      apply lenSubset hq.1 (r := [S])
      intro U hu
      obtain ⟨x,hx⟩ := hq.2.1 U hu
      exact List.mem_singleton.mpr (Classical.byContradiction fun h =>
        hq.2.2.2 U hu S hsQ h x hx (hall x trivial))
    have hb := forestCost hp hF (c := c) (rainbowOf
      (fun _ _ h1 h2 => repInject hr.1 (hsub _ h1) (hsub _ h2)))
    have := partitionSize hp hn
    unfold cost at hb
    omega
  intro hi
  obtain ⟨⟨P,hp,hcost⟩,_⟩ := partitionFormula c
  obtain ⟨F,hf,hr,he⟩ := rankAttained c
  have hl := hi P hp
  have he' : countIn F (allV n) = size F := by
    have : induced F (allV n) = F := by funext e; simp [induced,endsIn,allV]
    rw [countIn,this]
  obtain ⟨hle,hfull⟩ := forestCount (S := allV n) hf ⟨z,trivial⟩
  rw [cardAll,he'] at hle hfull
  obtain ⟨H,hH,hs⟩ := extendRainbow hr
  unfold cost at hcost
  exact ⟨H,hH,connectedEnlarge (hfull (by omega)) (fun _ h _ => hs _ h)⟩

theorem internalCount {P : Parts n} (hr : internalRep c P G) :
    size G + crossCount c P = UsesColors c := by
  let l := (edges G).map c
  let r := colors c (crossing P)
  have hd : (l ++ r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hr.2.1,distinctErase _,?_⟩
    rintro i hi j hj rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (hr.2.2.2.1 _ ((memEdges _).mp he)).2 hj
  have h := lenAgree hd (show (colors c (complete n)).Nodup from distinctErase _) (by
    intro i
    rw [List.mem_append,memColors,memColors]
    constructor
    · rintro (hi|hi)
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi;exact ⟨e,trivial,rfl⟩
      obtain ⟨e,_,rfl⟩ := hi;exact ⟨e,trivial,rfl⟩
    rintro ⟨e,_,rfl⟩
    by_cases hc : c e ∈ r
    · exact Or.inr ((memColors _).mp hc)
    obtain ⟨f,hf,he⟩ := hr.2.2.2.2 _ hc
    exact Or.inl (List.mem_map.mpr ⟨f,(memEdges _).mpr hf,he⟩))
  unfold l at h
  rw [List.length_append,List.length_map,paletteSize] at h
  exact h

theorem badPartition (hn : 2 ≤ n) (hc : ¬ connectedRep c) :
    ∃ P R, internalRep c P R ∧ 2 ≤ P.length ∧ crossCount c P + 2 ≤ P.length ∧
      size R + crossCount c P = UsesColors c := by
  obtain ⟨⟨P,hp,he⟩,hl⟩ := partitionFormula c
  obtain ⟨G,hf,hr,hm⟩ := rankAttained c
  obtain ⟨R,hi,_⟩ := (tightPartition hp he hf hr hm).2.2
  have hgap : crossCount c P + 2 ≤ P.length := by
    apply Classical.byContradiction
    intro h
    apply hc
    apply (spanningCriterion (by omega)).mpr
    intro T ht
    have hT := hl T ht
    have := partitionSize ht (by omega)
    unfold cost at he hT
    omega
  exact ⟨P,R,hi,by omega,hgap,internalCount hi⟩

end
end Papers.arxiv_2612_35802
