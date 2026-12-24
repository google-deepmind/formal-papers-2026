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

public import Papers.arxiv_2612_35802.Connectivity

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {G : Graph n} {S T : VSet n} {x y : Fin n} {P Q : WalkList n}

/-- Every pair of consecutive distinct vertices in P is joined in G. -/
def linked (G : Graph n) (P : WalkList n) := subgraph (pathGraph P) G

theorem linkSplit (h : linked G (P ++ Q)) : linked G P ∧ linked G Q :=
  ⟨fun _ he => h _ (pathAppend P Q _ (List.mem_append.mpr (Or.inl he))),
    fun _ he => h _ (pathAppend P Q _ (List.mem_append.mpr (Or.inr he)))⟩

theorem linkJoin (h : linked G P) (h' : linked G Q) (hl : P.getLast? = some x)
    (hr : Q.head? = some y) (ha : adj G x y) : linked G (P ++ Q) := by
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hr
  have he : pathEdges (P ++ y::v) = pathEdges P ++ (edgeBetween x y ++ pathEdges (y::v)) := by
    induction P with
    | nil => simp at hl
    | cons z t ih =>
      cases t with
      | nil => simp at hl;subst z;simp [pathEdges]
      | cons w t =>
        simp only [List.cons_append,pathEdges,List.append_assoc]
        exact congrArg (edgeBetween z w ++ ·) (ih (linkSplit (P := [z]) h).2 hl)
  intro e he'
  simp only [pathGraph,onEdges,he,List.mem_append] at he'
  exact he'.elim (h e) (fun ht => ht.elim (edgeOfAdj ha e) (h' e))

theorem linkReverse (h : linked G P) (hd : P.Nodup) : linked G P.reverse := by
  induction P with
  | nil => exact h
  | cons z t ih =>
    cases t with
    | nil => exact h
    | cons w t =>
      have hh : linked G (w::t) := (linkSplit (P := [z]) h).2
      have hn : z ∉ w::t := (List.nodup_cons.mp hd).1
      obtain ⟨e,he⟩ := pairExists (x := z) (y := w) (by grind)
      have ha : adj G z w := ⟨e,by simp [he],h e (by simp [pathGraph,onEdges,pathEdges,he])⟩
      rw [List.reverse_cons]
      exact linkJoin (ih hh (List.nodup_cons.mp hd).2)
        (show linked G [z] by simp [linked,subgraph,pathGraph,onEdges,pathEdges])
        (by rw [List.getLast?_reverse];rfl) rfl (adjSym ha)

theorem longestPerm (hp : longest G S P) (he : P.Perm Q) (h : linked G Q) :
    longest G S Q := by
  have hlen := he.length_eq
  exact ⟨⟨by have := hp.1.1;grind,he.nodup hp.1.2.1,
    fun _ hv => hp.1.2.2.1 _ (he.mem_iff.mpr hv),h⟩,fun p h => hlen ▸ hp.2 p h⟩

theorem longestRotate (hp : longest G S P) (hh : P.head? = some x) (hl : P.getLast? = some y)
    (ha : adj G y x) {z : Fin n} (hz : z ∈ P) :
    ∃ Q, longest G S Q ∧ P.Perm Q ∧ Q.head? = some z := by
  obtain ⟨t,u,rfl⟩ := List.mem_iff_append.mp hz
  cases t with
  | nil => exact ⟨_,hp,List.Perm.refl _,rfl⟩
  | cons w t =>
    obtain ⟨h,h'⟩ := linkSplit (G := G) (P := w::t) (Q := z::u) hp.1.2.2.2
    have he : (z::u).getLast? = some y := by
      rw [List.getLast?_append,List.getLast?_eq_some_getLast (by simp : z::u ≠ [])] at hl
      rw [List.getLast?_eq_some_getLast (by simp : z::u ≠ [])]
      exact hl
    exact ⟨_,longestPerm hp List.perm_append_comm (linkJoin h' h he hh ha),List.perm_append_comm,rfl⟩

theorem jointIndex (A B : VSet n) (P : WalkList n)
    (hh : P.length ≤ hits A P.tail + hits B P.dropLast) (hn : P ≠ []) :
    ∃ U V i j, P = U ++ V ∧ U.getLast? = some i ∧ V.head? = some j ∧ B i ∧ A j := by
  induction P with
  | nil => contradiction
  | cons z t ih =>
    cases t with
    | nil => simp [hits] at hh
    | cons w t =>
      by_cases hc : B z ∧ A w
      · exact ⟨[z],w::t,z,w,rfl,rfl,rfl,hc⟩
      have hb : hits B (z::w::t).dropLast = hits B (w::t).dropLast + (if B z then 1 else 0) := by
        by_cases h : B z <;> simp [hits,h]
      have ha : hits A (z::w::t).tail = hits A (w::t).tail + (if A w then 1 else 0) := by
        by_cases h : A w <;> simp [hits,h]
      rw [hb,ha,List.length_cons] at hh
      obtain ⟨U,V,i,j,h,h1,h2,hi,hj⟩ := ih (by grind) (by simp)
      refine ⟨z::U,V,i,j,by simp [← h],?_,h2,hi,hj⟩
      cases U with
      | nil => simp at h1
      | cons _ _ => exact h1

theorem countNeighbors (hs : inside (neighbors G x) (verts P)) :
    deg G x ≤ hits (neighbors G x) P :=
  lenSubset (distinctVertices _) (r := P.filter (fun z => decide (neighbors G x z)))
    fun v hv => List.mem_filter.mpr ⟨hs v (vertexMem.mp hv),decide_eq_true (vertexMem.mp hv)⟩

theorem closeLongest (hc : component G (allV n) S) (hp : longest G S P)
    (hl : P.head? = some x) (hr : P.getLast? = some y) (hd : P.length ≤ deg G x + deg G y) :
    ∃ Q i j, longest G S Q ∧ P.Perm Q ∧ Q.head? = some i ∧ Q.getLast? = some j ∧ adj G j i := by
  have hx := hp.1.2.2.1 _ (List.mem_of_head? hl)
  have hy := hp.1.2.2.1 _ (List.mem_of_getLast? hr)
  have hs : deg G x ≤ hits (neighbors G x) P.tail := by
    apply countNeighbors
    intro v hv
    have hm : v ∈ P := by
      apply Classical.byContradiction
      intro hn
      have := hp.2 _ (pathPrepend hp.1 hl (adjSym hv) (hc.2.2 _ _ hx trivial hv) hn)
      simp at this;omega
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hl
    exact (List.mem_cons.mp hm).resolve_left (Ne.symm (adjNe hv))
  have ht : deg G y ≤ hits (neighbors G y) P.dropLast := by
    apply countNeighbors
    intro v hv
    have hm : v ∈ P := by
      apply Classical.byContradiction
      intro hn
      have := hp.2 _ (pathSnoc hp.1 hr hv (hc.2.2 _ _ hy trivial hv) hn)
      simp at this;omega
    obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hr
    simp [verts] at hm ⊢
    exact hm.resolve_right (Ne.symm (adjNe hv))
  obtain ⟨U,V,i,j,h,h1,h2,hi,hj⟩ := jointIndex (neighbors G x) (neighbors G y) P (by omega) hp.1.1
  subst P
  have hd' := (List.nodup_append.mp hp.1.2.1).2.1
  have hg := linkSplit (G := G) (P := U) (Q := V) hp.1.2.2.2
  have hu : U.head? = some x := by
    cases U <;> first | exact hl | simp at h1
  have hv : V.getLast? = some y := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h2
    rw [List.getLast?_append,List.getLast?_eq_some_getLast (by simp : j::t ≠ [])] at hr
    rw [List.getLast?_eq_some_getLast (by simp : j::t ≠ [])]
    exact hr
  have he := List.Perm.append_left U (List.reverse_perm V).symm
  have hq := linkJoin hg.1 (linkReverse hg.2 hd') h1
    (by rw [List.head?_reverse,hv]) (adjSym hi)
  exact ⟨_,x,j,longestPerm hp he hq,he,by simp [List.head?_append,hu],
    by simp [List.getLast?_append,List.getLast?_reverse,h2],adjSym hj⟩

theorem pathLengthDown {k : Nat} (hp : pathOn G S P) (hk : 0 < k) (hl : k ≤ P.length) :
    hasPath G S k := by
  have h : (P.take k).length = k := by simp [hl]
  refine ⟨_,⟨by intro he;rw [he] at h;simp at h;omega,
    hp.2.1.sublist (List.take_sublist k P),fun _ hv => hp.2.2.1 _ (List.mem_of_mem_take hv),?_⟩,h⟩
  exact (linkSplit (G := G) (P := P.take k) (Q := P.drop k)
    (by rw [List.take_append_drop];exact hp.2.2.2)).1

theorem longestSpans (hc : connected G S) (hp : longest G S P) (hl : P.head? = some x)
    (hr : P.getLast? = some y) (ha : adj G y x) : card S ≤ P.length := by
  rw [← cardList hp.1.2.1]
  apply cardMono
  have hx := List.mem_of_head? hl
  apply propagate hc (hp.1.2.2.1 x hx) hx
  intro i j hi _ hj hij
  obtain ⟨Q,hq,he,hh⟩ := longestRotate hp hl hr ha hi
  apply Classical.byContradiction
  intro hn
  have := hq.2 _ (pathPrepend hq.1 hh (adjSym hij) hj (fun hm => hn (he.mem_iff.mpr hm)))
  simp at this;omega


end
end Papers.arxiv_2612_35802
