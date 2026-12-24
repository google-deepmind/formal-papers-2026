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

public import Papers.arxiv_2612_35802.Positions

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {G : Graph n} {P Q : WalkList n} {c : Coloring n}
    {e : Edge n} {x y z : Fin n}

theorem endNotAdjacent (hd : P.Nodup) (hl : 3 ≤ P.length)
    (hx : P.head? = some x) (hy : P.getLast? = some y) (he : e ∈ edgeBetween y x) :
    ¬ pathGraph P e := by
  intro hh
  obtain ⟨i,a,b,ha,hb,hg⟩ := edgeIndex hh
  rw [List.head?_eq_getElem?] at hx
  rw [List.getLast?_eq_getElem?] at hy
  have hv := pairVertices he
  have hv' := pairVertices hg
  have he' : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by grind
  rcases he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := indexUnique hd ha hx
    have := indexUnique hd hb hy
    omega
  have := indexUnique hd hb hx
  omega

theorem openCycle (hp : cycleOn G (allV n) P) :
    pathOn G (allV n) P ∧ ∀ a b, P.head? = some a → P.getLast? = some b → adj G b a := by
  obtain ⟨hl,hd,hi,hg⟩ := hp
  have h : linked G (P ++ P.take 1) := hg
  refine ⟨⟨by intro he;rw [he] at hl;contradiction,hd,hi,(linkSplit h).1⟩,?_⟩
  intro a b ha hb
  have hne : b ≠ a := by
    intro he
    subst b
    rw [List.head?_eq_getElem?] at ha
    rw [List.getLast?_eq_getElem?] at hb
    have := indexUnique hd ha hb;omega
  obtain ⟨f,hf⟩ := pairExists hne
  refine ⟨f,by simp [hf],hg _ ?_⟩
  unfold cycleGraph pathGraph onEdges
  rw [List.take_one,ha]
  change f ∈ pathEdges (P ++ [a])
  rw [appendEdges _ hb,hf]
  simp

theorem rotateCut {U V : WalkList n} (hp : cycleOn G (allV n) (U ++ V))
    (hu : U.getLast? = some x) (hv : V.head? = some y) :
    pathOn G (allV n) (V ++ U) ∧ (V ++ U).head? = some y ∧ (V ++ U).getLast? = some x := by
  obtain ⟨hq,h⟩ := openCycle hp
  have hs := linkSplit (G := G) (P := U) (Q := V) hq.2.2.2
  have hn : U ≠ [] := by intro he;rw [he] at hu;contradiction
  have hn' : V ≠ [] := by intro he;rw [he] at hv;contradiction
  have ha := List.head?_eq_some_head hn
  have hb := List.getLast?_eq_some_getLast hn'
  have had := h (U.head hn) (V.getLast hn') (by simp [List.head?_append,ha]) (by simp [List.getLast?_append,hb])
  exact ⟨⟨by simp [hn],List.perm_append_comm.nodup hp.2.1,fun _ _ => trivial,
    linkJoin hs.2 hs.1 hb ha had⟩,by simp [List.head?_append,hv],by simp [List.getLast?_append,hu]⟩

theorem cycleStart (hp : cycleOn G (allV n) P) (hx : x ∈ P) :
    ∃ Q, pathOn G (allV n) Q ∧ P.Perm Q ∧ Q.head? = some x := by
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hx
  by_cases h : U = []
  · subst U;exact ⟨_,(openCycle hp).1,List.Perm.refl _,rfl⟩
  have hu := List.getLast?_eq_some_getLast h
  have hv : (x::V).head? = some x := rfl
  obtain ⟨hq,hh,_⟩ := rotateCut hp hu hv
  exact ⟨_,hq,List.perm_append_comm,hh⟩

theorem breakCycle (hp : cycleOn G (allV n) P) (e : Edge n) :
    ∃ Q, pathOn G (allV n) Q ∧ P.Perm Q ∧ ¬ pathGraph Q e := by
  by_cases he : pathGraph P e
  · obtain ⟨i,a,b,ha,hb,hg⟩ := edgeIndex he
    obtain ⟨U,V,rfl,hu,hv⟩ := indexSplit ha hb
    obtain ⟨hq,h1,h2⟩ := rotateCut hp hu hv
    have hl := hp.1
    exact ⟨_,hq,List.perm_append_comm,endNotAdjacent hq.2.1
      (by rw [List.length_append] at hl ⊢;omega) h1 h2 hg⟩
  exact ⟨_,(openCycle hp).1,List.Perm.refl _,he⟩

theorem cycleAvoidColor (hp : cycleOn G (allV n) P) (hr : rep c G) (e : Edge n) :
    ∃ Q, pathOn (swapIn c G e) (allV n) Q ∧ P.Perm Q := by
  obtain ⟨f,hf,hc⟩ := hr.2 e
  obtain ⟨Q,hq,hperm,hno⟩ := breakCycle hp f
  refine ⟨Q,⟨hq.1,hq.2.1,hq.2.2.1,?_⟩,hperm⟩
  intro g hg
  have ht := hq.2.2.2 _ hg
  refine Or.inr ⟨ht,?_⟩
  intro h
  have heq := repInject hr.1 ht hf (h.trans hc.symm)
  exact hno (heq ▸ hg)

theorem attachTwice (hp : cycleOn G (allV n) P) (hx : x ∉ P) (hy : y ∉ P)
    (hz : z ∈ P) (ha : adj G x y) (hb : adj G y z) :
    hasPath G (allV n) (P.length+2) := by
  obtain ⟨Q,hq,hperm,hh⟩ := cycleStart hp hz
  have ht := pathPrepend hq hh hb trivial (fun h => hy (hperm.mem_iff.mpr h))
  have hn : x ∉ y::Q := fun h => (List.mem_cons.mp h).elim (adjNe ha)
    (fun h => hx (hperm.mem_iff.mpr h))
  exact ⟨_,pathPrepend ht rfl ha trivial hn,by simp [hperm.length_eq]⟩

theorem openAtEdge (hp : cycleOn G (allV n) P) (he : cycleGraph P e) :
    ∃ Q a b, pathOn G (allV n) Q ∧ P.Perm Q ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
      e ∈ edgeBetween b a := by
  by_cases h : pathGraph P e
  · obtain ⟨i,a,b,ha,hb,hg⟩ := edgeIndex h
    obtain ⟨U,V,rfl,hu,hv⟩ := indexSplit ha hb
    obtain ⟨hq,h1,h2⟩ := rotateCut hp hu hv
    exact ⟨_,_,_,hq,List.perm_append_comm,h1,h2,hg⟩
  have hq := (openCycle hp).1
  have hh := List.head?_eq_some_head hq.1
  have ht := List.getLast?_eq_some_getLast hq.1
  refine ⟨P,_,_,hq,List.Perm.refl _,hh,ht,?_⟩
  unfold cycleGraph pathGraph onEdges at he
  rw [List.take_one,hh] at he
  change e ∈ pathEdges (P ++ [P.head hq.1]) at he
  rw [appendEdges _ ht,List.mem_append] at he
  exact he.resolve_left h

theorem insertCycle (hp : cycleOn G (allV n) P) (hx : x ∉ P) (he : cycleGraph P e)
    (ha : adj G x e.val.1) (hb : adj G x e.val.2) :
    ∃ Q, cycleOn G (allV n) Q ∧ (x::P).Perm Q := by
  obtain ⟨Q,a,b,hq,hperm,hh,hl,he'⟩ := openAtEdge hp he
  have hv := pairVertices he'
  have h1 : adj G x a := by grind
  have h2 : adj G x b := by grind
  have ht := pathPrepend hq hh h1 trivial (fun h => hx (hperm.mem_iff.mpr h))
  have hlast : (x::Q).getLast? = some b := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
    exact hl
  refine ⟨x::Q,⟨?_,ht.2.1,fun _ _ => trivial,?_⟩,List.Perm.cons _ hperm⟩
  · have := hp.1;rw [List.length_cons,← hperm.length_eq];omega
  exact linkJoin ht.2.2.2
    (show linked G [x] by simp [linked,subgraph,pathGraph,onEdges,pathEdges])
    hlast rfl (adjSym h2)

theorem pathVertexConnected (hp : pathOn G (allV n) P) : connected G (verts P) := by
  have hh := List.head?_eq_some_head hp.1
  obtain ⟨T,ht,hx⟩ := componentAt G (S := verts P) (List.mem_of_head? hh)
  have he : T = verts P := by
    apply funext
    intro y
    apply propext
    refine ⟨ht.1 _,fun hy => ?_⟩
    obtain ⟨U,V,h⟩ := List.mem_iff_append.mp hy
    have he' : P = (U ++ [y]) ++ V := by simp [h]
    have hne : U ++ [y] ≠ [] := by simp
    have h1 := List.head?_eq_some_head hne
    have h2 : (U ++ [y]).head? = P.head? := by
      rw [he',List.head?_append (l := U++[y]),h1];rfl
    have hs : pathOn G (verts P) (U ++ [y]) := by
      rw [he'] at hp ⊢
      exact ⟨hne,(List.nodup_append.mp hp.2.1).1,fun _ hu =>
        List.mem_append.mpr (Or.inl hu),(linkSplit (P := U++[y]) (G := G) hp.2.2.2).1⟩
    exact pathPropagate hs (h2.trans hh) (by simp) hx
      (fun i j hi _ hj => ht.2.2 i j hi hj)
  rw [← he]
  exact ht.2.1

theorem cycleVertexTwoConnected (hp : cycleOn G (allV n) P) :
    twoConnected G (verts P) := by
  refine ⟨by rw [cardList hp.2.1];exact hp.1,pathVertexConnected (openCycle hp).1,?_⟩
  intro x hx
  obtain ⟨Q,hq,hperm,hh⟩ := cycleStart hp hx
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hh
  obtain ⟨hne,hd⟩ := List.nodup_cons.mp hq.2.1
  have hlen := hperm.length_eq
  have ht : t ≠ [] := by
    have := hp.1
    intro h
    rw [h,List.length_cons,List.length_nil] at hlen
    omega
  have he : without (verts P) x = verts t := by
    apply funext
    intro y
    apply propext
    simp only [without,verts,hperm.mem_iff,List.mem_cons]
    grind
  rw [he]
  exact pathVertexConnected ⟨ht,hd,fun _ _ => trivial,
    (linkSplit (G := G) (P := [x]) hq.2.2.2).2⟩

end
end Papers.arxiv_2612_35802
