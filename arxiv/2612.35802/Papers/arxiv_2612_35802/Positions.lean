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

public import Papers.arxiv_2612_35802.Dirac

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {P : WalkList n} {x y : Fin n} {e : Edge n} {G : Graph n} {A : VSet n} {i : Nat}

theorem edgeIndex (he : e ∈ pathEdges P) :
    ∃ i x y, P[i]? = some x ∧ P[i+1]? = some y ∧ e ∈ edgeBetween x y := by
  induction P with
  | nil => simp [pathEdges] at he
  | cons u t ih =>
    cases t with
    | nil => simp [pathEdges] at he
    | cons v t =>
      rw [pathEdges,List.mem_append] at he
      rcases he with h|h
      · exact ⟨0,u,v,rfl,rfl,h⟩
      obtain ⟨i,x,y,hx,hy,he⟩ := ih h
      exact ⟨i+1,x,y,hx,hy,he⟩

theorem indexEdge (hx : P[i]? = some x) (hy : P[i+1]? = some y)
    (he : e ∈ edgeBetween x y) : e ∈ pathEdges P := by
  induction P generalizing i with
  | nil => simp at hx
  | cons u t ih =>
    cases t with
    | nil => simp at hy
    | cons v t =>
      rw [pathEdges,List.mem_append]
      cases i with
      | zero => simp at hx hy;subst x y;exact Or.inl he
      | succ i => exact Or.inr (ih hx hy)

theorem indexAdj (hp : linked G P) (hd : P.Nodup) (hx : P[i]? = some x)
    (hy : P[i+1]? = some y) : adj G x y := by
  have hn : x ≠ y := by
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨h',rfl⟩ := List.getElem?_eq_some_iff.mp hy
    intro he
    have := hd.getElem_inj.mp he
    omega
  obtain ⟨e,he⟩ := pairExists hn
  have h : e ∈ edgeBetween x y := by simp [he]
  exact ⟨e,h,hp e (indexEdge hx hy h)⟩

theorem linkOfIndex (h : ∀ i x y, P[i]? = some x → P[i+1]? = some y → adj G x y) :
    linked G P := by
  intro f hf
  obtain ⟨i,x,y,hx,hy,he⟩ := edgeIndex hf
  exact edgeOfAdj (h i x y hx hy) f he

theorem indexUnique {j : Nat} (hd : P.Nodup) (hx : P[i]? = some x)
    (hy : P[j]? = some x) : i = j := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨h',he⟩ := List.getElem?_eq_some_iff.mp hy
  exact hd.getElem_inj.mp he.symm

theorem placeEven (hp : P.length = 2*m-1) (hx : P[i]? = some x) (hi : i%2 = 1) :
    alternate P 1 x := by
  have := (List.getElem?_eq_some_iff.mp hx).choose
  exact ⟨i+1,⟨by omega,hx⟩,by omega,by omega,by omega⟩

theorem replacePosition {z : Fin n} (hp : pathOn G (allV n) P) (hl : P.length = 2*m-1)
    (hx : x ∉ P) (hz : P[i]? = some z) (hi : i%2 = 0)
    (ha : ∀ v, alternate P 1 v → adj G x v) :
    pathOn G (allV n) (P.map fun w => if w = z then x else w) := by
  let f := fun w => if w = z then x else w
  have hd := hp.2.1
  have hn : (P.map f).Nodup := by
    apply mappedDistinct hd
    intro a ha b hb he
    unfold f at he
    grind
  refine ⟨by simpa using hp.1,hn,fun _ _ => trivial,?_⟩
  apply linkOfIndex
  intro j u v hu hv
  change (P.map f)[j]? = some u at hu
  change (P.map f)[j+1]? = some v at hv
  rw [List.getElem?_map,Option.map_eq_some_iff] at hu hv
  obtain ⟨a,h1,rfl⟩ := hu
  obtain ⟨b,h2,rfl⟩ := hv
  unfold f
  by_cases h : a = z
  · subst a
    have := indexUnique hd hz h1
    have hne : z ≠ b := adjNe (indexAdj hp.2.2.2 hd h1 h2)
    simp only [hne.symm,↓reduceIte]
    exact ha b (placeEven hl h2 (by omega))
  by_cases h' : b = z
  · subst b
    have := indexUnique hd hz h2
    simp only [h,↓reduceIte]
    exact adjSym (ha a (placeEven hl h1 (by omega)))
  simp only [h,h',↓reduceIte]
  exact indexAdj hp.2.2.2 hd h1 h2

/-- No consecutive entries of the list both lie in A. -/
def spaced (A : VSet n) (P : WalkList n) :=
  ∀ i x y, P[i]? = some x → P[i+1]? = some y → A x → ¬ A y

theorem spacedTail (h : spaced A (x::P)) : spaced A P :=
  fun i u v hu hv => h (i+1) u v hu hv

theorem spacedBound {P : WalkList n} (h : spaced A P) (he : ∀ v, P.getLast? = some v → ¬ A v) :
    2*hits A P ≤ P.length ∧ (2*hits A P = P.length →
      ∀ i v, P[i]? = some v → (A v ↔ i%2 = 0)) := by
  match P with
  | [] => simp [hits]
  | [u] =>
      have := he u rfl
      simp [hits,this]
  | u::v::t =>
      have hs := spacedTail h
      have ht := spacedBound hs he
      have hh : A u → ¬ A v := h 0 u v rfl rfl
      have hu : hits A (u::v::t) = hits A (v::t) + (if A u then 1 else 0) := by
        by_cases ha : A u <;> simp [hits,ha]
      have hv : hits A (v::t) = hits A t + (if A v then 1 else 0) := by
        by_cases ha : A v <;> simp [hits,ha]
      simp only [List.length_cons] at ht ⊢
      by_cases ha : A u
      · have hb := hh ha
        have h' := spacedBound (spacedTail hs) (by
          intro z hz
          cases t with
          | nil => simp at hz
          | cons _ _ => exact he _ hz)
        simp only [ha,hb,↓reduceIte] at hu hv
        refine ⟨by omega,?_⟩
        intro hq i w hw
        match i with
        | 0 => simp at hw;subst w;simp [ha]
        | 1 => simp at hw;subst w;simp [hb]
        | j+2 =>
          have := h'.2 (by omega) j w hw
          rw [this];omega
      simp only [ha,↓reduceIte] at hu
      exact ⟨by omega,by omega⟩
termination_by P.length

theorem indexSplit (hx : P[i]? = some x) (hy : P[i+1]? = some y) :
    ∃ U V, P = U ++ V ∧ U.getLast? = some x ∧ V.head? = some y := by
  induction P generalizing i with
  | nil => simp at hx
  | cons v t ih =>
    cases i with
    | zero =>
      cases t with
      | nil => simp at hy
      | cons w t =>
        simp at hx hy;subst x y
        exact ⟨[v],w::t,rfl,rfl,rfl⟩
    | succ i =>
      obtain ⟨U,V,h,h1,h2⟩ := ih hx hy
      refine ⟨v::U,V,by simp [h],?_,h2⟩
      cases U with
      | nil => simp at h1
      | cons _ _ => exact h1

theorem noInsertion (hp : pathOn G (allV n) P) (hx : x ∉ P)
    (hno : ¬ hasPath G (allV n) (P.length+1)) : spaced (neighbors G x) P := by
  intro i a b h1 h2 ha hb
  obtain ⟨U,V,rfl,hu,hv⟩ := indexSplit h1 h2
  have hd := List.nodup_append.mp hp.2.1
  have hh := linkSplit (P := U) (Q := V) (G := G) hp.2.2.2
  have hn : x ∉ V := fun h => hx (List.mem_append.mpr (Or.inr h))
  have hs := pathPrepend (show pathOn G (allV n) V from
    ⟨by intro he;rw [he] at hv;contradiction,hd.2.1,fun _ _ => trivial,hh.2⟩) hv hb trivial hn
  have hq := linkJoin hh.1 (Q := x::V) hs.2.2.2 hu rfl (adjSym ha)
  apply hno
  refine ⟨_,⟨by simp,?_,fun _ _ => trivial,hq⟩,by simp;omega⟩
  apply List.nodup_append.mpr
  refine ⟨hd.1,hs.2.1,?_⟩
  intro u h v h'
  rcases List.mem_cons.mp h' with rfl|h'
  · intro eq;subst u;exact hx (List.mem_append.mpr (Or.inl h))
  exact hd.2.2 u h v h'

theorem forcedAlternate (hm : 3 ≤ m) (hp : pathOn G (allV n) P) (hl : P.length = 2*m-1)
    (hd : m-1 ≤ deg G x) (hx : x ∉ P) (hs : inside (neighbors G x) (verts P))
    (hno : ¬ hasPath G (allV n) (2*m)) : neighbors G x = alternate P 1 := by
  have hn : ¬ hasPath G (allV n) (P.length+1) := by
    rw [show P.length+1 = 2*m by omega];exact hno
  have hh := noInsertion hp hx hn
  obtain ⟨v,t,rfl⟩ := List.exists_cons_of_ne_nil hp.1
  have hl' : t.length = 2*m-2 := by simp only [List.length_cons] at hl;omega
  have hfst : ¬ neighbors G x v := fun a => hn ⟨_,pathPrepend hp rfl a trivial hx,rfl⟩
  have hlast : ∀ z, t.getLast? = some z → ¬ neighbors G x z := by
    intro z hz ha
    have he : (v::t).getLast? = some z := by
      cases t with
      | nil => simp at hz
      | cons _ _ => exact hz
    exact hn ⟨_,pathSnoc hp he (adjSym ha) trivial hx,by simp⟩
  have hb := spacedBound (spacedTail hh) hlast
  have ht : inside (neighbors G x) (verts t) := fun u hu => (List.mem_cons.mp (hs u hu)).resolve_left
    (fun eq => hfst (eq ▸ hu))
  have := countNeighbors ht
  have hq := hb.2 (by omega)
  apply funext
  intro z
  apply propext
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := List.getElem?_of_mem (ht z hz)
    have := (hq j z hj).mp hz
    exact placeEven hl (i := j+1) hj (by omega)
  rintro ⟨j,⟨_,hj⟩,_,_,_⟩
  have he : t[j-2]? = some z := by
    rw [show j-1 = j-2+1 by omega,List.getElem?_cons_succ] at hj
    exact hj
  exact (hq _ z he).mpr (by omega)


end
end Papers.arxiv_2612_35802
