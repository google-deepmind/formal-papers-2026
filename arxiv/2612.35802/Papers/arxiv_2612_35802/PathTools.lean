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

public import Papers.arxiv_2612_35802.Prelim

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {G : Graph n} {S T : VSet n} {P : WalkList n} {x y : Fin n}

theorem attain (p : Nat → Prop) (b : Nat) (hex : ∃ a, p a) (hb : ∀ a, p a → a ≤ b) :
    ∃ a, p a ∧ ∀ i, p i → i ≤ a := by
  induction b with
  | zero => obtain ⟨a,h⟩ := hex;exact ⟨a,h,fun i hi => by have := hb i hi;omega⟩
  | succ b ih =>
    by_cases h : p (b+1)
    · exact ⟨_,h,hb⟩
    exact ih fun i hi => by have := hb i hi;by_cases he : i = b+1 <;> grind

theorem cardLe (S : VSet n) : card S ≤ n :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem cardMono (hs : inside S T) : card S ≤ card T :=
  lenSubset (distinctVertices S) (r := vertices T) fun x h => vertexMem.mpr (hs x (vertexMem.mp h))

theorem cardStrict (hs : inside S T) (hx : T x) (hn : ¬ S x) : card S < card T :=
  lenSubset (List.nodup_cons.mpr ⟨fun h => hn (vertexMem.mp h),distinctVertices S⟩)
    (r := vertices T) fun v hv => vertexMem.mpr (by
      rcases List.mem_cons.mp hv with rfl | h
      · exact hx
      exact hs _ (vertexMem.mp h))

theorem cardPos (hs : 0 < card S) : ∃ x, S x := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l := vertices S) hs
  exact ⟨x,vertexMem.mp hx⟩

theorem adjSym (ha : adj G x y) : adj G y x := by
  have h : edgeBetween x y = edgeBetween y x := by
    unfold edgeBetween
    repeat' split
    all_goals first | rfl | omega
  unfold adj at *
  rwa [← h]

theorem edgeOfAdj (ha : adj G x y) : subgraph (onEdges (edgeBetween x y)) G := by
  obtain ⟨e,he,hg⟩ := ha
  intro f hf
  unfold onEdges at hf
  unfold edgeBetween at he hf
  split at he <;> simp_all
  obtain ⟨_,rfl⟩ := he
  obtain ⟨_,rfl⟩ := hf
  exact hg

theorem pathWiden (h : pathOn G S P) (hs : inside S T) : pathOn G T P :=
  ⟨h.1,h.2.1,fun z hz => hs z (h.2.2.1 z hz),h.2.2.2⟩

theorem pathSingleton (G : Graph n) (hx : S x) : pathOn G S [x] := by
  simp [pathOn,inside,verts,hx,subgraph,pathGraph,pathEdges,onEdges]

theorem pathPrepend (h : pathOn G S P) (he : P.head? = some x) (ha : adj G y x)
    (hy : S y) (hn : y ∉ P) : pathOn G S (y::P) := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp he
  refine ⟨by simp,List.nodup_cons.mpr ⟨hn,h.2.1⟩,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact hy
    exact h.2.2.1 z h'
  intro e he
  rw [pathGraph,onEdges,pathEdges,List.mem_append] at he
  exact he.elim (edgeOfAdj ha e) (h.2.2.2 e)

theorem appendEdges (P : WalkList n) (he : P.getLast? = some x) (y : Fin n) :
    pathEdges (P ++ [y]) = pathEdges P ++ edgeBetween x y := by
  induction P with
  | nil => simp at he
  | cons z P ih =>
    cases P with
    | nil => simp at he;subst z;simp [pathEdges]
    | cons w P =>
      simp only [List.cons_append,pathEdges,List.append_assoc]
      exact congrArg (edgeBetween z w ++ ·) (ih he)

theorem pathSnoc (h : pathOn G S P) (he : P.getLast? = some x) (ha : adj G x y)
    (hy : S y) (hn : y ∉ P) : pathOn G S (P ++ [y]) := by
  refine ⟨by simp,List.nodup_append.mpr ⟨h.2.1,by simp,by simp;grind⟩,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h'|h'
    · exact h.2.2.1 z h'
    exact List.mem_singleton.mp h' ▸ hy
  intro e he'
  rw [pathGraph,onEdges,appendEdges P he,List.mem_append] at he'
  exact he'.elim (h.2.2.2 e) (edgeOfAdj ha e)

theorem componentAt (G : Graph n) (hx : S x) :
    ∃ B, component G S B ∧ B x := by
  let p := fun a => ∃ B : VSet n, inside B S ∧ B x ∧ connected G B ∧ card B = a
  have hs : p (card (n := n) (fun z => z = x)) := by
    refine ⟨fun z => z = x,by intro z h;subst z;exact hx,rfl,⟨⟨x,rfl⟩,?_⟩,rfl⟩
    rintro u v rfl rfl
    exact ⟨[v],pathSingleton _ rfl,rfl,rfl⟩
  obtain ⟨a,⟨B,hb,xx,hc,rfl⟩,hm⟩ := attain p n ⟨_,hs⟩ (by
    rintro _ ⟨B,_,_,_,rfl⟩;exact cardLe B)
  refine ⟨B,⟨hb,hc,?_⟩,xx⟩
  intro u v hu hv ha
  apply Classical.byContradiction
  intro hn
  let T : VSet n := fun z => B z ∨ z = v
  have hw : inside B T := fun _ h => Or.inl h
  apply Nat.not_le_of_gt (cardStrict hw (x := v) (Or.inr rfl) hn)
  apply hm
  refine ⟨T,fun z h => h.elim (hb z) (fun he => he ▸ hv),hw _ xx,⟨⟨_,hw _ xx⟩,?_⟩,rfl⟩
  intro i j hi hj
  have fresh : ∀ q, pathOn G B q → v ∉ q := fun _ h hv' => hn (h.2.2.1 _ hv')
  rcases hi with hi|rfl <;> rcases hj with hj|rfl
  · obtain ⟨q,h,l,r⟩ := hc.2 i j hi hj
    exact ⟨q,pathWiden h hw,l,r⟩
  · obtain ⟨q,h,l,r⟩ := hc.2 i u hi hu
    exact ⟨_,pathSnoc (pathWiden h hw) r ha (Or.inr rfl) (fresh q h),
      by simp [List.head?_append,l],by simp [List.getLast?_append]⟩
  · obtain ⟨q,h,l,r⟩ := hc.2 u j hu hj
    exact ⟨_,pathPrepend (pathWiden h hw) l (adjSym ha) (Or.inr rfl) (fresh q h),
      rfl,by cases q <;> simp_all⟩
  exact ⟨[j],pathSingleton G (Or.inr rfl),rfl,rfl⟩

theorem getLongest (G : Graph n) (hx : S x) : ∃ Q, longest G S Q := by
  obtain ⟨a,⟨q,h,rfl⟩,hm⟩ := attain (fun a => ∃ q, pathOn G S q ∧ q.length = a)
    n ⟨_,[x],pathSingleton _ hx,rfl⟩ (by
      rintro _ ⟨p,h,rfl⟩;rw [← cardList h.2.1];exact cardLe _)
  exact ⟨q,h,fun r hr => hm _ ⟨r,hr,rfl⟩⟩

theorem copyPath {k : Nat} (hp : hasPath G S k) : copyIn G [k] := by
  obtain ⟨p,h,rfl⟩ := hp
  exact ⟨[p],⟨rfl,by simpa using h.2.1⟩,by simpa [pathGraph] using h.2.2.2⟩

theorem getRep (c : Coloring n) : ∃ G, rep c G := by
  obtain ⟨G,h,_⟩ := extendRainbow (c := c) (G := fun _ => False)
    (rainbowOf (by simp))
  exact ⟨G,h⟩

theorem permContain {F H : List Nat} (hp : F.Perm H) : contained H F :=
  fun _ ps h => permCopy hp ⟨ps,h,fun _ he => he⟩

theorem alternateCard (hd : P.Nodup) (hl : P.length = 2*m-1) :
    card (alternate P 1) = m-1 := by
  let f : Fin (m-1) → Fin n := fun i => P[2*i.val+1]'(by omega)
  have hn : ((List.finRange _).map f).Nodup := by
    apply mappedDistinct (List.nodup_finRange _)
    intro i _ j _ he
    unfold f at he
    have := hd.getElem_inj.mp he
    omega
  have h := lenAgree (distinctVertices (alternate P 1)) hn (by
    intro v
    rw [vertexMem,List.mem_map]
    constructor
    · rintro ⟨i,⟨hi,hv⟩,_,_,_⟩
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hv
      refine ⟨⟨(i-2)/2,by omega⟩,List.mem_finRange _,hd.getElem_inj.mpr ?_⟩
      simp; omega
    rintro ⟨i,_,rfl⟩
    refine ⟨2*i.val+2,⟨by omega,?_⟩,by omega,by omega,by omega⟩
    exact List.getElem?_eq_getElem (by omega))
  rw [List.length_map,List.length_finRange] at h
  exact h


end
end Papers.arxiv_2612_35802
