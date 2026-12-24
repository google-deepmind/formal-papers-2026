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

public import Papers.arxiv_2612_35802.FKSS.Enumeration

@[expose] public section

/-! Small color classes on the unmatched vertices. A one-edge saving suffices for two classes. -/

namespace Papers.arxiv_2612_35802.FKSS
open Classical
noncomputable section
variable {n : Nat}
variable {M S T P Q : List (Pair n)} {i j k : Pair n} {x y u v : Fin n}
    {U : VSet n} {G : Rel n} {c : Coloring n} {a b : Bool}

variable {H : HList n} {A : List (Pair n)}

namespace Split
variable (D : Split M P A H G c)
include D

theorem owner (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y) :
    ∃ i ∈ P, shade c i = shade c (x,y) := by
  obtain ⟨i, hi, he⟩ := D.frame.owner x y hx hy hne
  exact ⟨i, (D.key i).mpr ⟨hi,x,y,hx,hy,hne,he⟩, he⟩

theorem triangle :
    ∃ x y z, x ∈ H ∧ y ∈ H ∧ z ∈ H ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp (by have := D.hl; omega))
  obtain ⟨y,z,hy,hz,hyz,hyx,hzx⟩ := D.remote x
  exact ⟨x,y,z,hx,hy,hz,hyx.symm,hzx.symm,hyz⟩

theorem specialPositive : 1 ≤ P.length := by
  obtain ⟨x,y,_,hx,hy,_,hxy,_⟩ := D.triangle
  obtain ⟨i,hi,_⟩ := D.owner hx hy hxy
  exact List.length_pos_of_mem hi

theorem specialToSpecial (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) : cross G i j ≤ 2 :=
  D.frame.specialCrossBound ((D.key i).mp hi).1 ((D.key j).mp hj).1 hne ((D.key j).mp hj).2

theorem specialToFree (hi : i ∈ P) : toFree G i H ≤ 2 :=
  D.frame.specialFreeBound D.hd ((D.key i).mp hi).1 ((D.key i).mp hi).2

-- Two of the three edges of an unmatched triangle have the same color.
-- Every neighbor in H of the corresponding pair must be their common endpoint.
theorem repeated (hp : P.length = 2) :
    ∃ i ∈ P, ∃ x ∈ H, ∀ u ∈ H, sees G i u → u = x := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := D.triangle
  obtain ⟨i,hi,h1⟩ := D.owner hx hy hxy
  obtain ⟨j,hj,h2⟩ := D.owner hx hz hxz
  obtain ⟨k,hk,h3⟩ := D.owner hy hz hyz
  have he : i = j ∨ i = k ∨ j = k := by
    have hp' := List.eq_getElem_of_length_eq_two P hp
    rw [hp'] at hi hj hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk
    grind
  have hm (i) (hi : i ∈ P) := ((D.key i).mp hi).1
  rcases he with rfl|rfl|rfl
  · refine ⟨_,hi,x,hx,?_⟩
    intro u hu hs
    have := D.frame.mustMeet (hm _ hi) hx hy hxy h1 hu hs
    have := D.frame.mustMeet (hm _ hi) hx hz hxz h2 hu hs
    grind
  · refine ⟨_,hi,y,hy,?_⟩
    intro u hu hs
    have := D.frame.mustMeet (hm _ hi) hx hy hxy h1 hu hs
    have := D.frame.mustMeet (hm _ hi) hy hz hyz h3 hu hs
    grind
  · refine ⟨_,hj,z,hz,?_⟩
    intro u hu hs
    have := D.frame.mustMeet (hm _ hj) hx hz hxz h2 hu hs
    have := D.frame.mustMeet (hm _ hj) hy hz hyz h3 hu hs
    grind

theorem oneColorBound (hp : P.length = 1) : (crossEdges G H P).length = 0 := by
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hp
  have hi := ((D.key i).mp (by simp)).1
  have hn : ¬ reaches G (verts H) i := by
    rintro ⟨x,hx,hs⟩
    obtain ⟨u,v,hu,hv,huv,hux,hvx⟩ := D.remote x
    obtain ⟨j,hj,hc⟩ := D.owner hu hv huv
    obtain rfl := List.mem_singleton.mp hj
    rcases D.frame.mustMeet hi hu hv huv hc hx hs with h|h
    · exact hux h.symm
    exact hvx h.symm
  have he := toFreeZero (H := H) (fun _ h => h) hn
  rw [crossEdgesCons, he]
  rfl

theorem twoColorBound (hp : P.length = 2) (hd : P.Nodup) : (crossEdges G H P).length ≤ 5 := by
  obtain ⟨i,hi,x,hx,hs⟩ := D.repeated hp
  have h1 : toFree G i H ≤ width G i x :=
    singleBound D.hd (fun z hz hp => hs z hz (widthPos.mp hp)) (Nat.le_refl _)
  -- If both ends of i see x, swap the other pair for an edge in H avoiding x.
  -- A cross edge to that pair would now complete an augmenting path.
  have save : 1 < toFree G i H → ∃ k ∈ P, i ≠ k ∧ cross G i k = 0 := by
    intro hf
    obtain ⟨u,v,hu,hv,huv,hux,hvx⟩ := D.remote x
    obtain ⟨k,hk,hcol⟩ := D.owner hu hv huv
    have hiM := ((D.key i).mp hi).1
    have hkM := ((D.key k).mp hk).1
    have dbl := doubleEdge (G := G) (i := i) (x := x) (by omega)
    have hik : i ≠ k := by
      rintro rfl
      have := D.frame.mustMeet hiM hu hv huv hcol hx ⟨true,dbl true⟩
      grind
    refine ⟨k,hk,hik,noTie ?_⟩
    rintro ⟨a,b,hab⟩
    have B := D.frame.move k hkM u v hu hv huv hcol
    exact B.one ((List.mem_erase_of_ne hik).mpr hiM)
      (.inr ⟨b,rfl⟩) (.inl ⟨hx,hux.symm,hvx.symm⟩)
      (D.frame.lock.apartTip hkM hx b) hab (dbl (!a))
  obtain ⟨j,k,hp'⟩ : ∃ j k, P = [j,k] := ⟨_,_,List.eq_getElem_of_length_eq_two P hp⟩
  subst P
  have hj : j ∈ [j,k] := by simp
  have hk : k ∈ [j,k] := by simp
  have hc := D.specialToSpecial hj hk (by simpa using hd)
  have hf := D.specialToFree hj
  have hg := D.specialToFree hk
  have flip := crossFlip D.frame.sym k j
  rw [crossEdgesCons, crossEdgesCons]
  simp only [toPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    show crossEdges G H [] = [] from rfl, List.length_nil]
  by_cases hm : 1 < toFree G i H
  · obtain ⟨l,hl,hil,he⟩ := save hm
    simp at hi hl
    grind
  simp at hi
  grind

/-- Small-case allowance when there are one or two special pairs. -/
def correction (p : Nat) := if p = 1 then 2 else if p = 2 then 1 else 0

theorem specialBound (hd : P.Nodup) :
    (crossEdges G H P).length + correction P.length ≤ 2*P.length + 2*chooseTwo P.length := by
  unfold correction
  split
  · rename_i hp
    rw [D.oneColorBound hp, hp]
    decide
  split
  · rename_i hp
    have := D.twoColorBound hp hd
    rw [hp]
    exact Nat.add_le_add_right this 1
  have h := crossEdgesBound (B := []) (G := G) (H := H) (w := 2) (d := 2) P hd
    (fun i hi => by simpa [toPairs] using D.specialToFree hi) (fun _ hi _ hj => D.specialToSpecial hi hj)
  simpa [show crossEdges G H [] = [] from rfl] using h

end Split

end
end Papers.arxiv_2612_35802.FKSS
