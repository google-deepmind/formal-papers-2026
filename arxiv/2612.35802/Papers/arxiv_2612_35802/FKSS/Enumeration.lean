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

public import Papers.arxiv_2612_35802.FKSS.Joins

@[expose] public section

/-! Count each representative edge at the first matching pair it meets. -/

namespace Papers.arxiv_2612_35802.FKSS
open Classical
noncomputable section
variable {n : Nat}
variable {M S T P Q : List (Pair n)} {i j k : Pair n} {x y u v : Fin n}
    {U : VSet n} {G : Rel n} {c : Coloring n} {a b : Bool}

variable {H : HList n} {A : List (Pair n)}

/-- List the ordered G-edges from a pair to x. -/
def pairEdges (G : Rel n) (i : Pair n) (x : Fin n) : List (Pair n) :=
  [(tip i true,x), (tip i false,x)].filter fun p => decide (G p.1 p.2)

/-- Enumerate edges from each pair to H and to pairs later in the list.
The matching colors themselves are counted separately in `palette`. -/
def crossEdges (G : Rel n) (H : HList n) : List (Pair n) → List (Pair n)
  | [] => []
  | i :: L => H.flatMap (pairEdges G i) ++ L.flatMap (fun j => (ends j).flatMap (pairEdges G i)) ++
      crossEdges G H L

theorem pairEdgesLength (G : Rel n) (i : Pair n) (x : Fin n) : (pairEdges G i x).length = width G i x := by
  simp [pairEdges, width, markEdge, List.filter_cons]
  split <;> split <;> rfl

theorem crossEdgesCons (G : Rel n) (i : Pair n) (H : HList n) (L : List (Pair n)) :
    (crossEdges G H (i :: L)).length = toFree G i H + toPairs G i L + (crossEdges G H L).length := by
  have he (j : Pair n) : ((ends j).flatMap (pairEdges G i)).length = cross G i j := by
    simp [ends, pairEdgesLength, cross, tip]
  simp [crossEdges, List.length_flatMap, Nat.add_assoc, pairEdgesLength, he, toPairs, toFree]

theorem memPairEdges (h : G (tip i a) x) : (tip i a,x) ∈ pairEdges G i x := by
  cases a <;> simp_all [pairEdges]

theorem cover (sym : ∀ x y, G x y → G y x) (no : ∀ x, ¬ G x x) (c : Coloring n) (H : HList n)
    (L : List (Pair n)) (hx : x ∈ H ∨ x ∈ supp L) (hy : y ∈ H ∨ y ∈ supp L)
    (hg : G x y) :
    (x ∈ H ∧ y ∈ H) ∨ shade c (x,y) ∈ (L ++ crossEdges G H L).map (shade c) := by
  induction L with
  | nil => simp [supp] at hx hy; exact .inl ⟨hx,hy⟩
  | cons i L ih =>
    have aux {x y : Fin n} (ha : x ∈ ends i) (hb : y ∈ H ∨ y ∈ supp (i :: L)) (h : G x y) :
        shade c (x,y) ∈ (i :: L ++ crossEdges G H (i :: L)).map (shade c) := by
      obtain ⟨b,rfl⟩ : ∃ b, x = tip i b := by simpa [ends, tip, or_comm] using ha
      rw [List.map_append, List.mem_append, crossEdges]
      rcases hb with hH|hL
      · exact .inr (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨_,hH,memPairEdges h⟩)), rfl⟩)
      change y ∈ ends i ++ supp L at hL
      rcases List.mem_append.mp hL with hI|hL
      · left
        have hi : shade c i ∈ (i :: L).map (shade c) := by simp
        by_cases hne : tip i b = y
        · -- The relation in use consists of genuine edges.
          exact False.elim (no y (hne ▸ h))
        rcases List.mem_cons.mp hI with rfl|hI
        · cases b
          · rw [show shade c (tip i false,i.1) = shade c i from flipColor c i.2 i.1]
            exact hi
          · exact False.elim (hne rfl)
        · obtain rfl := List.mem_singleton.mp hI
          cases b
          · exact False.elim (hne rfl)
          exact hi
      · obtain ⟨j,hj,hyj⟩ := List.mem_flatMap.mp hL
        exact .inr (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨_,hj,List.mem_flatMap.mpr ⟨_,hyj,memPairEdges h⟩⟩)), rfl⟩)
    by_cases hi : x ∈ ends i
    · exact .inr (aux hi hy hg)
    by_cases hj : y ∈ ends i
    · rw [flipColor c x y]
      exact .inr (aux hj hx (sym x y hg))
    have tail {z} (hz : z ∈ H ∨ z ∈ supp (i :: L)) (h : z ∉ ends i) : z ∈ H ∨ z ∈ supp L := by
      change z ∈ H ∨ z ∈ ends i ++ supp L at hz
      simp only [List.mem_append, h, false_or] at hz
      exact hz
    rcases ih (tail hx hi) (tail hy hj) with h|h
    · exact .inl h
    right
    simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons, crossEdges] at h ⊢
    grind

theorem palette {R : Graph n} (hr : rep c R) (F : MatchingData M (free M) (extra R c M) c)
    (hH : ∀ z, z ∈ H ↔ free M z) (hL : ∀ e, e ∈ A ↔ e ∈ M) :
    UsesColors c ≤ A.length + (crossEdges (extra R c M) H A).length := by
  let G := extra R c M
  rw [← List.length_append, ← List.length_map (f := shade c)]
  apply lenSubset (distinctErase _)
  intro col hc
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  by_cases he : c e ∈ M.map (shade c)
  · obtain ⟨i, hi, heq⟩ := List.mem_map.mp he
    exact List.mem_map.mpr ⟨i,List.mem_append_left _ ((hL i).mpr hi),heq⟩
  obtain ⟨f,hf,hfe⟩ := hr.2 e
  have hmem : f ∈ edgeBetween f.val.1 f.val.2 := by simp [edgeBetween, f.property]
  have heq : shade c (f.val.1,f.val.2) = c e := (colorOf hmem).trans hfe
  have hg : G f.val.1 f.val.2 := ⟨⟨f,hmem,hf⟩,by rw [heq]; exact he⟩
  have all (x) : x ∈ H ∨ x ∈ supp A := by
    by_cases hx : x ∈ supp M
    · obtain ⟨i,hi,b,rfl⟩ := memSupp.mp hx
      exact .inr (atTip ((hL _).mpr hi) b)
    exact .inl ((hH _).mpr hx)
  have ne : f.val.1 ≠ f.val.2 := by have := f.property; omega
  have no (x) : ¬ G x x := by simp [G, extra, adj, edgeBetween]
  rcases cover F.sym no c H A (all _) (all _) hg with h|h
  · exact False.elim (F.lock.zero ((hH _).mp h.1) ((hH _).mp h.2) ne hg)
  exact heq ▸ h

theorem crossEdgesBound {d w : Nat} (A B : List (Pair n)) (hd : A.Nodup)
    (ha : ∀ i ∈ A, toFree G i H + toPairs G i B ≤ w)
    (hh : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → cross G i j ≤ d) :
    (crossEdges G H (A ++ B)).length ≤ w*A.length + d*chooseTwo A.length + (crossEdges G H B).length := by
  induction A with
  | nil => simp [chooseTwo]
  | cons i A ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hd
    have h := ih hd (fun j hj => ha j (by simp [hj]))
      (fun j hj k hk => hh j (by simp [hj]) k (by simp [hk]))
    have hc : toPairs G i A ≤ d*A.length := sumBound fun j hj =>
      hh i (by simp) j (by simp [hj]) (fun he => hi (he.symm ▸ hj))
    have hw := ha i (by simp)
    have add : toPairs G i (A ++ B) = toPairs G i A + toPairs G i B := by simp [toPairs]
    rw [List.cons_append, crossEdgesCons, add, List.length_cons, nextChoose, Nat.mul_succ, Nat.mul_add]
    omega

end
end Papers.arxiv_2612_35802.FKSS
