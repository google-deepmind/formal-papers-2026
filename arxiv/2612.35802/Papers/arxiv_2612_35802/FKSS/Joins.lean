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

public import Papers.arxiv_2612_35802.FKSS.Counts

@[expose] public section

/-! FKSS Claims 2–7 and 9–14. The same short path handles both kinds of complete joins. -/

namespace Papers.arxiv_2612_35802.FKSS
open Classical
noncomputable section
variable {n : Nat}
variable {M S T P Q : List (Pair n)} {i j k : Pair n} {x y u v : Fin n}
    {U : VSet n} {G : Rel n} {c : Coloring n} {a b : Bool}

variable {H : HList n} {A : List (Pair n)}

/-- The pair shares a color with an edge between two free vertices. -/
def special (c : Coloring n) (U : VSet n) (i : Pair n) :=
  ∃ x y, U x ∧ U y ∧ x ≠ y ∧ shade c i = shade c (x,y)

/-- The total joins to H and P exceed twice the size of P. -/
def high (G : Rel n) (H : HList n) (P : List (Pair n)) (i : Pair n) :=
  2*P.length < toFree G i H + toPairs G i P

/-- Complete cross adjacency directly or through a third pair from A. -/
def linked (G : Rel n) (A : List (Pair n)) (i j : Pair n) :=
  full G i j ∨ ∃ k ∈ A, k ≠ i ∧ k ≠ j ∧ full G i k ∧ full G j k

theorem Linked.same (B : NoAugment M U G) (hs : A ⊆ M)
    (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) (h : linked G A i j)
    (hx : U x) (hy : U y) (h1 : sees G i x) (h2 : sees G j y) : x = y := by
  apply Classical.byContradiction
  intro hxy
  rcases h with h|⟨k,hk,hki,hkj,hik,hjk⟩
  · exact B.two (hs hi) (hs hj) hne hx hy hxy h1 h2 h
  exact B.three (hs hi) (hs hj) (hs hk) hne hki.symm hkj.symm hx hy hxy h1 h2 hik hjk

theorem MatchingData.specialCrossBound (F : MatchingData M U G c) (hi : i ∈ M) (hj : j ∈ M)
    (hn : i ≠ j) (h : special c U j) : cross G i j ≤ 2 := by
  obtain ⟨x,y,hx,hy,hxy,he⟩ := h
  have B := F.move j hj x y hx hy hxy he
  exact B.crossCap ((List.mem_erase_of_ne hn).mpr hi) (.inr ⟨_,rfl⟩)
    (.inr ⟨_,rfl⟩) (F.lock.opp hj true)

theorem MatchingData.mustMeet (F : MatchingData M U G c) (hi : i ∈ M)
    (hx : U x) (hy : U y) (hxy : x ≠ y) (he : shade c i = shade c (x,y))
    (hz : U u) (hs : sees G i u) : u = x ∨ u = y := by
  obtain ⟨a, ha⟩ := hs
  have B := F.move i hi x y hx hy hxy he
  apply Classical.byContradiction
  intro hn
  exact B.zero (.inr ⟨a, rfl⟩) (Or.inl ⟨hz, by grind, by grind⟩)
    (F.lock.apartTip hi hz a) ha

theorem MatchingData.specialFreeBound (F : MatchingData M (verts H) G c) (hd : H.Nodup)
    (hi : i ∈ M) (hs : special c (verts H) i) : toFree G i H ≤ 2 := by
  obtain ⟨x,y,hx,hy,hxy,he⟩ := hs
  by_cases h : ∀ z ∈ H, width G i z ≤ 1
  · have hs' : (H.filter fun z => decide (0 < width G i z)).length ≤ 2 :=
      lenSubset (List.Nodup.sublist List.filter_sublist hd) (r := [x,y]) (by
        intro z hz
        have hz' := List.mem_filter.mp hz
        simpa using F.mustMeet hi hx hy hxy he hz'.1 (widthPos.mp (of_decide_eq_true hz'.2)))
    have hl : toFree G i H ≤ (H.filter fun z => decide (0 < width G i z)).length := by
      clear hd hx hy F hs'
      induction H with
      | nil => simp [toFree]
      | cons z H ih =>
        have h1 := h z (by simp)
        have h2 := ih (fun w hw => h w (by simp [hw]))
        simp only [toFree, List.map_cons, List.sum_cons, List.filter_cons] at *
        split <;> simp_all only [decide_eq_true_eq, List.length_cons] <;> omega
    omega
  obtain ⟨z, hz⟩ := Classical.not_forall.mp h
  have hz' : z ∈ H := by grind
  have h2 : 1 < width G i z := by grind
  refine oneNeighborBound (U := verts H) (x := z) hd (fun _ hh => hh) ?_
  rintro u hu ⟨b,hb⟩
  exact Classical.byContradiction fun hn =>
    F.lock.one hi hu hz' hn hb (doubleEdge h2 (!b))

/-- Matching data separated into the special pairs P and the remaining pairs A. -/
structure Split (M P A : List (Pair n)) (H : HList n) (G : Rel n) (c : Coloring n) : Prop where
  frame : MatchingData M (verts H) G c
  hd : H.Nodup
  hl : 3 ≤ H.length
  key : ∀ i, i ∈ P ↔ i ∈ M ∧ special c (verts H) i
  rest : ∀ i, i ∈ A ↔ i ∈ M ∧ ¬ special c (verts H) i

namespace Split
variable (D : Split M P A H G c)
include D

theorem sub : A ⊆ M := fun {_} hi => ((D.rest _).mp hi).1

theorem apart (hi : i ∈ A) (hj : j ∈ P) : i ≠ j := by
  rintro rfl
  exact ((D.rest _).mp hi).2 ((D.key _).mp hj).2

theorem caps (hi : i ∈ A) (hj : j ∈ P) : cross G i j ≤ 2 :=
  D.frame.specialCrossBound (D.sub hi) ((D.key _).mp hj).1 (D.apart hi hj) ((D.key _).mp hj).2

theorem toSpecialBound (hi : i ∈ A) : toPairs G i P ≤ 2*P.length :=
  sumBound fun _ hj => D.caps hi hj

theorem active (hi : i ∈ A) (hb : high G H P i) : reaches G (verts H) i := by
  apply Classical.byContradiction
  intro h
  have he := toFreeZero (H := H) (fun _ h => h) h
  have := D.toSpecialBound hi
  unfold high at hb
  omega

theorem remote (x : Fin n) :
    ∃ u v, u ∈ H ∧ v ∈ H ∧ u ≠ v ∧ u ≠ x ∧ v ≠ x := by
  have fresh (l : List (Fin n)) (hl : l.length < 3) : ∃ u ∈ H, u ∉ l := by
    apply Classical.byContradiction
    intro h
    have := lenSubset D.hd (r := l) (fun u hu => Classical.byContradiction fun h' => h ⟨u,hu,h'⟩)
    have := D.hl
    omega
  obtain ⟨u, hu, hux⟩ := fresh [x] (by simp)
  obtain ⟨v, hv, hvx⟩ := fresh [u,x] (by simp)
  simp at hux hvx
  exact ⟨u,v,hu,hv,Ne.symm hvx.1,hux,hvx.2⟩

-- A complete join to a pair seeing x forces the loss of both possible edges
-- to the owner of an unmatched edge avoiding x. This also holds for a two-step join.
theorem deficit (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
    (h : linked G A i j) (hr : reaches G (verts H) j) :
    toFree G i H ≤ 2 ∧ toPairs G i P + 2 ≤ 2*P.length := by
  obtain ⟨x,hx,h2⟩ := hr
  have hs : ∀ y, verts H y → sees G i y → y = x :=
    fun y hy h1 => Linked.same D.frame.lock D.sub hi hj hne h hy hx h1 h2
  refine ⟨oneNeighborBound D.hd (U := verts H) (fun _ h => h) hs, ?_⟩
  obtain ⟨u,v,hu,hv,huv,hux,hvx⟩ := D.remote x
  obtain ⟨k,hk,hcol⟩ := D.frame.owner u v hu hv huv
  have hp := (D.key k).mpr ⟨hk,u,v,hu,hv,huv,hcol⟩
  have gz : cross G i k = 0 := by
    apply noTie
    rintro ⟨a,b,hab⟩
    have B := D.frame.move k hk u v hu hv huv hcol
    have hsub : A ⊆ M.erase k :=
      fun {_} hx => (List.mem_erase_of_ne (D.apart hx hp)).mpr (D.sub hx)
    have he := Linked.same B hsub hi hj hne h (x := tip k b) (y := x)
      (.inr ⟨_,rfl⟩) (.inl ⟨hx,hux.symm,hvx.symm⟩) ⟨a,hab⟩ h2
    exact D.frame.lock.apartTip hk hx b he
  have hperm := List.perm_cons_erase hp
  have hlen := hperm.length_eq
  have hsum := (hperm.map (cross G i)).sum_nat
  have hcap := sumBound (L := P.erase k) (f := cross G i) (d := 2)
    (fun j hj => D.caps hi (List.erase_subset hj))
  simp only [List.length_cons, List.map_cons, List.sum_cons, gz, Nat.zero_add] at hlen hsum
  unfold toPairs
  omega

theorem notLinked (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
    (hb : high G H P i) (hr : reaches G (verts H) j) : ¬ linked G A i j := by
  intro h
  have := D.deficit hi hj hne h hr
  unfold high at hb
  omega

theorem highPairBound (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
    (hb : high G H P i) (hb' : high G H P j) : cross G i j ≤ 3 :=
  Nat.le_of_not_gt fun h => D.notLinked hi hj hne hb (D.active hj hb') (.inl (crossFull h))

theorem lowPairBound (hi : i ∈ A) (hl : ¬ high G H P i) (hq : Q.Nodup)
    (hiQ : i ∉ Q) (hb : ∀ j ∈ Q, j ∈ A ∧ high G H P j) :
    toFree G i H + toPairs G i P + toPairs G i Q ≤ 2*P.length + 3*Q.length := by
  by_cases h : ∀ j ∈ Q, cross G i j ≤ 3
  · have hq' : toPairs G i Q ≤ 3*Q.length := sumBound h
    unfold high at hl
    omega
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h
  have hjQ : j ∈ Q := by grind
  have hf : full G i j := crossFull (by grind)
  obtain ⟨hjA, hjb⟩ := hb j hjQ
  have hij : i ≠ j := fun he => hiQ (he.symm ▸ hjQ)
  have flip {k l : Pair n} (h : full G k l) : full G l k :=
    fun a b => D.frame.sym _ _ (h b a)
  have hzero : toFree G i H = 0 := toFreeZero (U := verts H) (fun _ h => h)
    (fun hr => D.notLinked hjA hi hij.symm hjb hr (.inl (flip hf)))
  have hdef := (D.deficit hi hjA hij (.inl hf) (D.active hjA hjb)).2
  have hem (k) (hk : k ∈ Q.erase j) : cross G i k ≤ 3 := by
    obtain ⟨hkj,hkQ⟩ := hq.mem_erase_iff.mp hk
    obtain ⟨hkA,hkb⟩ := hb k hkQ
    have hik : i ≠ k := fun he => hiQ (he.symm ▸ hkQ)
    exact Nat.le_of_not_gt fun hh => D.notLinked hkA hjA hkj hkb (D.active hjA hjb)
      (.inr ⟨i,hi,hik,hij,flip (crossFull hh),flip hf⟩)
  have hperm := List.perm_cons_erase hjQ
  have hlen := hperm.length_eq
  have hsum := (hperm.map (cross G i)).sum_nat
  have hcap := sumBound hem
  have h4 := crossCap G i j
  simp only [List.length_cons, List.map_cons, List.sum_cons] at hlen hsum
  unfold toPairs at hdef ⊢
  omega

end Split

end
end Papers.arxiv_2612_35802.FKSS
