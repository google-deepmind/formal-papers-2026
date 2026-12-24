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

public import Papers.arxiv_2612_35802.CycleBridge

@[expose] public section

/-! The upper bound. Work inside the given vertex set so induction on its
order does not require changing the type of the coloring.

For small orders the dense case leads to a clique by successive deletions.
For large orders either an entire block can be deleted cheaply, or the
remaining vertices support a selective graph. We can split its components
costing at most one color, even when the deleted vertices are restored. -/
namespace Papers.arxiv_2612_35802.CycleBound
open Classical
noncomputable section
variable {n k d q a b : Nat} {S U : VSet n} {c : Coloring n} {x : Fin n}

theorem rect (r u v : Nat) :
    chooseTwo (r+u) + chooseTwo (r+v) ≤ chooseTwo (r+u+v) + chooseTwo r := by
  have := twiceChoose (r+u)
  have := twiceChoose (r+v)
  have := twiceChoose (r+u+v)
  have := twiceChoose r
  have := Nat.zero_le (u*v)
  grind

theorem joinSmall (ha : 0 < a) (hb : 0 < b) (hua : a ≤ d) (hub : b ≤ d) :
    chooseTwo a + chooseTwo b + 1 ≤ val (a+b) d := by
  have := twiceChoose a
  have := twiceChoose b
  by_cases h : a+b ≤ d
  · rw [valSmall h]
    have := twiceChoose (a+b)
    have := Nat.mul_pos ha hb
    grind
  rw [valStep (by omega) (by omega),valSmall (by omega)]
  have := twiceChoose d
  have := twiceChoose (a+b-d)
  have he : d = (a+b-d)+(d-a)+(d-b) := by omega
  have h1 : a = (a+b-d)+(d-b) := by omega
  have h2 : b = (a+b-d)+(d-a) := by omega
  have hh := rect (a+b-d) (d-a) (d-b)
  rw [←he,←h1,←h2] at hh
  omega

theorem joinVal {a b : Nat} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    val a d + val b d + 1 ≤ val (a+b) d := by
  by_cases h : d < a
  · have hi := joinVal hd (a := a-d) (by omega) hb
    rw [valStep h hd,valStep (N := a+b) (by omega) hd,show a+b-d = a-d+b by omega]
    omega
  by_cases h' : d < b
  · have hi := joinVal hd ha (b := b-d) (by omega)
    rw [valStep h' hd,valStep (N := a+b) (by omega) hd,show a+b-d = a+(b-d) by omega]
    omega
  rw [valSmall (by omega : a ≤ d),valSmall (by omega : b ≤ d)]
  exact joinSmall ha hb (by omega) (by omega)
termination_by a+b
decreasing_by all_goals omega

theorem valTwo (a : Nat) : val a 2 = a-1 := by
  by_cases h : 2 < a
  · rw [valStep h (by omega),valTwo (a-2)]
    have : chooseTwo 2 = 1 := rfl
    omega
  rw [valSmall (by omega)]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> rfl
termination_by a
decreasing_by omega

theorem triangleLoss (hs : safe c S 3) (hx : S x) :
    palette c S ≤ palette c (without S x) + 1 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨G,hg⟩ := getSample c S
  let R := marked c S G
  have hm : 2 ≤ card (pins c S R x) := pinCount hg (by omega)
  obtain ⟨a,ha⟩ := cardPos (S := pins c S R x) (by omega)
  obtain ⟨b,hb,hba⟩ := vineOther hm a
  obtain ⟨e,he,he'⟩ := ha.1
  obtain ⟨f,hf,hf'⟩ := hb.1
  have ha' : S a := by have := hg.2.1 _ he'.1;have := pairVertices he;unfold endsIn at *;grind
  have hb' : S b := by have := hg.2.1 _ hf'.1;have := pairVertices hf;unfold endsIn at *;grind
  have hxa := adjNe ha.1
  have hxb := adjNe hb.1
  have hp := pathPrepend (pathSingleton R hb') rfl hb.1 hx (by simp [hxb])
  have hq := pathPrepend hp rfl (adjSym ha.1) ha' (by simp [hxa.symm,hba.symm])
  obtain ⟨g,h1,h2⟩ := collide hs (rainbowSub hg.1 (fun _ h' => h'.1)) hq
    (x := a) (y := b) rfl rfl rfl (by decide)
  have ht : starred c S x (col c a b) := by
    rw [←h2]
    simp only [pathGraph,onEdges,pathEdges,List.mem_append,List.not_mem_nil,or_false] at h1
    rcases h1 with h1|h1
    · rw [eqCol c h1,colSym];exact ha.2
    rw [eqCol c h1];exact hb.2
  obtain ⟨i,hi⟩ := getEdge hba.symm
  exact ((pairEnds hi).2.2 _ (ht _ (edgeEnds hi ha' hb') (eqCol _ hi))).elim hxa hxb

/-- Inductive cycle bound for all subsets of S with fewer vertices. -/
def smaller (c : Coloring n) (S : VSet n) (k : Nat) :=
  ∀ U, inside U S → card U < card S → palette c U ≤ val (card U) (k-1)

theorem underHigh (hk : 4 ≤ k) (hs : safe c S k) (hi : inside U S)
    (hu : high c U (k/2)) (hn : card (diffV S U)+2 ≤ k) (hl : k ≤ card U)
    (ih : smaller c S k) : palette c S ≤ val (card S) (k-1) := by
  obtain ⟨D,hd,hl',hu',he⟩ := splitHigh hk hs hi hu hn hl
  have hc : card D + card (diffV S D) = card S := stableSplit hd
  have h1 := ih D hd hu'
  have h2 := ih (diffV S D) (fun _ h => h.1) (by omega)
  have hv := joinVal (d := k-1) (by omega) hl' (b := card (diffV S D)) (by omega)
  rw [hc] at hv
  omega

theorem trim {S : VSet n} {q : Nat} (hk : 6 ≤ k) (hu : q < k/2) (hn : card S = k-1+q)
    (hs : safe c S k) (hd : dense (palette c S) k q)
    (he : k = 7 → q ≤ 1 ∨ ¬ high c S (k/2)) :
    ∃ B, inside B S ∧ card B = k-1 ∧ palette c S ≤ palette c B + chooseTwo (q+1) := by
  cases q with
  | zero => exact ⟨S,fun _ h => h,hn,Nat.le_add_right _ _⟩
  | succ q =>
    have hl : ∃ v, S v ∧ palette c S ≤ palette c (without S v) + (q+1) := by
      by_cases h7 : k = 7 → q+1 ≤ 1
      · exact denseLow hn hk (by omega) hu hs hd h7
      have hh : k = 7 ∧ q = 1 := by grind
      apply Classical.byContradiction
      intro h
      apply (he hh.1).resolve_left (by omega)
      intro v hv
      have : ¬palette c S ≤ palette c (without S v) + (q+1) := fun h' => h ⟨v,hv,h'⟩
      omega
    obtain ⟨v,hv,hv'⟩ := hl
    have hc := removeOneCard hv
    have hi : inside (without S v) S := fun _ h => h.1
    obtain ⟨B,hb,h1,h2⟩ := trim (q := q) hk (by omega) (by omega) (safeMono hs hi)
      (by unfold dense at *;rw [nextChoose (q+1)] at hd;omega) (fun _ => .inl (by omega))
    exact ⟨B,fun _ h => hi _ (hb _ h),h1,by rw [nextChoose (q+1)];omega⟩
termination_by q

theorem shortOrder (hk : 4 ≤ k) (hs : safe c S k) (hn : card S = k-1+q)
    (hq : 1 ≤ q) (hu : q < k-1) (ih : smaller c S k) :
    palette c S ≤ val (card S) (k-1) := by
  by_cases hh : high c S (k/2)
  · have hi : inside S S := fun _ h => h
    have hc : card S + card (diffV S S) = card S := stableSplit hi
    exact underHigh hk hs hi hh (by omega) (by omega) ih
  rw [valStep (by omega) (by omega),show card S-(k-1) = q by omega,valSmall (by omega)]
  apply Classical.byContradiction
  intro h
  have hd : chooseTwo (k-1) + chooseTwo q + 2 ≤ palette c S := by omega
  have hlo (v) (hv : S v) :
      palette c (without S v) + max q 2 ≤ palette c S := by
    have hc := removeOneCard hv
    have he := ih (without S v) (fun _ h' => h'.1) (by omega)
    by_cases hq' : q = 1
    · rw [show card (without S v) = k-1 by omega,valSmall (by omega)] at he
      omega
    rw [valStep (by omega) (by omega),show card (without S v)-(k-1) = q-1 by omega,
      valSmall (by omega)] at he
    have hnext : chooseTwo q = chooseTwo (q-1) + (q-1) := by
      have ht := nextChoose (q-1)
      rw [Nat.sub_add_cancel hq] at ht
      exact ht
    omega
  have hl : max q 2 < k/2 := by
    apply Classical.byContradiction
    intro hn
    exact hh (fun v hv => by have := hlo v hv;omega)
  have hk' : 6 ≤ k := by omega
  have hden : dense (palette c S) k q := by unfold dense;rw [nextChoose];omega
  obtain ⟨B,hb,hc,he⟩ := trim hk' (by omega) hn hs hden (fun _ => .inr hh)
  by_cases h' : q = 1
  · subst q
    have hle := palMax c B
    rw [hc] at hle
    have : chooseTwo (1+1) = 1 := rfl
    omega
  exact normalEnd hk' (by omega) (by omega) hs hb hc hn hd
    (fun v hv => by have := hlo v hv;omega) he

theorem peel {S : VSet n} (l : Nat) (c : Coloring n) (k : Nat) :
    (∃ U, inside U S ∧ card S < card U + l ∧ high c U (k/2)) ∨
    (∃ U, inside U S ∧ card U + l = card S ∧
        palette c S ≤ palette c U + l*(k/2-1)) := by
  induction l generalizing S with
  | zero => exact .inr ⟨S,fun _ h => h,rfl,by simp⟩
  | succ l ih =>
    by_cases hh : high c S (k/2)
    · exact .inl ⟨S,fun _ h => h,by omega,hh⟩
    have he : ∃ v, S v ∧ palette c S ≤ palette c (without S v) + (k/2-1) := by
      apply Classical.byContradiction
      intro hn;apply hh
      intro v hv
      have : ¬palette c S ≤ palette c (without S v) + (k/2-1) := fun h => hn ⟨v,hv,h⟩
      omega
    obtain ⟨v,hv,he'⟩ := he
    have hc := removeOneCard hv
    rcases ih (S := without S v) with ⟨U,hi,hl,hu⟩|⟨U,hi,hl,hu⟩
    · exact .inl ⟨U,fun _ h => (hi _ h).1,by omega,hu⟩
    exact .inr ⟨U,fun _ h => (hi _ h).1,by omega,by rw [Nat.succ_mul];omega⟩

theorem manyOrder (hk : 4 ≤ k) (hs : safe c S k) (hn : 2*(k-1) ≤ card S)
    (ih : smaller c S k) : palette c S ≤ val (card S) (k-1) := by
  rcases peel (S := S) (k-1) c k with ⟨U,hi,hl,hu⟩|⟨U,hi,hl,hu⟩
  · have : card U + card (diffV S U) = card S := stableSplit hi
    exact underHigh hk hs hi hu (by omega) (by omega) ih
  have he := ih U hi (by omega)
  rw [valStep (by omega) (by omega),show card S-(k-1) = card U by omega]
  have ht := Nat.mul_le_mul_left (k-1) (show 2*(k/2-1)+1 ≤ k-1 by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at ht
  have := twiceChoose (k-1)
  omega

theorem upper (hk : 3 ≤ k) {S : VSet n} (hs : safe c S k) :
    palette c S ≤ val (card S) (k-1) := by
  by_cases h : card S ≤ k-1
  · rw [valSmall h];exact palMax _ _
  have ih : smaller c S k := fun _ hi _ => upper hk (safeMono hs hi)
  by_cases h3 : k = 3
  · subst k
    obtain ⟨x,hx⟩ := cardPos (S := S) (by omega)
    have := removeOneCard hx
    have ht := ih (without S x) (fun _ h' => h'.1) (by omega)
    have := triangleLoss hs hx
    rw [show 3-1 = 2 by rfl,valTwo] at ht ⊢
    omega
  by_cases hn : 2*(k-1) ≤ card S
  · exact manyOrder (by omega) hs hn ih
  exact shortOrder (q := card S-(k-1)) (by omega) hs (by omega) (by omega) (by omega) ih
termination_by card S
decreasing_by assumption

theorem exactValue (n : Nat) (hk : 3 ≤ k) : cycleAR n k = val n (k-1) := by
  apply Nat.le_antisymm _ (lower n hk)
  apply cycleBound.mpr
  intro c hs
  have := upper hk hs
  rwa [paletteAll,cardAll] at this

end
end Papers.arxiv_2612_35802.CycleBound
