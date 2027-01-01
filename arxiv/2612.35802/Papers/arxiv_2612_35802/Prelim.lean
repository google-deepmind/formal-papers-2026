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

public import Papers.arxiv_2612_35802.Lower
public import Papers.arxiv_2612_35802.HY

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {F H : List Nat} {a b : Nat} {c : Coloring n} {G : Graph n}

/- Spanning matching construction. Edges incident to exactly one of v,w
   have color 0. The edge vw and the edges from u into the clique have
   color 1. Every edge of the clique has its own fresh color. -/
/-- Give distinct labels outside a distinguished triple and use two labels on the remaining
edges. -/
def tripleColor (u v w : Fin n) : Coloring n := fun e =>
  if endsIn (outside (verts [u,v,w])) e then edgeCode e
  else if incident e v ∧ incident e w then 1
  else if incident e v ∨ incident e w then 0 else 1

theorem triplePalette {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    UsesColors (tripleColor u v w) = chooseTwo (n-3)+2 := by
  let S := outside (verts [u,v,w])
  have hs : card S = n-3 := by
    have h := cardOutside (verts [u,v,w])
    rw [cardList (by simp [huv,huw,hvw]),List.length_cons,List.length_cons,List.length_cons,
      List.length_nil] at h
    unfold S
    omega
  obtain ⟨e,he⟩ := pairExists huv
  obtain ⟨f,hf⟩ := pairExists hvw
  have h0 : tripleColor u v w e = 0 := by
    have := pairVertices (e := e) (x := u) (y := v) (by simp [he])
    simp only [tripleColor,endsIn,outside,verts,List.mem_cons,List.not_mem_nil,incident]
    grind
  have h1 : tripleColor u v w f = 1 := by
    have := pairVertices (e := f) (x := v) (y := w) (by simp [hf])
    simp only [tripleColor,endsIn,outside,verts,List.mem_cons,List.not_mem_nil,incident]
    grind
  let t := (edges (endsIn S)).map edgeCode
  have ht : t.Nodup := mappedDistinct (edgeListNodup _) fun _ _ _ _ => edgeCodeInj
  have hl (i : Nat) (hi : i ∈ t) : 2 ≤ i := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    unfold edgeCode;omega
  have hd : (0::1::t).Nodup := List.nodup_cons.mpr ⟨by
    intro h
    rcases List.mem_cons.mp h with h|h
    · contradiction
    have := hl _ h;omega, List.nodup_cons.mpr ⟨by intro h;have := hl _ h;omega,ht⟩⟩
  rw [← paletteSize]
  have heq : (colors (tripleColor u v w) (complete n)).length = (0::1::t).length := by
    apply lenAgree (show (colors (tripleColor u v w) (complete n)).Nodup from distinctErase _) hd
    intro i
    rw [memColors,List.mem_cons,List.mem_cons]
    constructor
    · rintro ⟨a,_,rfl⟩
      unfold tripleColor
      split
      · exact Or.inr (Or.inr (List.mem_map.mpr ⟨a,(memEdges _).mpr (by assumption),rfl⟩))
      repeat' split
      all_goals simp
    rintro (rfl|rfl|hi)
    · exact ⟨e,trivial,h0⟩
    · exact ⟨f,trivial,h1⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    have hn : endsIn (outside (verts [u,v,w])) a := (memEdges _).mp ha
    exact ⟨a,trivial,by simp [tripleColor,hn]⟩
  rw [heq,List.length_cons,List.length_cons]
  have ht' : t.length = chooseTwo (n-3) := by
    unfold t
    rw [List.length_map]
    exact (cliqueCount S).trans (congrArg chooseTwo hs)
  rw [ht']

theorem matchedEdge {ps : List (WalkList n)} (hl : ∀ p ∈ ps, p.length = 2)
    (hd : ps.flatten.Nodup) {z : Fin n} (hz : z ∈ ps.flatten) :
    ∃ e ∈ ps.flatMap pathEdges, incident e z ∧
      ∀ f ∈ ps.flatMap pathEdges, incident f z → f = e := by
  induction ps with
  | nil => simp at hz
  | cons p ps ih =>
    have h := hl p (List.mem_cons_self ..)
    have he : ∃ a b, p = [a,b] := by
      match p with
      | [] | [_] | _::_::_::_ => simp at h
      | [a,b] => exact ⟨a,b,rfl⟩
    obtain ⟨a,b,rfl⟩ := he
    rw [List.flatten_cons,List.nodup_append] at hd
    rw [List.flatten_cons,List.mem_append] at hz
    have hne : a ≠ b := by simpa using hd.1
    obtain ⟨e,he⟩ := pairExists hne
    have he' : pathEdges [a,b] = [e] := by simp [pathEdges,he]
    rw [List.flatMap_cons,he',List.singleton_append]
    have hv := pairEnds (e := e) (x := a) (y := b) (by simp [he])
    rcases hz with hz|hz
    · refine ⟨e,List.mem_cons_self ..,?_,?_⟩
      · simp at hz;grind
      intro f hf hi
      rcases List.mem_cons.mp hf with heq|hf
      · exact heq
      obtain ⟨q,hq,hf'⟩ := List.mem_flatMap.mp hf
      exact False.elim (hd.2.2 z hz z (List.mem_flatten.mpr ⟨q,hq,pathEnds hf' z hi⟩) rfl)
    obtain ⟨f,hf,hi,hu⟩ := ih (fun q hq => hl _ (List.mem_cons_of_mem _ hq)) hd.2.1 hz
    refine ⟨f,List.mem_cons_of_mem _ hf,hi,?_⟩
    intro g hg hi'
    rcases List.mem_cons.mp hg with rfl|hg
    · exact False.elim (hd.2.2 z (by have := hv.2.2 z hi';simp;assumption) z hz rfl)
    exact hu _ hg hi'

theorem tripleAvoid {u v w : Fin (2*m)} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    avoids (tripleColor u v w) (matching m) := by
  rintro ⟨ps,⟨hl,hd⟩,hc⟩
  have hf : ps.flatten.length = 2*m := by rw [List.length_flatten,hl,matchingSum]
  have hp : ∀ p ∈ ps, p.length = 2 := by
    have ht : ps.length = m := by simpa [matching] using congrArg List.length hl
    apply List.map_eq_replicate_iff.mp
    rw [ht];exact hl
  have hfull : ∀ z : Fin (2*m), z ∈ ps.flatten := by
    intro z
    apply Classical.byContradiction
    intro hn
    have := lenSubset (List.nodup_cons.mpr ⟨hn,hd⟩) (r := List.finRange (2*m))
      fun _ _ => List.mem_finRange _
    rw [List.length_cons,hf,List.length_finRange] at this
    omega
  obtain ⟨e,he,hev,he'⟩ := matchedEdge hp hd (hfull v)
  obtain ⟨f,hf,hfw,hf'⟩ := matchedEdge hp hd (hfull w)
  have ha {g : Edge (2*m)} (h : incident g u ∨ incident g v ∨ incident g w) :
      ¬ endsIn (outside (verts [u,v,w])) g := by
    simp only [incident] at h
    simp only [endsIn,outside,verts,List.mem_cons,List.not_mem_nil]
    grind
  by_cases h : e = f
  · subst f
    obtain ⟨g,hg,hgu,_⟩ := matchedEdge hp hd (hfull u)
    have hn : g ≠ e := by
      intro heq
      subst g
      unfold incident at hev hfw hgu
      grind
    have hgv : ¬incident g v := fun h => hn (he' g hg h)
    have hgw : ¬incident g w := fun h => hn (hf' g hg h)
    apply hn
    apply injectList hc hg he
    simp [tripleColor,ha (Or.inl hgu),ha (Or.inr (Or.inl hev)),hev,hfw,hgv,hgw]
  have hew : ¬incident e w := fun hew => h (hf' e he hew)
  have hfv : ¬incident f v := fun hfv => h (he' f hf hfv).symm
  apply h
  apply injectList hc he hf
  simp [tripleColor,ha (Or.inr (Or.inl hev)),ha (Or.inr (Or.inr hfw)),hev,hfw,hew,hfv]

theorem spanningMatchingLower (hm : 3 ≤ m) :
    K m + 1 ≤ antiRamsey (2*m) (matching m) := by
  let u : Fin (2*m) := ⟨0,by omega⟩
  let v : Fin (2*m) := ⟨1,by omega⟩
  let w : Fin (2*m) := ⟨2,by omega⟩
  have huv : u ≠ v := by simp [u,v]
  have huw : u ≠ w := by simp [u,w]
  have hvw : v ≠ w := by simp [v,w]
  have h := arWitness (tripleAvoid huv huw hvw)
  rw [triplePalette huv huw hvw] at h
  exact h

-- The matching formulas of CLT, FKSS and HY. Equations (1.1), (1.2).
theorem matchingSpanning (hm : 3 ≤ m) :
    antiRamsey (2*m) (matching m) = max (K m+1) (L m (2*m)) :=
  HY.matchingSpanningProof hm HY.hyBase (spanningMatchingLower hm)

-- Internal elementary cases and conversion to the original API.
/-- Color the complete graph of order four by its three pairs of disjoint edges. -/
def oppositePairs : Coloring 4 := fun e =>
  if e.val.1.val + e.val.2.val = 3 then 0
  else if (e.val.1.val + e.val.2.val)%2 = 0 then 1 else 2


theorem twoEdgesAvoidance (d : Coloring n) :
    avoids d (matching 2) ↔ ∀ e f, apart (incident e) (incident f) → d e = d f := by
  constructor
  · intro h e f ha
    apply Classical.byContradiction
    intro hc
    apply h
    have ex : e.val.1 ≠ e.val.2 := by have := e.property; omega
    have fx : f.val.1 ≠ f.val.2 := by have := f.property; omega
    refine ⟨[[e.val.1,e.val.2],[f.val.1,f.val.2]],⟨rfl,?_⟩,?_⟩
    · simp [List.nodup_cons]
      unfold apart incident at ha
      grind
    have hedge (a : Edge n) : pathEdges [a.val.1,a.val.2] = [a] := by
      simp [pathEdges,edgeBetween,a.property]
    simp [hedge,hc]
  · rintro h ⟨ps,⟨hl,hd⟩,hr⟩
    change ps.map List.length = [2,2] at hl
    obtain ⟨p,ts,rfl,hp,ht⟩ := List.map_eq_cons_iff.mp hl
    obtain ⟨q,rfl,hq⟩ := List.map_eq_singleton_iff.mp ht
    have two {p : WalkList n} (hp : p.length = 2) : ∃ x y, p = [x,y] := by
      match p with
      | [] | [_] | _::_::_::_ => simp at hp
      | [x,y] => exact ⟨x,y,rfl⟩
    obtain ⟨x,y,rfl⟩ := two hp
    obtain ⟨u,v,rfl⟩ := two hq
    simp at hd
    obtain ⟨e,he⟩ := pairExists (x := x) (y := y) (by grind)
    obtain ⟨f,hf⟩ := pairExists (x := u) (y := v) (by grind)
    have h1 := (pairEnds (e := e) (x := x) (y := y) (by simp [he])).2.2
    have h2 := (pairEnds (e := f) (x := u) (y := v) (by simp [hf])).2.2
    have heq := h e f (by intro z hz hz'; have := h1 z hz;have := h2 z hz';grind)
    simp [pathEdges,he,hf,heq] at hr

theorem oppositePairConstruction : UsesColors oppositePairs = 3 ∧ avoids oppositePairs (matching 2) := by
  constructor
  · decide
  rw [twoEdgesAvoidance]
  intro e f ha
  have h1 := e.property
  have h2 := f.property
  have hx := ha _ (Or.inl rfl)
  have hy := ha _ (Or.inr rfl)
  unfold incident at hx hy
  unfold oppositePairs
  repeat' split
  all_goals omega

theorem twoEdgesFour : antiRamsey 4 (matching 2) = 3 := by
  apply Nat.le_antisymm
  · apply arBound.mpr
    intro d h
    have ha := (twoEdgesAvoidance d).mp h
    let a : Edge 4 := ⟨(0,1),by decide⟩
    let b : Edge 4 := ⟨(0,2),by decide⟩
    let f : Edge 4 := ⟨(0,3),by decide⟩
    have classify : ∀ e ∈ completeEdges 4,
        e = a ∨ e = b ∨ e = f ∨ apart (incident e) (incident a) ∨
          apart (incident e) (incident b) ∨ apart (incident e) (incident f) := by
      unfold apart incident
      decide
    have hb := lenSubset (distinctErase ((completeEdges 4).map d))
      (r := [d a,d b,d f]) fun i hi => by
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
        have := classify e he
        simp only [List.mem_cons,List.not_mem_nil]
        grind
    exact hb
  · obtain ⟨he,h⟩ := oppositePairConstruction
    exact he ▸ arWitness h

theorem twoEdgesLarger (hn : 5 ≤ n) : antiRamsey n (matching 2) = 1 := by
  apply Nat.le_antisymm
  · apply arBound.mpr
    intro d hd
    have ha := (twoEdgesAvoidance d).mp hd
    have eq (e f : Edge n) : d e = d f := by
      by_cases h : apart (incident e) (incident f)
      · exact ha e f h
      unfold apart at h
      obtain ⟨v,hv⟩ := Classical.not_forall.mp h
      have hve : incident e v := by grind
      have hvf : incident f v := by grind
      let p := [v,other v e,other v f]
      have hp : card (verts p) ≤ 3 :=
        lenSubset (distinctVertices (verts p)) (r := p) fun _ hx => vertexMem.mp hx
      obtain ⟨g,hg⟩ := outsidePair (S := verts p) (by omega)
      have aux (j : Edge n) (hj : incident j v) (hk : other v j ∈ p) :
          apart (incident j) (incident g) := by
        have h' := (pairEnds (e := j) (x := v) (y := other v j)
          (by simp [recover hj])).2.2
        intro x hx hx'
        have hxp : x ∈ p := by rcases h' x hx with rfl|rfl; simp [p];exact hk
        rcases hx' with rfl|rfl
        · exact hg.1 hxp
        exact hg.2 hxp
      exact (ha e g (aux e hve (by simp [p]))).trans (ha f g (aux f hvf (by simp [p]))).symm
    let a : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩
    exact lenSubset (distinctErase ((completeEdges n).map d)) (r := [d a]) fun i hi => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
      exact List.mem_singleton.mpr (eq e a)
  · have h := cliqueKLower (n := n) (m := 2) (F := [2,2]) (by decide) (by omega) rfl
      (by simp)
    exact h

/-- FKSS, Theorem 1.1, with one subtracted from the forcing threshold. -/
theorem matchingNonspanning (hm : 3 ≤ m) (hn : 2*m < n) :
    antiRamsey n (matching m) = max (K m) (L m n) :=
  FKSS.formula hm hn (twoEdgesLarger (by omega))

/-- Critical host order in the two-path argument. -/
def pairStart (m : Nat) := (5*m-1)/2
/-- Minimum degree threshold used at the initial two-path order, split by parity. -/
def baseDegree (m : Nat) := if m%2 = 1 then m-2 else m/2-1

theorem linearIdentity (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    L m n + chooseTwo (m-1) = (m-2)*n+1 := by
  have h : chooseTwo (m-1) ≤ (m-2)*n := by
    unfold chooseTwo
    rw [Nat.mul_comm,Nat.sub_sub,show 1+1=2 by rfl]
    have := Nat.mul_le_mul_left (m-2) (show m-1 ≤ n by omega)
    omega
  unfold L
  omega

theorem differenceK (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    2*L m n + (m-2)*(5*m-7) = 2*K m + (m-2)*(2*n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hl := linearIdentity hm hn
  unfold K
  rw [show 2*(2+t)-3=2*t+1 by omega]
  rw [show 2+t-1=t+1 by omega,show 2+t-2=t by omega] at hl
  rw [show 2+t-2=t by omega,show 5*(2+t)-7=5*t+3 by omega]
  have h1 := twiceChoose (2*t+1)
  have h2 := twiceChoose (t+1)
  grind

theorem differenceC (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    2*L m n + (m-2)*(5*m-3) + 2 = 2*C m + (m-2)*(2*n) := by
  have h := differenceK hm hn
  unfold C
  rw [show 2*m-2 = 2*m-3+1 by omega,nextChoose]
  rw [show 5*m-3 = 5*m-7+4 by omega,Nat.mul_add]
  unfold K at h
  omega

theorem crossover (hm : 4 ≤ m) (hn : 2*m ≤ n) :
    (C m ≤ L m n ↔ pairStart m ≤ n) := by
  have h := differenceC (by omega) hn
  unfold pairStart
  constructor
  · intro hle
    apply Nat.le_of_not_gt
    intro hgt
    have := Nat.mul_le_mul_left (m-2) (show 2*n ≤ 5*m-3 by omega)
    omega
  intro hge
  have h' := Nat.mul_le_mul_left (m-2) (show (5*m-3)+1 ≤ 2*n by omega)
  rw [Nat.mul_succ] at h'
  omega

theorem baseGap (hm : 4 ≤ m) :
    2*m < pairStart m ∧ L m (pairStart m)+1 = C m + baseDegree m ∧
    (C m < L m (pairStart m) ↔ 5 ≤ m) := by
  have hn : 2*m < pairStart m := by unfold pairStart; omega
  have h := differenceC (m := m) (n := pairStart m) (by omega) (by omega)
  refine ⟨hn,?_⟩
  unfold baseDegree
  split
  · rw [show 2*pairStart m = (5*m-3)+2 by unfold pairStart;omega,Nat.mul_add] at h
    omega
  rw [show 2*pairStart m = (5*m-3)+1 by unfold pairStart;omega,Nat.mul_succ] at h
  omega

theorem linearStep (hm : 3 ≤ m) (hn : 2*m < n) : L m n = L m (n-1) + (m-2) := by
  have h := linearIdentity (m := m) (n := n) (by omega) (by omega)
  have h' := linearIdentity (m := m) (n := n-1) (by omega) (by omega)
  rw [Nat.mul_sub,Nat.mul_one] at h'
  have := Nat.mul_le_mul_left (m-2) (show 1 ≤ n by omega)
  omega

theorem matchingBranches (hm : 3 ≤ m) :
    (max (K m+1) (L m (2*m)) = if m ≤ 6 then L m (2*m) else K m+1) := by
  split
  · have h : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have h := differenceK (m := m) (n := 2*m) (by omega) (by omega)
  have := Nat.mul_le_mul_left (m-2) (show 2*(2*m) ≤ 5*m-7 by omega)
  omega

theorem antiRamsey_matching (n m : Nat) (hm : 2 ≤ m) (hn : 2*m ≤ n) :
    antiRamsey n (List.replicate m 2) = matchingValue n m := by
  change antiRamsey n (matching m) = _
  by_cases h : m = 2
  · subst m
    by_cases he : n = 4
    · subst n; exact twoEdgesFour
    simpa [matchingValue,he] using twoEdgesLarger (n := n) (by omega)
  have hm' : 3 ≤ m := by omega
  by_cases he : n = 2*m
  · subst n
    rw [matchingSpanning hm',matchingBranches hm']
    simp [matchingValue,h]
  rw [matchingNonspanning hm' (by omega)]
  simp [matchingValue,h,he]

end
end Papers.arxiv_2612_35802
