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

public import Papers.arxiv_2612_35802.Counting

@[expose] public section

namespace Papers.arxiv_2612_35802
open Classical
noncomputable section
variable {n m : Nat}

variable {F : List Nat} {S : VSet n} {a b : Nat}
/-- Count the entries of the vertex list that belong to S. -/
def hits (S : VSet n) (p : WalkList n) := (p.filter fun x => decide (S x)).length
/-- Indicator for the occurrence of color zero. -/
def mark (l : List Nat) := if 0 ∈ l then 1 else 0
/-- Color sequence of the path under the clique construction. -/
def pathPaint (S : VSet n) (p : WalkList n) := (pathEdges p).map (cliqueColor S)

theorem hitsBound {p : WalkList n} (h : p.Nodup) (S : VSet n) : hits S p ≤ card S := by
  exact lenSubset (List.Nodup.sublist List.filter_sublist h)
    (r := vertices S) fun _ hx => vertexMem.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)

theorem hitsAppend (S : VSet n) (p q : WalkList n) :
    hits S (p++q) = hits S p + hits S q := by simp [hits]

theorem hitsSplit (S : VSet n) (p : WalkList n) :
    hits S p + hits (outside S) p = p.length := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    unfold hits outside at *
    by_cases hx : S x <;> simp [hx] at * <;> omega

theorem markAdd {l r : List Nat} (h : (l++r).Nodup) :
    mark (l++r) = mark l + mark r := by
  have hd := (List.nodup_append.mp h).2.2
  simp only [mark,List.mem_append]
  grind

theorem markAtMost (l : List Nat) : mark l ≤ 1 := by unfold mark;split <;> omega

theorem paintEdge {x y : Fin n} {p : WalkList n} (hne : x ≠ y)
    (h : ¬ S x ∨ ¬ S y) :
    pathPaint S (x::y::p) = 0 :: pathPaint S (y::p) := by
  obtain ⟨e,he⟩ := pairExists hne
  have hxy := pairVertices (e := e) (x := x) (y := y) (by simp [he])
  have h0 : ¬ endsIn S e := by unfold endsIn;grind
  unfold pathPaint
  rw [pathEdges,he]
  simp [cliqueColor,h0]

theorem paintedPath (S : VSet n) (p : WalkList n) (hl : 2 ≤ p.length)
    (hp : p.Nodup) (hr : (pathPaint S p).Nodup) :
    hits (outside S) p ≤ mark (pathPaint S p) +
      (if p.length = 2 ∧ ¬ S (p.head (by intro h; simp [h] at hl)) ∧
        ¬ S (p.getLast (by intro h; simp [h] at hl)) then 1 else 0) := by
  induction p with
  | nil => simp at hl
  | cons x p ih =>
    cases p with
    | nil => simp at hl
    | cons y p =>
      have hn : x ≠ y := by simp at hp;grind
      cases p with
      | nil =>
        by_cases h : ¬ S x ∨ ¬ S y
        · have h0 := paintEdge (p := []) hn h
          by_cases hx : S x <;> by_cases hy : S y <;>
            simp [hits,outside,mark,h0,hx,hy] <;> grind
        simp only [not_or,not_not] at h
        simp [hits,outside,h.1,h.2]
      | cons z p =>
        have he : pathPaint S (x::y::z::p) =
            (edgeBetween x y).map (cliqueColor S) ++ pathPaint S (y::z::p) := by
          unfold pathPaint
          rw [pathEdges,List.map_append]
        have hr' := hr
        rw [he,List.nodup_append] at hr'
        have ht := ih (by simp) (List.nodup_cons.mp hp).2 hr'.2.1
        have hz : y ≠ z := by simp at hp;grind
        by_cases h : ¬ S x ∨ ¬ S y
        · have h0 := paintEdge (p := z::p) hn h
          rw [h0,List.nodup_cons] at hr
          have hy : S y := by
            apply Classical.byContradiction
            intro hy
            apply hr.1
            rw [paintEdge hz (Or.inl hy)]
            simp
          simp [hy,mark,hr.1] at ht
          rw [h0]
          unfold hits at *
          by_cases hx : S x <;> simp [mark,outside,hx,hy] at * <;> omega
        · simp only [not_or,not_not] at h
          simp [h.2] at ht
          have hm : mark (pathPaint S (y::z::p)) ≤ mark (pathPaint S (x::y::z::p)) := by
            rw [he];unfold mark;simp only [List.mem_append];grind
          have hs : hits (outside S) (x::y::z::p) = hits (outside S) (y::z::p) := by
            simp [hits,outside,h.1]
          omega

theorem paintBound (S : VSet n) (p : WalkList n) (k : Nat) (hk : k = 2 ∨ k = 3)
    (hl : k ≤ p.length) (hp : p.Nodup) (hr : (pathPaint S p).Nodup) :
    hits (outside S) p ≤ (4-k)*mark (pathPaint S p) := by
  have h := paintedPath S p (by omega) hp hr
  split at h
  · rename_i hh
    have hl' := hh.1
    match p with
    | [] | [_] => simp at hl'
    | x::y::p =>
      have hn : x ≠ y := by simp at hp;grind
      have hx : ¬ S x := hh.2.1
      rw [paintEdge hn (Or.inl hx)] at h ⊢
      simp [mark] at h ⊢
      omega
  rcases hk with rfl|rfl <;> omega

theorem cliqueOutside (S : VSet n) (ps : List (WalkList n)) (k : Nat) (hk : k = 2 ∨ k = 3)
    (hl : ∀ p ∈ ps, k ≤ p.length) (hp : ps.flatten.Nodup)
    (hr : ((ps.flatMap pathEdges).map (cliqueColor S)).Nodup) :
    hits (outside S) ps.flatten ≤ (4-k)*mark ((ps.flatMap pathEdges).map (cliqueColor S)) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append] at hp
    rw [List.flatMap_cons,List.map_append] at hr
    have h' := List.nodup_append.mp hr
    rw [List.flatten_cons,hitsAppend,List.flatMap_cons,List.map_append,markAdd hr,Nat.mul_add]
    exact Nat.add_le_add (paintBound S p k hk (hl p (by simp)) hp.1 h'.1)
      (ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) hp.2.1 h'.2.1)

theorem cliqueAvoid (S : VSet n) (k : Nat) (hk : k = 2 ∨ k = 3)
    (hl : ∀ j ∈ F, k ≤ j) (hs : card S + (4-k) < F.sum) : avoids (cliqueColor S) F := by
  rintro ⟨ps,⟨he,hp⟩,hr⟩
  have hf : ps.flatten.length = F.sum := by rw [List.length_flatten,he]
  have h := cliqueOutside S ps k hk (fun p h => hl _ (by rw [← he]; exact List.mem_map_of_mem h)) hp hr
  have hb := Nat.le_trans h (Nat.mul_le_mul_left _ (markAtMost _))
  rw [Nat.mul_one] at hb
  have := hitsSplit S ps.flatten
  have := hitsBound hp S
  omega

theorem matchingHits (S : VSet n) (ps : List (WalkList n))
    (hl : ∀ p ∈ ps, p.length = 2) (hp : ps.flatten.Nodup)
    (hr : ((ps.flatMap pathEdges).map (linearColor S)).Nodup) :
    ps.length ≤ hits S ps.flatten + mark ((ps.flatMap pathEdges).map (linearColor S)) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append] at hp
    rw [List.flatMap_cons,List.map_append] at hr
    have ht := ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) hp.2.1 (List.nodup_append.mp hr).2.1
    have hh : 1 ≤ hits S p + mark ((pathEdges p).map (linearColor S)) := by
      have hl' := hl p (by simp)
      match p with
      | [] | [_] | _::_::_::_ => simp at hl'
      | [x,y] =>
        have hn : x ≠ y := by simpa using hp.1
        obtain ⟨e,he⟩ := pairExists hn
        have hv := pairVertices (e := e) (x := x) (y := y) (by simp [he])
        by_cases hx : S x
        · simp [hits,hx]; omega
        by_cases hy : S y
        · simp [hits,hx,hy]
        have hn' : ¬ meets S e := by unfold meets;grind
        simp [pathEdges,he,mark,linearColor,hn']
    rw [List.length_cons,List.flatten_cons,hitsAppend,List.flatMap_cons,List.map_append,markAdd hr]
    omega

theorem matchingAvoid (hs : card S + 2 ≤ m) : avoids (linearColor S) (matching m) := by
  rintro ⟨ps,⟨hl,hd⟩,hc⟩
  have ht : ps.length = m := by simpa [matching] using congrArg List.length hl
  have h := matchingHits S ps (by
    intro p hp
    have hp' : p.length ∈ matching m := by rw [← hl];exact List.mem_map_of_mem hp
    simpa [matching,show m ≠ 0 by omega] using hp') hd hc
  have := hitsBound hd S
  have := markAtMost ((ps.flatMap pathEdges).map (linearColor S))
  omega

-- Lemmas 2.1 and 2.2 include odd components and single paths.
theorem cliqueKConstruction (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 2 ≤ k) (hS : card S = 2*m-3) :
    UsesColors (cliqueColor S) = K m ∧ avoids (cliqueColor S) F := by
  exact ⟨by rw [cliquePalette (by omega),hS];rfl,cliqueAvoid S 2 (.inl rfl) hf (by omega)⟩

theorem cliqueKLower (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 2 ≤ k) : K m ≤ antiRamsey n F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (2*m-3) (by omega)
  obtain ⟨he,hf'⟩ := cliqueKConstruction hm hn hs hf hS
  exact he ▸ arWitness hf'

theorem cliqueCConstruction (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 3 ≤ k) (hS : card S = 2*m-2) :
    UsesColors (cliqueColor S) = C m ∧ avoids (cliqueColor S) F := by
  exact ⟨by rw [cliquePalette (by omega),hS];rfl,cliqueAvoid S 3 (.inr rfl) hf (by omega)⟩

theorem cliqueCLower (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : ∀ k ∈ F, 3 ≤ k) : C m ≤ antiRamsey n F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (2*m-2) (by omega)
  obtain ⟨he,hf'⟩ := cliqueCConstruction hm hn hs hf hS
  exact he ▸ arWitness hf'

-- Lemma 2.3 and Corollary 2.4.
theorem linearConstruction (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : allEven F) (hS : card S = m-2) :
    UsesColors (linearColor S) = L m n ∧ avoids (linearColor S) F := by
  exact ⟨linearPalette hm hn hS,fun h =>
    matchingAvoid (S := S) (m := m) (by omega) (rainbowContain (sandwich hf hs).1 h)⟩

theorem linearLower (hm : 3 ≤ m) (hn : 2*m ≤ n) (hs : F.sum = 2*m)
    (hf : allEven F) : L m n ≤ antiRamsey n F := by
  obtain ⟨S,hS⟩ := getSet (n := n) (m-2) (by omega)
  obtain ⟨he,hf'⟩ := linearConstruction hm hn hs hf hS
  exact he ▸ arWitness hf'

theorem pairLower (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a+b = m) (hn : 2*m ≤ n) :
    max (C m) (L m n) ≤ antiRamsey n (pair a b) := by
  have ho : (pair a b).sum = 2*m := by simp [pair]; omega
  apply Nat.max_le.mpr
  constructor
  · exact cliqueCLower (by omega) hn ho (by simp [pair];omega)
  exact linearLower (by omega) hn ho (by simp [allEven,pair];omega)


end
end Papers.arxiv_2612_35802
