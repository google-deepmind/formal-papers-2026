module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortDuality

/-!
# Single-root attachments

The nonsink vertices index the off-root set S. Every edge leaving S goes to
the same root r. We set the potential at r to zero and never impose a height
at r. The four examples below use the order of the rows of the drawings in
the density paper, skipping r. The square uses clockwise order instead.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Attachments

open Sandpile.Duality

variable {V : Type} (G : Network V)

/-- Stability on the nonroots only. -/
def Stable (h : V → Int) : Prop := ∀ i, 0 ≤ h i ∧ h i ≤ G.capacity i

private theorem sum_sub (xs : List V) (f g : V → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem sum_le (xs : List V) {f g : V → Int} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_le_add (h x) ih

private theorem lap_sub (u v : V → Int) (i : V) :
    G.lap (fun x => u x - v x) i = G.lap u i - G.lap v i := by
  have h (j : V) : u i - v i - (u j - v j) = (u i - u j) - (v i - v j) := by omega
  simp only [Network.lap, h, Int.mul_sub, sum_sub]
  omega

/-- An explicit burn schedule. At the removal of i the remaining sites
include i itself. For the loopless examples this does not increase its degree. -/
def Burns (h : V → Int) (t : V → Nat) : Prop :=
  ∀ i, G.inside (fun j => decide (t i ≤ t j)) i ≤ h i

/-- Taking the first vertex removed from each set proves the cut test. -/
theorem recurrent_of_burns {h : V → Int} {t : V → Nat}
    (hs : Stable G h) (hb : Burns G h t) : G.Recurrent h := by
  refine ⟨hs, ?_⟩
  intro E he
  obtain ⟨x, hx⟩ := he
  let ts := (G.sites.filter E).map t
  have hx' : t x ∈ ts := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨G.cover x, hx⟩, rfl⟩
  have hn := List.ne_nil_of_mem hx'
  obtain ⟨i, hi, hmin⟩ := List.mem_map.mp (List.min_mem hn)
  refine ⟨i, (List.mem_filter.mp hi).2, Int.le_trans ?_ (hb i)⟩
  unfold Network.inside
  apply sum_le
  intro j
  by_cases hj : E j = true
  · have hj' : t j ∈ ts := List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨G.cover j, hj⟩, rfl⟩
    have hl : t i ≤ t j := hmin.symm ▸ List.min_le_of_mem hj'
    simp only [hj, hl, decide_true, ↓reduceIte, Int.le_refl]
  · have hf : E j = false := (Bool.not_eq_true _).mp hj
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split <;> omega

/-- The comparison lemma for integers pinned to zero at the root. The
complement of the burning charge passes the strict cut test, so the
comparison in `Duality` applies to the difference of the two potentials. -/
theorem burning_comparison {w v : V → Int} (hs : Stable G (G.lap w))
    (hv : G.Recurrent (G.lap v)) :
    (∀ i, w i ≤ v i) ∧ total G.sites (G.lap w) ≤ total G.sites (G.lap v) := by
  have hsup : G.Superstable (G.reflect (G.lap v)) := by
    rw [G.superstable_iff_recurrent_reflect, G.reflect_reflect]
    exact hv
  have hle (i : V) : w i ≤ v i := by
    have hh := G.comparison hsup (fun x => w x - v x) (by
      intro x
      rw [lap_sub]
      unfold Network.reflect
      have := (hs x).2
      omega) i
    omega
  refine ⟨hle, ?_⟩
  rw [G.total_lap, G.total_lap]
  exact sum_le _ (fun i => Int.mul_le_mul_of_nonneg_left (hle i) (Int.natCast_nonneg _))

/-- Once both height vectors pass the test, even their pinned scripts agree. -/
theorem burning_unique {w v : V → Int}
    (hw : G.Recurrent (G.lap w)) (hv : G.Recurrent (G.lap v)) : w = v := by
  funext i
  exact Int.le_antisymm ((burning_comparison G hw.1 hv).1 i)
    ((burning_comparison G hv.1 hw).1 i)

/-- The pinned script at each nonroot is root count minus local count. -/
def pinned (r : Nat) (u : V → Nat) (i : V) : Int := (r : Int) - u i

/-- Off-root conservation. No site in S receives an initial grain. -/
theorem lap_pinned (r : Nat) (u : V → Nat) (i : V) :
    G.lap (pinned r u) i = (G.exits i : Int) * ((r : Int) - u i) +
      total G.sites (fun j => G.bonds i j * ((u j : Int) - u i)) := by
  have h (j : V) : pinned r u i - pinned r u j = (u j : Int) - u i := by
    unfold pinned
    omega
  unfold Network.lap
  simp only [h]
  rfl

/-- Edges with both endpoints off root. The off-root degrees count each twice. -/
def internalEdges : Int :=
  total G.sites (fun i => total G.sites (fun j => (G.bonds i j : Int))) / 2

/-- Coordinate lookup in each displayed row of the attachment table. -/
def vector {A : Type} (x : Array A) : Fin x.size → A :=
  fun i => x[i]

/-- Construct a simple undirected finite network on `Fin n` from root exit degrees and a
list of internal edges. -/
def simple {n : Nat} (exits : Fin n → Nat) (edges : List (Fin n × Fin n))
    (h : (List.finRange n).Nodup) : Network (Fin n) where
  sites := List.finRange n
  nodup := h
  cover := List.mem_finRange
  exits := exits
  bonds i j := if edges.contains (i,j) || edges.contains (j,i) then 1 else 0
  symm i j := by rw [Bool.or_comm]

/-- Bare square. Order a, b, c. Edges to the root meet a and c. -/
def square : Network (Fin 3) :=
  simple (vector #[1,0,1]) [(0,1),(1,2)] (by decide)

/-- The same square with one leaf appended to b. -/
def leafSquare : Network (Fin 4) :=
  simple (vector #[1,0,1,0]) [(0,1),(1,2),(1,3)] (by decide)

/-- Corner root a. The off-root order is b, c, d, e, f, g, h. -/
def corner : Network (Fin 7) :=
  simple (vector #[1,0,0,1,0,0,0])
    [(0,1),(1,2),(3,4),(4,5),(5,6),(0,4),(1,5),(2,6)] (by decide)

/-- Interior root b. The off-root order is a, c, d, e, f, g, h. -/
def interior : Network (Fin 7) :=
  simple (vector #[1,1,0,0,1,0,0])
    [(1,2),(3,4),(4,5),(5,6),(0,3),(1,5),(2,6)] (by decide)

/-- The nonroot edge counts and total capacities in the paper. -/
theorem attachment_counts :
    (internalEdges square = 2 ∧ total square.sites square.capacity = 3) ∧
    (internalEdges leafSquare = 3 ∧ total leafSquare.sites leafSquare.capacity = 4) ∧
    (internalEdges corner = 8 ∧ total corner.sites corner.capacity = 11) ∧
    (internalEdges interior = 7 ∧ total interior.sites interior.capacity = 10) := by
  decide

/-- The degrees at the root within the four attachments. -/
theorem attachment_exits :
    total square.sites (fun i => (square.exits i : Int)) = 2 ∧
    total leafSquare.sites (fun i => (leafSquare.exits i : Int)) = 2 ∧
    total corner.sites (fun i => (corner.exits i : Int)) = 2 ∧
    total interior.sites (fun i => (interior.exits i : Int)) = 3 := by
  decide

private theorem certificate (v h : V → Int) (t : V → Nat)
    (he : ∀ i, G.lap v i = h i)
    (hs : ∀ i, 0 ≤ h i ∧ h i ≤ G.capacity i)
    (hb : ∀ i, G.inside (fun j => decide (t i ≤ t j)) i ≤ h i) :
    G.lap v = h ∧ G.Recurrent (G.lap v) := by
  rw [funext he]
  exact ⟨rfl, recurrent_of_burns G hs hb⟩

/-- Bare square. Burn order a, c, b. -/
theorem square_certificate :
    square.lap (vector #[1,1,1]) = vector #[1,0,1] ∧
    square.Recurrent (square.lap (vector #[1,1,1])) := by
  apply certificate _ _ _ (vector #[1,3,2]) <;> decide

/-- Leaf at b. Burn order a, b, c, leaf. -/
theorem leaf_square_certificate :
    leafSquare.lap (vector #[2,3,2,3]) = vector #[1,2,1,0] ∧
    leafSquare.Recurrent (leafSquare.lap (vector #[2,3,2,3])) := by
  apply certificate _ _ _ (vector #[1,2,3,4]) <;> decide

/-- Ladder with root a. Burn order b, c, d, e, f, g, h. -/
theorem corner_certificate :
    corner.lap (vector #[6,9,10,4,7,9,10]) = vector #[2,2,1,1,2,1,1] ∧
    corner.Recurrent (corner.lap (vector #[6,9,10,4,7,9,10])) := by
  apply certificate _ _ _ (vector #[1,2,3,4,5,6,7]) <;> decide

/-- Ladder with root b. Burn order a, e, f, g, c, d, h. -/
theorem interior_certificate :
    interior.lap (vector #[2,3,4,3,3,4,4]) = vector #[1,1,1,1,2,2,0] ∧
    interior.Recurrent (interior.lap (vector #[2,3,4,3,3,4,4])) := by
  apply certificate _ _ _ (vector #[1,5,6,2,3,4,7]) <;> decide

private theorem sum_zero (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (0 : Int) + total xs (fun _ => 0) = 0
    omega

variable [DecidableEq V]

/-- Add one toppling at the chosen nonroot. -/
def bump (u : V → Nat) (k i : V) : Nat := if i = k then u i + 1 else u i

/-- Legal moves restricted to the attachment. Root topplings may be supplied
by the exterior at any time. Every nonroot starts empty, has no external
neighbours besides the root, and may topple only at or above its degree. -/
inductive History (G : Network V) : Nat → (V → Nat) → Prop
  | start : History G 0 (fun _ => 0)
  | root {r u} (prev : History G r u) : History G (r + 1) u
  | site {r u} (prev : History G r u) (k : V)
      (legal : G.capacity k < G.lap (pinned r u) k) : History G r (bump u k)

private theorem sum_one (xs : List V) (hn : xs.Nodup) (k : V) (w : V → Int) :
    total xs (fun j => if k = j then w j else 0) = if k ∈ xs then w k else 0 := by
  induction xs with
  | nil => simp only [total, List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
  | cons x xs ih =>
    obtain ⟨hx, htail⟩ := List.nodup_cons.mp hn
    change (if k = x then w x else 0) + total xs (fun j => if k = j then w j else 0) = _
    rw [ih htail]
    simp only [List.mem_cons]
    by_cases h : k = x
    · subst k
      simp only [hx, true_or, ↓reduceIte, Int.add_zero]
    · simp only [h, false_or, ↓reduceIte, Int.zero_add]

private theorem lap_bump (r : Nat) (u : V → Nat) (k i : V) :
    G.lap (pinned r (bump u k)) i =
      G.lap (pinned r u) i -
        (if i = k then G.capacity i + 1 else 0) + G.bonds i k := by
  let e := fun j => if k = j then (1 : Int) else 0
  have he : pinned r (bump u k) = fun j => pinned r u j - e j := by
    funext j
    by_cases hj : k = j
    · subst j
      simp only [pinned, bump, e, ↓reduceIte, Int.natCast_add, Int.natCast_one]
      omega
    · simp only [pinned, bump, e, hj, Ne.symm hj, ↓reduceIte, Int.sub_zero]
  have hw (j) : (G.bonds i j : Int) * e j = if k = j then (G.bonds i j : Int) else 0 := by
    unfold e
    split <;> simp only [Int.mul_one, Int.mul_zero]
  have hl : G.lap e i =
      (if i = k then G.capacity i + 1 else 0) - G.bonds i k := by
    unfold Network.lap
    simp only [Int.mul_sub, hw, sum_sub]
    rw [sum_one G.sites G.nodup k (fun j => (G.bonds i j : Int))]
    by_cases hi : i = k
    · subst i
      simp only [e, G.cover, ↓reduceIte, Int.mul_one, Network.capacity]
      omega
    · simp only [e, G.cover, hi, Ne.symm hi, ↓reduceIte, Int.mul_zero, sum_zero]
      omega
  rw [he, lap_sub, hl]
  omega

omit [DecidableEq V] in
private theorem lap_root (r : Nat) (u : V → Nat) (i : V) :
    G.lap (pinned (r + 1) u) i = G.lap (pinned r u) i + G.exits i := by
  rw [lap_pinned, lap_pinned, Int.natCast_add, Int.natCast_one, Int.mul_sub,
    Int.mul_add, Int.mul_one, Int.mul_sub]
  omega

private theorem inside_remove (E : V → Bool) {k : V} (hk : E k = true) (i : V) :
    G.inside (fun j => decide (k ≠ j) && E j) i = G.inside E i - G.bonds i k := by
  have he (j) : (if decide (k ≠ j) && E j then (G.bonds i j : Int) else 0) =
      (if E j then (G.bonds i j : Int) else 0) - (if k = j then (G.bonds i j : Int) else 0) := by
    by_cases hj : k = j
    · subst j
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and,
        Bool.false_eq_true, hk, ↓reduceIte, Int.sub_self]
    · simp only [hj, ↓reduceIte, Int.sub_zero, decide_eq_true (show k ≠ j from hj), Bool.true_and]
  unfold Network.inside
  simp only [he, sum_sub]
  rw [sum_one G.sites G.nodup k (fun j => (G.bonds i j : Int))]
  simp only [G.cover, ↓reduceIte]

/-- Every nonempty set of already toppled nonroots contains a site meeting
the burning inequality. The induction discards the most recent toppling at k
and restores its contribution to the witness for the smaller set. -/
theorem burn_fired (loopless : ∀ i, G.bonds i i = 0) {r : Nat} {u : V → Nat}
    (p : History G r u) (E : V → Bool) (hne : ∃ i, E i = true)
    (fired : ∀ i, E i = true → 0 < u i) :
    ∃ i, E i = true ∧ G.inside E i ≤ G.lap (pinned r u) i := by
  induction p generalizing E with
  | start =>
    obtain ⟨i, hi⟩ := hne
    exact False.elim ((Nat.lt_irrefl 0) (fired i hi))
  | root prev ih =>
    obtain ⟨i, hi, hle⟩ := ih E hne fired
    refine ⟨i, hi, ?_⟩
    rw [lap_root]
    omega
  | @site r u prev k legal ih =>
    let F := fun j => decide (k ≠ j) && E j
    by_cases hF : ∃ i, F i = true
    · have ff (j) (hj : F j = true) : 0 < u j := by
        obtain ⟨hne', hj'⟩ := Bool.and_eq_true_iff.mp hj
        have hne'' : k ≠ j := of_decide_eq_true hne'
        have hh := fired j hj'
        simpa only [bump, Ne.symm hne'', ↓reduceIte] using hh
      obtain ⟨i, hi, hle⟩ := ih F hF ff
      obtain ⟨hne', hi'⟩ := Bool.and_eq_true_iff.mp hi
      have hne'' : k ≠ i := of_decide_eq_true hne'
      refine ⟨i, hi', ?_⟩
      rw [lap_bump]
      simp only [Ne.symm hne'', ↓reduceIte]
      by_cases hk : E k = true
      · have he : G.inside F i = G.inside E i - G.bonds i k := inside_remove G E hk i
        omega
      · have he : F = E := by
          funext j
          by_cases hj : k = j
          · subst j
            simp only [F, hk, Bool.and_false]
          · simp only [F, decide_eq_true (show k ≠ j from hj), Bool.true_and]
        rw [he] at hle
        omega
    · have he (i) (hi : E i = true) : k = i := by
        by_cases h : k = i
        · exact h
        · exact False.elim (hF ⟨i, Bool.and_eq_true_iff.mpr ⟨decide_eq_true h, hi⟩⟩)
      obtain ⟨i, hi⟩ := hne
      have hk : E k = true := (he i hi).symm ▸ hi
      have hz : G.inside E k = 0 := by
        have hw : (fun j => if E j then (G.bonds k j : Int) else 0) = fun _ => 0 := by
          funext j
          split
          · rename_i hj
            rw [← he j hj, loopless, Int.natCast_zero]
          · rfl
        unfold Network.inside
        rw [hw]
        exact sum_zero _
      refine ⟨k, hk, ?_⟩
      rw [lap_bump, hz]
      simp only [↓reduceIte]
      omega

/-- The nonroots all toppled in a legal history and then stabilized. -/
theorem recurrent_of_fired (loopless : ∀ i, G.bonds i i = 0) {r : Nat} {u : V → Nat}
    (p : History G r u) (hs : Stable G (G.lap (pinned r u))) (all : ∀ i, 0 < u i) :
    G.Recurrent (G.lap (pinned r u)) :=
  ⟨hs, fun E hne => burn_fired G loopless p E hne (fun i _ => all i)⟩

private theorem gains {v h : V → Int} (cert : G.lap v = h ∧ G.Recurrent (G.lap v))
    (loopless : ∀ i, G.bonds i i = 0) (d e : Int)
    (deficit : total G.sites G.capacity - total G.sites h = d)
    (excess : total G.sites h - internalEdges G = e)
    (r : Nat) (u : V → Nat) (hs : Stable G (G.lap (pinned r u))) :
    d ≤ total G.sites G.capacity - total G.sites (G.lap (pinned r u)) ∧
    (History G r u → (∀ i, 0 < u i) →
      pinned r u = v ∧ G.lap (pinned r u) = h ∧
      total G.sites (G.lap (pinned r u)) - internalEdges G = e) := by
  constructor
  · have hh := (burning_comparison G hs cert.2).2
    rw [cert.1] at hh
    omega
  · intro p all
    have he := burning_unique G (recurrent_of_fired G loopless p hs all) cert.2
    exact ⟨he, he ▸ cert.1, by rw [he, cert.1, excess]⟩

/-- The bare square loses at least one unit of capacity. Its final excess is zero. -/
theorem square_gains (r : Nat) (u : Fin 3 → Nat)
    (hs : Stable square (square.lap (pinned r u))) :
    1 ≤ total square.sites square.capacity - total square.sites (square.lap (pinned r u)) ∧
    (History square r u → (∀ i, 0 < u i) →
      pinned r u = vector #[1,1,1] ∧
      square.lap (pinned r u) = vector #[1,0,1] ∧
      total square.sites (square.lap (pinned r u)) - internalEdges square = 0) :=
  gains square square_certificate (by decide) 1 0 (by decide) (by decide) r u hs

/-- The leaf square has excess one and fills its capacity when fully toppled. -/
theorem leaf_square_gains (r : Nat) (u : Fin 4 → Nat)
    (hs : Stable leafSquare (leafSquare.lap (pinned r u))) :
    0 ≤ total leafSquare.sites leafSquare.capacity -
      total leafSquare.sites (leafSquare.lap (pinned r u)) ∧
    (History leafSquare r u → (∀ i, 0 < u i) →
      pinned r u = vector #[2,3,2,3] ∧
      leafSquare.lap (pinned r u) = vector #[1,2,1,0] ∧
      total leafSquare.sites (leafSquare.lap (pinned r u)) - internalEdges leafSquare = 1) :=
  gains leafSquare leaf_square_certificate (by decide) 0 1 (by decide) (by decide) r u hs

/-- The corner-root ladder loses at least one unit. Full toppling gives excess two. -/
theorem corner_gains (r : Nat) (u : Fin 7 → Nat)
    (hs : Stable corner (corner.lap (pinned r u))) :
    1 ≤ total corner.sites corner.capacity - total corner.sites (corner.lap (pinned r u)) ∧
    (History corner r u → (∀ i, 0 < u i) →
      pinned r u = vector #[6,9,10,4,7,9,10] ∧
      corner.lap (pinned r u) = vector #[2,2,1,1,2,1,1] ∧
      total corner.sites (corner.lap (pinned r u)) - internalEdges corner = 2) :=
  gains corner corner_certificate (by decide) 1 2 (by decide) (by decide) r u hs

/-- The interior-root ladder loses at least two units. Full toppling gives excess one. -/
theorem interior_gains (r : Nat) (u : Fin 7 → Nat)
    (hs : Stable interior (interior.lap (pinned r u))) :
    2 ≤ total interior.sites interior.capacity - total interior.sites (interior.lap (pinned r u)) ∧
    (History interior r u → (∀ i, 0 < u i) →
      pinned r u = vector #[2,3,4,3,3,4,4] ∧
      interior.lap (pinned r u) = vector #[1,1,1,1,2,2,0] ∧
      total interior.sites (interior.lap (pinned r u)) - internalEdges interior = 1) :=
  gains interior interior_certificate (by decide) 2 1 (by decide) (by decide) r u hs

/-- Take the prefix just before the last root toppling. It has one fewer
root move, and its nonroot counts are componentwise bounded by the final
counts. Under stability and full toppling every one of these inequalities
is strict. In particular every nonroot topples after the last root move. -/
theorem root_before_last_nonroots (loopless : ∀ i, G.bonds i i = 0)
    {r : Nat} {u v : V → Nat} (pre : History G r v) (sub : ∀ i, v i ≤ u i)
    (all : ∀ i, 0 < u i) (hs : Stable G (G.lap (pinned (r + 1) u))) :
    ∀ i, v i < u i := by
  intro x
  by_cases hx : v x = u x
  · let E := fun i => decide (v i = u i)
    have fired (j) (hj : E j = true) : 0 < v j := by
      rw [show v j = u j from of_decide_eq_true hj]
      exact all j
    obtain ⟨i, hi, hburn⟩ := burn_fired G loopless pre E ⟨x, decide_eq_true hx⟩ fired
    have hei : v i = u i := of_decide_eq_true hi
    let a := fun j => (G.bonds i j : Int)
    let f := fun (y : V → Nat) j => a j * ((y j : Int) - y i)
    have hloc (j) : a j - (f u j - f v j) ≤ if E j then a j else 0 := by
      unfold f
      split
      · rename_i hj
        have hej : v j = u j := of_decide_eq_true hj
        rw [hei, hej]
        omega
      · rename_i hj
        have hne : v j ≠ u j := fun he => hj (decide_eq_true he)
        have hsub := sub j
        have hh := Int.mul_le_mul_of_nonneg_left
          (show 1 ≤ ((u j : Int) - u i) - ((v j : Int) - v i) by omega)
          (show 0 ≤ a j from Int.natCast_nonneg _)
        rw [Int.mul_one, Int.mul_sub] at hh
        omega
    have hsum : total G.sites a - (total G.sites (f u) - total G.sites (f v)) ≤
        G.inside E i := by
      rw [← sum_sub, ← sum_sub]
      exact sum_le _ hloc
    have hub := (hs i).2
    rw [lap_pinned] at hub hburn
    have hr : (G.exits i : Int) * (((r + 1 : Nat) : Int) - u i) =
        (G.exits i : Int) * ((r : Int) - v i) + G.exits i := by
      rw [hei, Int.natCast_add, Int.natCast_one, Int.mul_sub, Int.mul_add,
        Int.mul_one, Int.mul_sub]
      omega
    rw [hr] at hub
    change (G.exits i : Int) * ((r : Int) - v i) + G.exits i + total G.sites (f u) ≤
      G.exits i + total G.sites a - 1 at hub
    change G.inside E i ≤ (G.exits i : Int) * ((r : Int) - v i) + total G.sites (f v) at hburn
    omega
  · have := sub x
    omega

end Sandpile.Attachments

end

end Papers.sandpile_density
