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

public import Std

/-!
Finite sandpile duality on a drained multigraph.

The nonsink vertices are enumerated once. Multiple edges are counted with
multiplicity. A cut includes all edges from the set to the sink. Configurations
and firing scripts have integer coordinates throughout, including in the
maximal-level argument, where the unit gap is essential.

This file proves the finite representative theory from Section 1 of
`duality/README.md`. It does not use a determinant formula, a theorem about
Markov chains, or any of the probabilistic inputs in Section 3.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Duality

variable {V : Type}

/-- Sum a function over the entries of a list, with multiplicity. -/
def total (xs : List V) (f : V → Int) : Int := (xs.map f).sum

private theorem total_add (xs : List V) (f g : V → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_sub (xs : List V) (f g : V → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_mul (xs : List V) (k : Int) (f : V → Int) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp only [total, List.map_nil, List.sum_nil, Int.mul_zero]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]

private theorem total_zero (xs : List V) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.zero_add] at ih ⊢
    exact ih

private theorem total_le (xs : List V) {f g : V → Int} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_le_add (h x) ih

private theorem total_lt (xs : List V) {f g : V → Int} (h : ∀ x, f x ≤ g x)
    {i : V} (hi : i ∈ xs) (hlt : f i < g i) : total xs f < total xs g := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hi with rfl | hin
    · exact Int.add_lt_add_of_lt_of_le hlt (total_le xs h)
    · exact Int.add_lt_add_of_le_of_lt (h x) (ih hin)

private theorem total_swap (xs ys : List V) (f : V → V → Int) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun a => total ys (f a)) =
      total ys (fun b => f x b + total xs (fun a => f a b))
    rw [total_add, ih]

private theorem minimize {A : Type} (P : A → Prop) (cost : A → Nat)
    (x : A) (hx : P x) : ∃ b, P b ∧ ∀ y, P y → cost b ≤ cost y := by
  suffices ∀ n : Nat, ∀ t, P t → cost t = n → ∃ b, P b ∧ ∀ y, P y → cost b ≤ cost y from
    this (cost x) x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht hn
    by_cases h : ∃ y, P y ∧ cost y < n
    · obtain ⟨y, hy, hlt⟩ := h
      exact ih (cost y) hlt y hy rfl
    · refine ⟨t, ht, fun y hy => ?_⟩
      have hh : ¬ cost y < n := fun hlt => h ⟨y, hy, hlt⟩
      omega

/-- An undirected finite multigraph with a distinguished exterior sink.
The list enumerates the nonsink vertices. -/
structure Network (V : Type) where
  /-- Explicit duplicate-free list of all nonsink vertices. -/
  sites : List V
  nodup : sites.Nodup
  cover : ∀ i, i ∈ sites
  /-- Number of edges connecting each nonsink vertex to the exterior sink. -/
  exits : V → Nat
  /-- Multiplicity of undirected internal edges between two nonsink vertices. -/
  bonds : V → V → Nat
  symm : ∀ i j, bonds i j = bonds j i

namespace Network

variable (G : Network V)

/-- The reduced graph Laplacian, with sign chosen to have positive diagonal. -/
def lap (u : V → Int) (i : V) : Int :=
  G.exits i * u i + total G.sites (fun j => G.bonds i j * (u i - u j))

/-- Number of edges from a site in the set to the complement, including the sink. -/
def cut (E : V → Bool) (i : V) : Int :=
  G.exits i + total G.sites (fun j => if E j then 0 else (G.bonds i j : Int))

/-- Every nonempty subset of nonsink vertices has an outgoing edge. -/
def Drained : Prop :=
  ∀ E : V → Bool, (∃ i, E i = true) → ∃ i, E i = true ∧ 0 < G.cut E i

/-- The nonnegative configurations satisfying the strict cut test (2). -/
def Superstable (s : V → Int) : Prop :=
  (∀ i, 0 ≤ s i) ∧
  ∀ E : V → Bool, (∃ i, E i = true) → ∃ i, E i = true ∧ s i < G.cut E i

/-- Two charges differ by an integral firing script exactly when their classes agree. -/
def SameClass (a b : V → Int) : Prop :=
  ∃ u, ∀ i, a i - b i = G.lap u i

private theorem upper_bound (G : Network V) (f : V → Int) :
    ∃ M : Int, 0 ≤ M ∧ ∀ i, f i ≤ M := by
  let xs := 0 :: G.sites.map f
  have hn : xs ≠ [] := List.cons_ne_nil _ _
  refine ⟨xs.max hn, List.le_max_of_mem (List.mem_cons_self ..), fun i => ?_⟩
  exact List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, G.cover i, rfl⟩))

private theorem lap_zero (i : V) : G.lap (fun _ => 0) i = 0 := by
  simp only [lap, Int.sub_zero, Int.mul_zero, total_zero, Int.zero_add]

private theorem lap_add (u v : V → Int) (i : V) :
    G.lap (fun x => u x + v x) i = G.lap u i + G.lap v i := by
  have h (j : V) : u i + v i - (u j + v j) = (u i - u j) + (v i - v j) := by omega
  simp only [lap, h, Int.mul_add, total_add]
  omega

private theorem lap_sub (u v : V → Int) (i : V) :
    G.lap (fun x => u x - v x) i = G.lap u i - G.lap v i := by
  have h (j : V) : u i - v i - (u j - v j) = (u i - u j) - (v i - v j) := by omega
  simp only [lap, h, Int.mul_sub, total_sub]
  omega

private theorem lap_mul (k : Int) (u : V → Int) (i : V) :
    G.lap (fun x => k * u x) i = k * G.lap u i := by
  unfold lap
  rw [Int.mul_add, ← total_mul]
  simp only [← Int.mul_sub, Int.mul_left_comm (G.exits i : Int) k,
    Int.mul_left_comm (G.bonds i _ : Int) k]

/-- Comparison with an integral potential. A positive maximum costs at least
one unit of charge on each edge leaving its entire level set. -/
theorem comparison {s : V → Int} (hs : G.Superstable s)
    (u : V → Int) (h : ∀ i, G.lap u i ≤ s i) : ∀ i, u i ≤ 0 := by
  intro x
  let xs := G.sites.map u
  have hx : u x ∈ xs := List.mem_map.mpr ⟨x, G.cover x, rfl⟩
  have hn : xs ≠ [] := List.ne_nil_of_mem hx
  let M := xs.max hn
  have hub (i : V) : u i ≤ M := List.le_max_of_mem
    (List.mem_map.mpr ⟨i, G.cover i, rfl⟩)
  by_cases hm : 0 < M
  · let E := fun i => decide (u i = M)
    obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.max_mem hn)
    obtain ⟨i, hi, hcut⟩ := hs.2 E ⟨j, decide_eq_true hj⟩
    have hu : u i = M := of_decide_eq_true hi
    have hexit : (G.exits i : Int) ≤ G.exits i * u i := by
      have hp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ u i by omega)
        (Int.natCast_nonneg (G.exits i))
      rwa [Int.mul_one] at hp
    have hdeg (a : V) :
        (if E a then 0 else (G.bonds i a : Int)) ≤ G.bonds i a * (u i - u a) := by
      have ha := hub a
      split
      · exact Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
      · rename_i hne
        have hne' : u a ≠ M := fun he => hne (decide_eq_true he)
        have hp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ u i - u a by omega)
          (Int.natCast_nonneg (G.bonds i a))
        rwa [Int.mul_one] at hp
    have hl : G.cut E i ≤ G.lap u i := Int.add_le_add hexit (total_le _ hdeg)
    have hs' := h i
    omega
  · have := hub x
    omega

private def mark (E : V → Bool) (i : V) : Int := if E i then 1 else 0

private theorem mark_nonneg (E : V → Bool) (i : V) : 0 ≤ mark E i := by
  unfold mark
  split <;> omega

private theorem cut_nonneg (E : V → Bool) (i : V) : 0 ≤ G.cut E i := by
  have hp (j : V) : (0 : Int) ≤ if E j then 0 else (G.bonds i j : Int) := by
    split <;> omega
  have hh := total_le G.sites hp
  rw [total_zero] at hh
  unfold cut
  omega

private theorem lap_mark_in {E : V → Bool} {i : V} (hi : E i = true) :
    G.lap (mark E) i = G.cut E i := by
  have ht (j : V) :
      (G.bonds i j : Int) * (mark E i - mark E j) = if E j then 0 else (G.bonds i j : Int) := by
    cases hj : E j <;> simp only [mark, hi, hj, ↓reduceIte, Bool.false_eq_true,
      Int.sub_zero, Int.sub_self, Int.mul_zero, Int.mul_one]
  unfold lap cut
  simp only [ht]
  rw [show mark E i = 1 by simp only [mark, hi, ↓reduceIte], Int.mul_one]

private theorem lap_mark_out {E : V → Bool} {i : V} (hi : E i ≠ true) :
    G.lap (mark E) i ≤ 0 := by
  have hz : mark E i = 0 := by simp only [mark, hi, Bool.false_eq_true, ↓reduceIte]
  have ht (j : V) : (G.bonds i j : Int) * (mark E i - mark E j) ≤ 0 := by
    have := mark_nonneg E j
    have hm := Int.mul_le_mul_of_nonneg_left (show mark E i - mark E j ≤ 0 by omega)
      (Int.natCast_nonneg (G.bonds i j))
    rwa [Int.mul_zero] at hm
  have hh := total_le G.sites ht
  rw [total_zero] at hh
  unfold lap
  rw [hz, Int.mul_zero, Int.zero_add]
  simpa only [hz] using hh

/-- An integral strict barrier exists. Among nonnegative charges minimize the
number of zeros. Multiplying the script before firing its zero set protects
every previously positive site, and at least one zero becomes positive. -/
theorem exists_strict_barrier (hd : G.Drained) :
    ∃ w, ∀ i, 0 < G.lap w i := by
  let P := fun u => ∀ i, 0 ≤ G.lap u i
  let zeros := fun u i => decide (G.lap u i = 0)
  let score := fun u => total G.sites (mark (zeros u))
  obtain ⟨u, hu, hmin⟩ := minimize P (fun v => (score v).toNat) (fun _ => 0)
    (fun i => Int.le_of_eq (G.lap_zero i).symm)
  refine ⟨u, fun i => ?_⟩
  have hi := hu i
  by_cases hh : G.lap u i = 0
  · let E := zeros u
    obtain ⟨j, hj, hcut⟩ := hd E ⟨i, decide_eq_true hh⟩
    obtain ⟨k, hk, hbound⟩ := G.upper_bound (fun x => -G.lap (mark E) x)
    let v := fun x => (k + 1) * u x + mark E x
    have hv (x) : G.lap v x = (k + 1) * G.lap u x + G.lap (mark E) x :=
      (G.lap_add _ _ x).trans (congrArg (· + G.lap (mark E) x) (G.lap_mul _ _ x))
    have hinside {x} (he : E x = true) : G.lap v x = G.cut E x := by
      have hz : G.lap u x = 0 := of_decide_eq_true he
      rw [hv, hz, Int.mul_zero, Int.zero_add, G.lap_mark_in he]
    have houtside {x} (he : E x ≠ true) : 0 < G.lap v x := by
      have hp : G.lap u x ≠ 0 := fun h0 => he (decide_eq_true h0)
      have := hu x
      have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ G.lap u x by omega)
        (show 0 ≤ k + 1 by omega)
      rw [Int.mul_one] at hm
      have hb := hbound x
      rw [hv]
      omega
    have hv' : P v := by
      intro x
      by_cases he : E x = true
      · rw [hinside he]
        exact G.cut_nonneg E x
      · exact Int.le_of_lt (houtside he)
    have hscore (x) : mark (zeros v) x ≤ mark E x := by
      by_cases he : E x = true
      · rw [show mark E x = 1 by simp only [mark, he, ↓reduceIte]]
        unfold mark
        split <;> omega
      · have hz : zeros v x ≠ true := fun hv0 =>
          (Int.ne_of_gt (houtside he)) (of_decide_eq_true hv0)
        simp only [mark, hz, he, Int.le_refl]
    have hj' : mark (zeros v) j < mark E j := by
      have hz : zeros v j ≠ true := by
        intro h
        have h0 : G.lap v j = 0 := of_decide_eq_true h
        rw [hinside hj] at h0
        omega
      simp only [mark, hz, hj, ↓reduceIte]
      decide
    have hlt : score v < score u := total_lt G.sites hscore (G.cover j) hj'
    have hnonneg : 0 ≤ score v := by
      have h := total_le G.sites (mark_nonneg (zeros v))
      rwa [total_zero] at h
    have hc : (score u).toNat ≤ (score v).toNat := hmin v hv'
    omega
  · omega

/-- For every integral input charge, the same class contains a superstable
charge. Minimize the sum of an integral script subject to nonnegative charge.
The strict barrier and comparison bound all feasible scripts from below. -/
theorem exists_superstable (hd : G.Drained) (a : V → Int) :
    ∃ s, G.Superstable s ∧ G.SameClass s a := by
  obtain ⟨w, hw⟩ := G.exists_strict_barrier hd
  obtain ⟨k, hk, hb⟩ := G.upper_bound (fun x => max (a x) (-a x))
  let b := fun x => k * w x
  have hdom (x) : max (a x) (-a x) ≤ G.lap b x := by
    have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ G.lap w x from hw x) hk
    rw [Int.mul_one] at hm
    rw [show G.lap b x = k * G.lap w x from G.lap_mul k w x]
    exact Int.le_trans (hb x) hm
  let P := fun u => ∀ x, 0 ≤ a x + G.lap u x
  have hfeas : P b := by
    intro x
    have := hdom x
    omega
  let score := fun u => total G.sites u + total G.sites b
  have hnn (u) (hu : P u) : 0 ≤ score u := by
    have hz : G.Superstable (fun _ => 0) := ⟨fun _ => Int.le_refl _, hd⟩
    have h := G.comparison hz (fun i => 0 - (b i + u i)) (by
      intro i
      rw [G.lap_sub (fun _ => 0) (fun j => b j + u j), G.lap_zero, G.lap_add]
      have := hdom i
      have hi := hu i
      omega)
    have hh := total_le G.sites h
    rw [total_sub, total_add, total_zero] at hh
    unfold score
    omega
  obtain ⟨u, hu, hmin⟩ := minimize P (fun u => (score u).toNat) b hfeas
  refine ⟨fun x => a x + G.lap u x, ⟨hu, ?_⟩, ⟨u, fun i => by dsimp only; omega⟩⟩
  intro E hE
  obtain ⟨j, hj⟩ := hE
  by_cases h : ∃ i, E i = true ∧ a i + G.lap u i < G.cut E i
  · exact h
  · let v := fun x => u x - mark E x
    have hv : P v := by
      intro x
      rw [show G.lap v x = G.lap u x - G.lap (mark E) x from G.lap_sub _ _ x]
      by_cases he : E x = true
      · rw [G.lap_mark_in he]
        have hn : ¬ a x + G.lap u x < G.cut E x := fun hlt => h ⟨x, he, hlt⟩
        omega
      · have := G.lap_mark_out he
        have hx := hu x
        omega
    have hj' : v j < u j := by
      unfold v mark
      simp only [hj, ↓reduceIte]
      omega
    have hlt := total_lt G.sites (show ∀ x, v x ≤ u x from fun x => by
      unfold v
      have := mark_nonneg E x
      omega) (G.cover j) hj'
    have hc : (score u).toNat ≤ (score v).toNat := hmin v hv
    have hh := hnn v hv
    unfold score at hc hh
    omega

/-- The superstable representative in a given class is unique. -/
theorem superstable_eq {s t : V → Int} (hs : G.Superstable s)
    (ht : G.Superstable t) (hst : G.SameClass s t) : s = t := by
  obtain ⟨u, hu⟩ := hst
  have hn := G.comparison hs u (by
    intro i
    rw [← hu]
    have := ht.1 i
    omega)
  have hp := G.comparison ht (fun i => 0 - u i) (by
    intro i
    rw [G.lap_sub (fun _ => 0) u, G.lap_zero, ← hu]
    have := hs.1 i
    omega)
  have he : u = fun _ => 0 := by
    funext i
    have := hn i
    have := hp i
    omega
  funext i
  have h := hu i
  rw [he, G.lap_zero] at h
  omega

private theorem class_diff {a b c : V → Int} (ha : G.SameClass a c)
    (hb : G.SameClass b c) : G.SameClass a b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨fun i => u i - v i, fun i => ?_⟩
  rw [G.lap_sub, ← hu, ← hv]
  omega

/-- Summing the reduced Laplacian cancels every interior edge. -/
theorem total_lap (u : V → Int) :
    total G.sites (G.lap u) = total G.sites (fun i => G.exits i * u i) := by
  let f := fun i j => (G.bonds i j : Int) * (u i - u j)
  have h (i j : V) : f i j = 0 - f j i := by
    unfold f
    rw [G.symm i j, Int.mul_sub, Int.mul_sub]
    omega
  have hs := total_swap G.sites G.sites f
  have he (j) : total G.sites (fun i => f i j) = 0 - total G.sites (f j) := by
    rw [show (fun i => f i j) = (fun i => 0 - f j i) from funext (fun i => h i j)]
    rw [total_sub, total_zero]
  simp only [he, total_sub, total_zero] at hs
  change total G.sites (fun i => G.exits i * u i + total G.sites (f i)) = _
  rw [total_add]
  omega

/-- No nonnegative charge in the same class has smaller total mass. -/
theorem superstable_min_mass {s y : V → Int} (hs : G.Superstable s)
    (hy : ∀ i, 0 ≤ y i) (hsy : G.SameClass s y) :
    total G.sites s ≤ total G.sites y := by
  obtain ⟨u, hu⟩ := hsy
  have hn := G.comparison hs u (by
    intro i
    rw [← hu]
    have := hy i
    omega)
  have hle (i : V) : (G.exits i : Int) * u i ≤ 0 := by
    have hh := Int.mul_le_mul_of_nonneg_left (hn i) (Int.natCast_nonneg (G.exits i))
    rwa [Int.mul_zero] at hh
  have h := total_le G.sites hle
  rw [total_zero, ← G.total_lap, ← funext hu, total_sub] at h
  omega

/-- Stable capacity, one less than the full degree. -/
def capacity (i : V) : Int :=
  G.exits i + total G.sites (fun j => (G.bonds i j : Int)) - 1

/-- Number of edges from the given vertex into the set. -/
def inside (E : V → Bool) (i : V) : Int :=
  total G.sites (fun j => if E j then (G.bonds i j : Int) else 0)

/-- The stable-height and burning tests for recurrence. -/
def Recurrent (a : V → Int) : Prop :=
  (∀ i, 0 ≤ a i ∧ a i ≤ G.capacity i) ∧
  ∀ E : V → Bool, (∃ i, E i = true) → ∃ i, E i = true ∧ G.inside E i ≤ a i

/-- Reflection in the stable capacity. -/
def reflect (a : V → Int) (i : V) : Int := G.capacity i - a i

@[simp] theorem reflect_reflect (a : V → Int) : G.reflect (G.reflect a) = a := by
  funext i
  unfold reflect
  omega

private theorem cut_add_inside (E : V → Bool) (i : V) :
    G.cut E i + G.inside E i = G.capacity i + 1 := by
  let f := fun j => if E j then 0 else (G.bonds i j : Int)
  let g := fun j => if E j then (G.bonds i j : Int) else 0
  have h : (fun j => f j + g j) = (fun j => (G.bonds i j : Int)) := by
    funext j
    unfold f g
    cases hj : E j <;> simp only [↓reduceIte, Bool.false_eq_true, Int.zero_add, Int.add_zero]
  have ht := total_add G.sites f g
  rw [h] at ht
  change (G.exits i : Int) + total G.sites f + total G.sites g =
    (G.exits i : Int) + total G.sites (fun j => (G.bonds i j : Int)) - 1 + 1
  omega

private theorem superstable_le_capacity {s : V → Int} (hs : G.Superstable s) (i : V) :
    s i ≤ G.capacity i := by
  classical
  let E := fun j => decide (j = i)
  obtain ⟨j, hj, hj'⟩ := hs.2 E ⟨i, decide_eq_true rfl⟩
  have hji : j = i := of_decide_eq_true hj
  rw [hji] at hj'
  have hn (k : V) : (0 : Int) ≤ if E k then (G.bonds i k : Int) else 0 := by
    split <;> omega
  have hh := total_le G.sites hn
  rw [total_zero] at hh
  have hi : 0 ≤ G.inside E i := hh
  have := G.cut_add_inside E i
  omega

/-- The two tests correspond exactly under reflection, even before passing
to classes. This uses the strict inequality in the superstable test. -/
theorem superstable_iff_recurrent_reflect (s : V → Int) :
    G.Superstable s ↔ G.Recurrent (G.reflect s) := by
  constructor
  · intro hs
    constructor
    · intro i
      unfold reflect
      have := hs.1 i
      have := G.superstable_le_capacity hs i
      omega
    · intro E hE
      obtain ⟨i, hi, hlt⟩ := hs.2 E hE
      refine ⟨i, hi, ?_⟩
      unfold reflect
      have := G.cut_add_inside E i
      omega
  · intro hr
    constructor
    · intro i
      have := (hr.1 i).2
      unfold reflect at this
      omega
    · intro E hE
      obtain ⟨i, hi, hle⟩ := hr.2 E hE
      unfold reflect at hle
      refine ⟨i, hi, ?_⟩
      have := G.cut_add_inside E i
      omega

private theorem class_reflect {a b : V → Int} (h : G.SameClass a b) :
    G.SameClass (G.reflect a) (G.reflect b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun i => 0 - u i, fun i => ?_⟩
  rw [G.lap_sub (fun _ => 0) u, G.lap_zero, ← hu]
  unfold reflect
  omega

/-- Every class contains exactly one configuration passing the burning test. -/
theorem exists_unique_recurrent (hd : G.Drained) (a : V → Int) :
    ∃ r, G.Recurrent r ∧ G.SameClass r a ∧
      ∀ r', G.Recurrent r' → G.SameClass r' a → r' = r := by
  obtain ⟨s, hs, hsa⟩ := G.exists_superstable hd (G.reflect a)
  have hr := G.class_reflect hsa
  rw [G.reflect_reflect] at hr
  refine ⟨G.reflect s, (G.superstable_iff_recurrent_reflect s).mp hs, hr, ?_⟩
  intro r' hrec hc
  have hs' : G.Superstable (G.reflect r') := by
    rw [G.superstable_iff_recurrent_reflect, G.reflect_reflect]
    exact hrec
  have he := G.superstable_eq hs' hs (G.class_diff (G.class_reflect hc) hsa)
  rw [← he, G.reflect_reflect]

/-- The superstable representative of the class of an arbitrary integer charge. -/
noncomputable def normal (hd : G.Drained) (a : V → Int) : V → Int :=
  Classical.choose (G.exists_superstable hd a)

/-- Full characterization of the normal form. -/
theorem normal_spec (hd : G.Drained) (a : V → Int) :
    G.Superstable (G.normal hd a) ∧ G.SameClass (G.normal hd a) a ∧
      ∀ s, G.Superstable s → G.SameClass s a → s = G.normal hd a := by
  obtain ⟨hs, hc⟩ := Classical.choose_spec (G.exists_superstable hd a)
  exact ⟨hs, hc, fun s hs' hc' => G.superstable_eq hs' hs (G.class_diff hc' hc)⟩

/-- Represent a finite subgroup by its list of distinct superstable charges.
Closure is taken under subtraction followed by reduction. -/
structure Subgroup (hd : G.Drained) where
  /-- List of distinct superstable charge configurations belonging to the subgroup. -/
  members : List (V → Int)
  nodup : members.Nodup
  zero : (fun _ => 0) ∈ members
  stable : ∀ a ∈ members, G.Superstable a
  sub : ∀ a ∈ members, ∀ b ∈ members, G.normal hd (fun i => a i - b i) ∈ members

/-- The mass sum on the coset represented by `a`. Divide by the subgroup
order to obtain its mean. -/
noncomputable def cosetMass {hd : G.Drained} (H : G.Subgroup hd) (a : V → Int) : Int :=
  total H.members (fun x => total G.sites (G.normal hd (fun i => a i + x i)))

/-- The charge `y` is a lift of a class in `a + H`. We index the same coset
by `a - h` since a subgroup is invariant under negation. -/
def InCoset {hd : G.Drained} (H : G.Subgroup hd) (a y : V → Int) : Prop :=
  ∃ h ∈ H.members, G.SameClass y (fun i => a i - h i)

private theorem total_const (xs : List V) (k : Int) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp only [total, List.map_nil, List.sum_nil, List.length_nil,
      Int.natCast_zero, Int.zero_mul]
  | cons x xs ih =>
    rw [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    change k + total xs (fun _ => k) = _
    rw [ih, Int.add_comm]

private theorem total_congr (xs : List V) (f g : V → Int)
    (h : ∀ a ∈ xs, f a = g a) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

private theorem total_point [DecidableEq V] (xs : List V) (h : xs.Nodup)
    (p : V) (f : V → Int) :
    total xs (fun x => if p = x then f x else 0) = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp only [total, List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
  | cons x xs ih =>
    obtain ⟨hn, htail⟩ := List.nodup_cons.mp h
    change (if p = x then f x else 0) + total xs (fun y => if p = y then f y else 0) = _
    rw [ih htail]
    simp only [List.mem_cons]
    by_cases he : p = x
    · subst p
      simp only [hn, true_or, ↓reduceIte, Int.add_zero]
    · simp only [he, false_or, ↓reduceIte, Int.zero_add]

private theorem total_involution (xs : List V) (hn : xs.Nodup) (F : V → V) (f : V → Int)
    (hF : ∀ x ∈ xs, F x ∈ xs) (hinv : ∀ x ∈ xs, F (F x) = x) :
    total xs (fun x => f (F x)) = total xs f := by
  classical
  let a := fun x y => if F x = y then f y else 0
  calc
    _ = total xs (fun x => total xs (a x)) := by
      refine total_congr _ _ _ (fun x hx => ?_)
      unfold a
      rw [total_point xs hn]
      simp only [hF x hx, ↓reduceIte]
    _ = total xs (fun y => total xs (fun x => a x y)) := total_swap _ _ a
    _ = _ := by
      refine total_congr _ _ _ (fun y hy => ?_)
      have ht : total xs (fun x => a x y) =
          total xs (fun x => if F y = x then f y else 0) := by
        refine total_congr _ _ _ (fun x hx => ?_)
        have he : F x = y ↔ F y = x :=
          ⟨fun h => by rw [← h, hinv x hx], fun h => by rw [← h, hinv y hy]⟩
        simp only [a, he]
      rw [ht, total_point xs hn _ (fun _ => f y)]
      simp only [hF y hy, ↓reduceIte]

private theorem total_reflect {hd : G.Drained} (H : G.Subgroup hd)
    {h : V → Int} (hh : h ∈ H.members) (f : (V → Int) → Int) :
    total H.members (fun x => f (G.normal hd (fun i => h i - x i))) = total H.members f := by
  let F := fun x : V → Int => G.normal hd (fun i => h i - x i)
  apply total_involution H.members H.nodup F f (H.sub h hh)
  intro x hx
  apply Eq.symm
  apply (G.normal_spec hd (fun i => h i - F x i)).2.2 x (H.stable x hx)
  obtain ⟨u, hu⟩ := (G.normal_spec hd (fun i => h i - x i)).2.1
  refine ⟨u, fun i => ?_⟩
  have he : F x i - (h i - x i) = G.lap u i := hu i
  dsimp only
  omega

/-- The total superstable mass on a coset can be indexed by subtraction. -/
theorem cosetMass_sub {hd : G.Drained} (H : G.Subgroup hd) (a : V → Int) :
    G.cosetMass H a =
      total H.members (fun x => total G.sites (G.normal hd (fun i => a i - x i))) := by
  unfold cosetMass
  rw [← G.total_reflect H H.zero]
  refine total_congr _ _ _ (fun x hx => ?_)
  let b := G.normal hd (fun i => 0 - x i)
  let c := fun i => a i + b i
  have hn := G.normal_spec hd c
  have he : G.normal hd c = G.normal hd (fun i => a i - x i) := by
    refine (G.normal_spec hd _).2.2 _ hn.1 ?_
    obtain ⟨u, hu⟩ := hn.2.1
    obtain ⟨v, hv⟩ := (G.normal_spec hd (fun i => 0 - x i)).2.1
    refine ⟨fun i => u i + v i, fun i => ?_⟩
    rw [G.lap_add]
    have h₁ : G.normal hd c i - (a i + b i) = G.lap u i := hu i
    have h₂ : b i - (0 - x i) = G.lap v i := hv i
    dsimp only
    omega
  exact congrArg (total G.sites) he

/-- Reflection formula for the unique recurrent representative. -/
noncomputable def recurrentAt (hd : G.Drained) (a : V → Int) : V → Int :=
  G.reflect (G.normal hd (G.reflect a))

theorem recurrentAt_spec (hd : G.Drained) (a : V → Int) :
    G.Recurrent (G.recurrentAt hd a) ∧ G.SameClass (G.recurrentAt hd a) a ∧
      ∀ r, G.Recurrent r → G.SameClass r a → r = G.recurrentAt hd a := by
  obtain ⟨hs, hc, _⟩ := G.normal_spec hd (G.reflect a)
  have hr := (G.superstable_iff_recurrent_reflect _).mp hs
  have he := G.class_reflect hc
  rw [G.reflect_reflect] at he
  refine ⟨hr, he, ?_⟩
  obtain ⟨r, _, _, huniq⟩ := G.exists_unique_recurrent hd a
  exact fun r' hr' hc' => (huniq r' hr' hc').trans (huniq _ hr he).symm

/-- Finite identity behind (3), summed over the classes rather than averaged.
The second term uses the capacity coset, even when it differs from the subgroup. -/
theorem recurrent_mass_add_cosetMass {hd : G.Drained} (H : G.Subgroup hd) :
    total H.members (fun x => total G.sites (G.recurrentAt hd x)) +
      G.cosetMass H G.capacity = H.members.length * total G.sites G.capacity := by
  rw [G.cosetMass_sub, ← total_add, ← total_const]
  refine total_congr _ _ _ (fun x _ => ?_)
  change total G.sites (fun i => G.capacity i - G.normal hd (G.reflect x) i) +
    total G.sites (G.normal hd (G.reflect x)) = total G.sites G.capacity
  rw [total_sub]
  omega

/-- A nonnegative lift of the difference of two cosets bounds the increase
in their superstable mass sums. The same lift works simultaneously in every
class after reindexing by the subgroup involution `x ↦ h - x`. -/
theorem cosetMass_le {hd : G.Drained} (H : G.Subgroup hd)
    (u v y : V → Int) (hy : ∀ i, 0 ≤ y i)
    (hc : G.InCoset H (fun i => v i - u i) y) :
    G.cosetMass H v ≤ G.cosetMass H u + H.members.length * total G.sites y := by
  obtain ⟨h, hh, w, hw⟩ := hc
  rw [G.cosetMass_sub H v, ← G.total_reflect H hh]
  unfold cosetMass
  rw [← total_const, ← total_add]
  apply total_le
  intro x
  let z := G.normal hd (fun i => h i - x i)
  let a := fun i => u i + x i
  let b := fun i => v i - z i
  let s := G.normal hd a
  let t := G.normal hd b
  change total G.sites t ≤ total G.sites s + total G.sites y
  rw [← total_add]
  have hs := G.normal_spec hd a
  have ht := G.normal_spec hd b
  apply G.superstable_min_mass ht.1
  · intro i
    exact Int.add_nonneg (hs.1.1 i) (hy i)
  obtain ⟨p, hp⟩ := hs.2.1
  obtain ⟨q, hq⟩ := ht.2.1
  obtain ⟨r, hr⟩ := (G.normal_spec hd (fun i => h i - x i)).2.1
  refine ⟨fun i => q i - (r i + p i + w i), fun i => ?_⟩
  rw [G.lap_sub, G.lap_add, G.lap_add]
  have h₁ : s i - (u i + x i) = G.lap p i := hp i
  have h₂ : t i - (v i - z i) = G.lap q i := hq i
  have h₃ : z i - (h i - x i) = G.lap r i := hr i
  have h₄ : y i - (v i - u i - h i) = G.lap w i := hw i
  change t i - (s i + y i) = _
  omega

/-- The two-sided bound in Section 1. It holds for every pair of nonnegative
lifts in the two opposite cosets and hence for minimum-mass lifts. -/
theorem cosetMass_bounds {hd : G.Drained} (H : G.Subgroup hd)
    (u y z : V → Int) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hplus : G.InCoset H u y) (hminus : G.InCoset H (fun i => -u i) z) :
    -(H.members.length * total G.sites z) ≤
        G.cosetMass H u - G.cosetMass H (fun _ => 0) ∧
    G.cosetMass H u - G.cosetMass H (fun _ => 0) ≤
        H.members.length * total G.sites y := by
  have h₁ := G.cosetMass_le H (fun _ => 0) u y hy (by
    simp only [Int.sub_zero]
    exact hplus)
  have h₂ := G.cosetMass_le H u (fun _ => 0) z hz (by
    simp only [Int.zero_sub]
    exact hminus)
  omega

/-- The nonnegative lifts in any coset have an attained minimum mass.
In particular the two witnesses in `cosetMass_bounds` always exist. -/
theorem exists_min_lift {hd : G.Drained} (H : G.Subgroup hd) (u : V → Int) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ G.InCoset H u y ∧
      ∀ z, (∀ i, 0 ≤ z i) → G.InCoset H u z → total G.sites y ≤ total G.sites z := by
  let P := fun y => (∀ i, 0 ≤ y i) ∧ G.InCoset H u y
  have hn := G.normal_spec hd u
  have hp : P (G.normal hd u) := by
    refine ⟨hn.1.1, fun _ => 0, H.zero, ?_⟩
    simp only [Int.sub_zero]
    exact hn.2.1
  obtain ⟨y, hy, hmin⟩ := minimize P (fun z => (total G.sites z).toNat) _ hp
  refine ⟨y, hy.1, hy.2, fun z hz hc => ?_⟩
  have hnn := total_le G.sites hz
  rw [total_zero] at hnn
  have hm : (total G.sites y).toNat ≤ (total G.sites z).toNat := hmin z ⟨hz, hc⟩
  omega

end Network

end Sandpile.Duality

end

end Papers.sandpile_density
