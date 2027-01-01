module

/-
Copyright (c) 2026 Ahmed Bou-Rabee, Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee, Samuil Petkov
-/

/- Source paper attribution (adapted work):
Foundational lattice, bond percolation, ergodicity, and Abelian sandpile definitions
and lemmas adapted from Ahmed Bou-Rabee, "The sandpile on the supercritical percolation
cluster" (Apache-2.0),
https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7,
for the standalone formalization of Samuil Petkov, "Explicit Density Bounds for a
Single-Source Sandpile on the Infinite Percolation Cluster",
Hexagon 2612.02621v1 (2026), https://hexagonmath.org/2612.02621v1, CC BY 4.0.
-/

public import Papers.sandpile_density.Foundations.SandpileBasic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Legal sequences of topplings

The calculus of topplings for the sandpile on the infinite cluster. A sequence `xs` of vertices of
the infinite cluster is legal from a sandpile `η` if each vertex topples with at least as many
grains as its degree. The sandpile obtained from `η` by toppling the vertices of `xs` in order is
`finalConfig ω η xs = η - laplacian ω (firingCount xs)`. Toppling conserves the number of grains,
and legal sequences preserve nonnegativity.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

open Function

variable {d : ℕ} {ω : Config d}

/-! ### The Laplacian -/

section Laplacian

variable {G : Type*} [AddCommGroup G]

/-- The Laplacian is additive. -/
theorem laplacian_add (f g : Site d → G) :
    laplacian ω (f + g) = laplacian ω f + laplacian ω g := by
  funext x
  simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> abel

/-- The Laplacian commutes with subtraction. -/
theorem laplacian_sub (f g : Site d → G) :
    laplacian ω (f - g) = laplacian ω f - laplacian ω g := by
  funext x
  simp only [laplacian, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> abel

/-- The Laplacian of the zero function vanishes. -/
@[simp]
theorem laplacian_zero : laplacian ω (0 : Site d → G) = 0 := by
  funext x
  simp [laplacian]

/-- The Laplacian vanishes at `x` when `w` vanishes at `x` and at all open neighbors of `x`. -/
theorem laplacian_apply_eq_zero {w : Site d → G} {x : Site d} (hx : w x = 0)
    (h : ∀ y, OpenAdj ω x y → w y = 0) : laplacian ω w x = 0 := by
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  have h₁ : ω (x, i) = true → w (x + unitVec i) = 0 := fun hω => h _ ⟨i, Or.inl ⟨rfl, hω⟩⟩
  have h₂ : ω (x - unitVec i, i) = true → w (x - unitVec i) = 0 :=
    fun hω => h _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hω⟩⟩
  split_ifs with hω₁ hω₂ hω₂
  · rw [hx, h₁ hω₁, h₂ hω₂, sub_zero, add_zero]
  · rw [hx, h₁ hω₁, sub_zero, add_zero]
  · rw [hx, h₂ hω₂, sub_zero, zero_add]
  · rw [add_zero]

/-- The difference of `w` along the bond `(x, i)` if this bond is open, and `0` otherwise. -/
private def bondDiff (ω : Config d) (w : Site d → G) (i : Fin d) (x : Site d) : G :=
  if ω (x, i) then w x - w (x + unitVec i) else 0

private theorem laplacian_eq_sum_bondDiff (w : Site d → G) (x : Site d) :
    laplacian ω w x = ∑ i, (bondDiff ω w i x - bondDiff ω w i (x - unitVec i)) := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bondDiff, sub_add_cancel]
  split_ifs <;> abel

private theorem hasFiniteSupport_bondDiff {w : Site d → G} (hw : w.HasFiniteSupport) (i : Fin d) :
    (bondDiff ω w i).HasFiniteSupport := by
  refine Set.Finite.subset (hw.sub (hw.comp_of_injective (add_left_injective (unitVec i)))) ?_
  intro x hx
  simp only [mem_support, bondDiff] at hx ⊢
  split_ifs at hx
  · exact hx
  · exact absurd rfl hx

private theorem hasFiniteSupport_bondDiff_comp {w : Site d → G} (hw : w.HasFiniteSupport)
    (i : Fin d) : (fun x => bondDiff ω w i (x - unitVec i)).HasFiniteSupport :=
  (hasFiniteSupport_bondDiff hw i).comp_of_injective (sub_left_injective (b := unitVec i))

/-- The Laplacian of a finitely supported function is finitely supported. -/
theorem hasFiniteSupport_laplacian {w : Site d → G} (hw : w.HasFiniteSupport) :
    (laplacian ω w).HasFiniteSupport := by
  rw [show laplacian ω w = fun x => ∑ i, (bondDiff ω w i x - bondDiff ω w i (x - unitVec i)) from
    funext (laplacian_eq_sum_bondDiff w)]
  exact Function.HasFiniteSupport.sum
    (f := fun i x => bondDiff ω w i x - bondDiff ω w i (x - unitVec i))
    (fun i => (hasFiniteSupport_bondDiff hw i).sub (hasFiniteSupport_bondDiff_comp hw i)) _

/-- Conservation of grains: the Laplacian of a finitely supported function sums to zero. -/
theorem finsum_laplacian {w : Site d → G} (hw : w.HasFiniteSupport) :
    ∑ᶠ x, laplacian ω w x = 0 := by
  simp_rw [laplacian_eq_sum_bondDiff w]
  rw [finsum_sum_comm Finset.univ
    (fun x i => bondDiff ω w i x - bondDiff ω w i (x - unitVec i)) fun i _ =>
    (hasFiniteSupport_bondDiff hw i).sub (hasFiniteSupport_bondDiff_comp hw i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hshift : ∑ᶠ x, bondDiff ω w i (x - unitVec i) = ∑ᶠ x, bondDiff ω w i x :=
    finsum_comp_equiv (Equiv.subRight (unitVec i))
  rw [finsum_sub_distrib (hasFiniteSupport_bondDiff hw i) (hasFiniteSupport_bondDiff_comp hw i),
    hshift, sub_self]

end Laplacian

section IntegerLaplacian

/-- If `w ≥ 0` vanishes at `x`, then `laplacian ω w x ≤ 0`. -/
theorem laplacian_apply_nonpos {w : Site d → ℤ} {x : Site d} (hw : ∀ y, 0 ≤ w y)
    (hx : w x = 0) : laplacian ω w x ≤ 0 := by
  unfold laplacian
  refine Finset.sum_nonpos fun i _ => ?_
  have h₁ := hw (x + unitVec i)
  have h₂ := hw (x - unitVec i)
  rw [hx]
  split_ifs <;> linarith

/-- If `w ≥ 0` vanishes at `x`, then `laplacian ω w x ≤ -w y` for every open neighbor `y`
of `x`. -/
theorem laplacian_apply_le_neg {w : Site d → ℤ} {x y : Site d} (hw : ∀ z, 0 ≤ w z)
    (hx : w x = 0) (hxy : OpenAdj ω x y) : laplacian ω w x ≤ -w y := by
  obtain ⟨i, hi⟩ := hxy
  have hterm : ∀ j, ((if ω (x, j) then w x - w (x + unitVec j) else 0) +
      (if ω (x - unitVec j, j) then w x - w (x - unitVec j) else 0)) ≤ 0 := by
    intro j
    have h₁ := hw (x + unitVec j)
    have h₂ := hw (x - unitVec j)
    rw [hx]
    split_ifs <;> linarith
  have hi' : ((if ω (x, i) then w x - w (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then w x - w (x - unitVec i) else 0)) ≤ -w y := by
    have h₁ := hw (x + unitVec i)
    have h₂ := hw (x - unitVec i)
    rw [hx]
    rcases hi with ⟨rfl, hω⟩ | ⟨rfl, hω⟩
    · rw [ite_eq_left hω]
      split_ifs <;> linarith
    · rw [add_sub_cancel_right, ite_eq_left hω]
      split_ifs <;> linarith
  unfold laplacian
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have := Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ => hterm j
  linarith

/-- Toppling `x` removes `degree ω x` grains from `x`. -/
theorem laplacian_indicator_apply_self (x : Site d) :
    laplacian ω (fun y => if y = x then (1 : ℤ) else 0) x = degree ω x := by
  have h₁ : ∀ i, x + unitVec i ≠ x := add_unitVec_ne_self x
  have h₂ : ∀ i, x - unitVec i ≠ x := fun i => by simpa using unitVec_ne_zero i
  unfold laplacian degree bondIndicator
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h₁, h₂, ite_true, ite_false, sub_zero]

end IntegerLaplacian

/-! ### Toppling a single vertex -/

section Fire

variable {η : Site d → ℤ} {x y : Site d}

/-- Toppling `x` removes `degree ω x` grains from `x`. -/
theorem fire_apply_self (x : Site d) (η : Site d → ℤ) : fire ω x η x = η x - degree ω x := by
  rw [fire, Pi.sub_apply, laplacian_indicator_apply_self]

/-- Toppling `x` does not decrease the number of grains at any other vertex. -/
theorem le_fire_apply (η : Site d → ℤ) (h : y ≠ x) : η y ≤ fire ω x η y := by
  have := laplacian_apply_nonpos (ω := ω) (w := fun z => if z = x then (1 : ℤ) else 0)
    (fun z => by split_ifs <;> norm_num) (ite_eq_right h)
  rw [fire, Pi.sub_apply]
  linarith

/-- Toppling `x` adds at least one grain to every open neighbor of `x`. -/
theorem add_one_le_fire_apply (η : Site d → ℤ) (h : OpenAdj ω y x) : η y + 1 ≤ fire ω x η y := by
  have := laplacian_apply_le_neg (ω := ω) (w := fun z => if z = x then (1 : ℤ) else 0)
    (fun z => by split_ifs <;> norm_num) (ite_eq_right h.ne) h
  rw [ite_eq_left rfl] at this
  rw [fire, Pi.sub_apply]
  linarith

/-- Toppling `x` only changes the sandpile at `x` and at the open neighbors of `x`. -/
theorem fire_apply_of_ne_of_not_openAdj (η : Site d → ℤ) (h : y ≠ x) (h' : ¬ OpenAdj ω y x) :
    fire ω x η y = η y := by
  have : laplacian ω (fun z => if z = x then (1 : ℤ) else 0) y = 0 :=
    laplacian_apply_eq_zero (ite_eq_right h) fun z hz =>
      ite_eq_right fun hzx : z = x => h' (hzx ▸ hz)
  rw [fire, Pi.sub_apply, this, sub_zero]

/-- A legal toppling preserves nonnegativity. -/
theorem fire_nonneg (hη : ∀ y, 0 ≤ η y) (hx : CanFire ω η x) (y : Site d) :
    0 ≤ fire ω x η y := by
  by_cases hyx : y = x
  · subst hyx
    rw [fire_apply_self]
    linarith [hx.2]
  · exact (hη y).trans (le_fire_apply η hyx)

end Fire

/-! ### Toppling counts and the resulting sandpile -/

section FinalConfig

/-- The empty sequence topples no vertex. -/
@[simp]
theorem firingCount_nil : firingCount ([] : List (Site d)) = 0 := rfl

/-- Prepending `x` to a sequence adds one toppling of `x`. -/
theorem firingCount_cons (x : Site d) (xs : List (Site d)) :
    firingCount (x :: xs) = firingCount xs + fun y => if y = x then 1 else 0 := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    simp [firingCount]
  · simp [firingCount, hyx, Ne.symm hyx]

/-- The toppling counts of a concatenation add up. -/
theorem firingCount_append (xs ys : List (Site d)) :
    firingCount (xs ++ ys) = firingCount xs + firingCount ys := by
  funext y
  simp [firingCount, List.count_append]

/-- A vertex is toppled by `xs` if and only if it occurs in `xs`. -/
theorem firingCount_pos_iff {xs : List (Site d)} {x : Site d} :
    0 < firingCount xs x ↔ x ∈ xs :=
  List.count_pos_iff

/-- A vertex is not toppled by `xs` if and only if it does not occur in `xs`. -/
theorem firingCount_eq_zero_iff {xs : List (Site d)} {x : Site d} :
    firingCount xs x = 0 ↔ x ∉ xs :=
  List.count_eq_zero

/-- The set of vertices toppled by `xs` is the finite set of vertices of `xs`. -/
theorem setOf_firingCount_pos (xs : List (Site d)) :
    {x | 0 < firingCount xs x} = ↑xs.toFinset := by
  ext x
  simp [firingCount_pos_iff]

/-- The toppling counts of a finite sequence are finitely supported. -/
theorem hasFiniteSupport_firingCount (xs : List (Site d)) :
    (fun x => (firingCount xs x : ℤ)).HasFiniteSupport := by
  refine Set.Finite.subset xs.toFinset.finite_toSet fun x hx => ?_
  rw [mem_support, Nat.cast_ne_zero, ne_eq, firingCount_eq_zero_iff, not_not] at hx
  exact List.mem_toFinset.2 hx

/-- The sandpile obtained from `η` by toppling the vertices of `xs` in order:
`η - laplacian ω (firingCount xs)`. -/
def finalConfig (ω : Config d) (η : Site d → ℤ) (xs : List (Site d)) : Site d → ℤ :=
  η - laplacian ω fun x => (firingCount xs x : ℤ)

/-- Toppling the empty sequence leaves the sandpile unchanged. -/
@[simp]
theorem finalConfig_nil (η : Site d → ℤ) : finalConfig ω η [] = η := by
  rw [finalConfig, show (fun x => (firingCount ([] : List (Site d)) x : ℤ)) = 0 from rfl,
    laplacian_zero, sub_zero]

/-- Toppling `xs ++ ys` amounts to toppling `xs`, then `ys`. -/
theorem finalConfig_append (η : Site d → ℤ) (xs ys : List (Site d)) :
    finalConfig ω η (xs ++ ys) = finalConfig ω (finalConfig ω η xs) ys := by
  have h : (fun x => (firingCount (xs ++ ys) x : ℤ)) =
      (fun x => (firingCount xs x : ℤ)) + fun x => (firingCount ys x : ℤ) := by
    funext x
    simp [firingCount_append]
  rw [finalConfig, h, laplacian_add, finalConfig, finalConfig, sub_sub]

/-- Toppling the one-element sequence `[x]` is toppling `x`. -/
@[simp]
theorem finalConfig_singleton (η : Site d → ℤ) (x : Site d) : finalConfig ω η [x] = fire ω x η := by
  have h : (fun y => (firingCount [x] y : ℤ)) = fun y => if y = x then (1 : ℤ) else 0 := by
    funext y
    rw [firingCount_cons, firingCount_nil, zero_add]
    split_ifs <;> simp
  rw [finalConfig, h, fire]

/-- Toppling `x :: xs` amounts to toppling `x`, then `xs`. -/
theorem finalConfig_cons (η : Site d → ℤ) (x : Site d) (xs : List (Site d)) :
    finalConfig ω η (x :: xs) = finalConfig ω (fire ω x η) xs := by
  rw [← List.singleton_append, finalConfig_append, finalConfig_singleton]

/-- `finalConfig ω η xs` is the sandpile obtained from `η` by toppling the vertices of `xs` one
after the other. -/
theorem finalConfig_eq_foldl (η : Site d → ℤ) (xs : List (Site d)) :
    finalConfig ω η xs = xs.foldl (fun η x => fire ω x η) η := by
  induction xs generalizing η with
  | nil => rw [finalConfig_nil, List.foldl_nil]
  | cons x xs ih => rw [finalConfig_cons, ih, List.foldl_cons]

/-- Topplings preserve finite support. -/
theorem hasFiniteSupport_finalConfig {η : Site d → ℤ} (hη : η.HasFiniteSupport)
    (xs : List (Site d)) : (finalConfig ω η xs).HasFiniteSupport :=
  hη.sub (hasFiniteSupport_laplacian (hasFiniteSupport_firingCount xs))

/-- Toppling conserves the total number of grains. -/
theorem finsum_finalConfig {η : Site d → ℤ} (hη : η.HasFiniteSupport) (xs : List (Site d)) :
    ∑ᶠ x, finalConfig ω η xs x = ∑ᶠ x, η x := by
  simp only [finalConfig, Pi.sub_apply]
  rw [finsum_sub_distrib hη (hasFiniteSupport_laplacian (hasFiniteSupport_firingCount xs)),
    finsum_laplacian (hasFiniteSupport_firingCount xs), sub_zero]

end FinalConfig

/-! ### Legal sequences -/

section Legal

variable {η : Site d → ℤ} {x : Site d} {xs ys : List (Site d)}

/-- The empty sequence is legal. -/
@[simp]
theorem isLegalSequence_nil (η : Site d → ℤ) : IsLegalSequence ω η [] := trivial

/-- The sequence `x :: xs` is legal from `η` if and only if `x` can topple in `η` and `xs` is
legal from the sandpile obtained by toppling `x`. -/
@[simp]
theorem isLegalSequence_cons :
    IsLegalSequence ω η (x :: xs) ↔ CanFire ω η x ∧ IsLegalSequence ω (fire ω x η) xs :=
  Iff.rfl

/-- The sequence `xs ++ ys` is legal from `η` if and only if `xs` is legal from `η` and `ys` is
legal from the sandpile produced by `xs`. -/
theorem isLegalSequence_append :
    IsLegalSequence ω η (xs ++ ys) ↔
      IsLegalSequence ω η xs ∧ IsLegalSequence ω (finalConfig ω η xs) ys := by
  induction xs generalizing η with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, isLegalSequence_cons, ih, finalConfig_cons,
      and_assoc]

/-- Extending a legal sequence by one toppling is legal if and only if that toppling is legal in
the sandpile produced by the sequence. -/
theorem isLegalSequence_append_singleton :
    IsLegalSequence ω η (xs ++ [x]) ↔
      IsLegalSequence ω η xs ∧ CanFire ω (finalConfig ω η xs) x := by
  simp [isLegalSequence_append]

/-- Every vertex toppled by a legal sequence lies in the infinite cluster. -/
theorem IsLegalSequence.mem_infiniteCluster (h : IsLegalSequence ω η xs) (hx : x ∈ xs) :
    x ∈ infiniteCluster ω := by
  induction xs generalizing η with
  | nil => simp at hx
  | cons y xs ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 hx

/-- Let `P η F` be a property of a sandpile `η` and a finite set `F` of vertices that is
preserved when a legal toppling at `x` replaces `F` by `insert x F`. If `P η F` holds, then `P`
holds after any legal sequence `xs` from `η`, with `F` enlarged by the vertices of `xs`. -/
theorem IsLegalSequence.invariant {P : (Site d → ℤ) → Finset (Site d) → Prop}
    (step : ∀ η F x, P η F → CanFire ω η x → P (fire ω x η) (insert x F)) :
    ∀ {xs : List (Site d)} {η : Site d → ℤ} {F : Finset (Site d)},
      IsLegalSequence ω η xs → P η F → P (finalConfig ω η xs) (F ∪ xs.toFinset)
  | [], η, F, _, h => by simpa using h
  | x :: xs, η, F, hxs, h => by
    rw [finalConfig_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]
    exact IsLegalSequence.invariant step hxs.2 (step η F x h hxs.1)

/-- Legal sequences preserve nonnegativity. -/
theorem IsLegalSequence.finalConfig_nonneg (h : IsLegalSequence ω η xs) (hη : ∀ y, 0 ≤ η y)
    (y : Site d) : 0 ≤ finalConfig ω η xs y :=
  h.invariant (P := fun η _ => ∀ y, 0 ≤ η y) (fun _ _ _ hη hx => fire_nonneg hη hx)
    (F := ∅) hη y

/-- Along a legal sequence from a nonnegative finitely supported sandpile, each vertex
carries at most the total number of grains. -/
theorem IsLegalSequence.finalConfig_le_finsum (h : IsLegalSequence ω η xs) (hη : ∀ y, 0 ≤ η y)
    (hfin : η.HasFiniteSupport) (y : Site d) : finalConfig ω η xs y ≤ ∑ᶠ x, η x := by
  rw [← finsum_finalConfig hfin xs]
  exact single_le_finsum y (hasFiniteSupport_finalConfig hfin xs) (h.finalConfig_nonneg hη)

end Legal

/-! ### The point mass -/

section PointMass

variable {o : Site d} {n : ℕ}

/-- The point mass is nonnegative. -/
theorem pointMass_nonneg (o : Site d) (n : ℕ) (x : Site d) : 0 ≤ pointMass o n x := by
  unfold pointMass
  split_ifs <;> simp

/-- The point mass at `o` vanishes away from `o`. -/
theorem pointMass_apply_of_ne {x : Site d} (h : x ≠ o) : pointMass o n x = 0 := ite_eq_right h

/-- The point mass is finitely supported. -/
theorem hasFiniteSupport_pointMass (o : Site d) (n : ℕ) : (pointMass o n).HasFiniteSupport := by
  refine Set.Finite.subset (Set.finite_singleton o) fun x hx => ?_
  by_contra h
  exact hx (pointMass_apply_of_ne h)

/-- The point mass `n δ_o` carries `n` grains in total. -/
theorem finsum_pointMass (o : Site d) (n : ℕ) : ∑ᶠ x, pointMass o n x = n := by
  rw [finsum_eq_single _ o fun x hx => pointMass_apply_of_ne hx]
  exact ite_eq_left rfl

end PointMass

/-! ### The infinite cluster -/

section InfiniteCluster

variable {x : Site d}

/-- A vertex with an open neighbor has positive degree. -/
theorem one_le_degree_of_openAdj {y : Site d} (h : OpenAdj ω x y) : 1 ≤ degree ω x := by
  obtain ⟨i, hi⟩ := h
  unfold degree
  calc 1 ≤ bondIndicator ω (x, i) + bondIndicator ω (x - unitVec i, i) := by
        rcases hi with ⟨-, hω⟩ | ⟨rfl, hω⟩
        · simp [bondIndicator, hω]
        · simp [bondIndicator, hω]
    _ ≤ ∑ j, (bondIndicator ω (x, j) + bondIndicator ω (x - unitVec j, j)) :=
        Finset.single_le_sum
          (f := fun j => bondIndicator ω (x, j) + bondIndicator ω (x - unitVec j, j))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Every vertex of the infinite cluster has an open neighbor. -/
theorem exists_openAdj_of_mem_infiniteCluster (hx : x ∈ infiniteCluster ω) :
    ∃ y, OpenAdj ω x y := by
  obtain ⟨y, hy, hyx⟩ := hx.nontrivial.exists_ne x
  obtain ⟨p⟩ : (openGraph ω).Reachable x y := hy
  cases p with
  | nil => exact absurd rfl hyx
  | cons h _ => exact ⟨_, h⟩

/-- Every vertex of the infinite cluster has positive degree. -/
theorem one_le_degree (hx : x ∈ infiniteCluster ω) : 1 ≤ degree ω x := by
  obtain ⟨y, hy⟩ := exists_openAdj_of_mem_infiniteCluster hx
  exact one_le_degree_of_openAdj hy

/-- A finite set containing a vertex of the infinite cluster is left by an open bond. -/
theorem exists_openAdj_mem_notMem {S : Finset (Site d)} (hxS : x ∈ S)
    (hx : x ∈ infiniteCluster ω) : ∃ a ∈ S, ∃ b ∉ S, OpenAdj ω a b := by
  obtain ⟨y, hy, hyS⟩ := Set.Infinite.exists_notMem_finset hx S
  obtain ⟨p⟩ : (openGraph ω).Reachable x y := hy
  obtain ⟨e, -, he₁, he₂⟩ := p.exists_boundary_dart (S : Set (Site d)) hxS hyS
  exact ⟨e.fst, he₁, e.snd, he₂, e.adj⟩

end InfiniteCluster

end SandpileBall

end

end Papers.sandpile_density
