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

public import Papers.sandpile_density.Foundations.SandpileLeastAction

/-!
# Local structure of the stabilization

Let `u` be the odometer function of the sandpile started from `n` grains at `o`, and let
`s = heights ω o n u = n δ_o - laplacian ω u` be the stabilization. This file proves the local
statements of Lemma 4.1 relating `u` and `s`: a vertex that topples and ends with no grain has
only neighbors that end with a grain (`IsOdometer.one_le_heights_of_openAdj`), every vertex with
`u > 0` is within distance one of a vertex with `s > 0`, and every vertex `x ≠ o` with `s > 0`
has a neighbor with `u > 0`. It also proves (4.2) for `w = u + s / (2 d + 1)`
(`IsOdometer.inv_le_neg_laplacian`).
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Degree and Laplacian bounds -/

/-- Every vertex of `ℤ^d` has at most `2 d` open bonds. -/
theorem degree_le (ω : Config d) (x : Site d) : degree ω x ≤ 2 * d := by
  unfold degree
  calc ∑ i : Fin d, (bondIndicator ω (x, i) + bondIndicator ω (x - unitVec i, i))
      ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ => by
        unfold bondIndicator
        split_ifs <;> simp
    _ = 2 * d := by simp [mul_comm]

/-- If `w x - w y ≤ c` for every open neighbor `y` of `x`, then
`laplacian ω w x ≤ degree ω x * c`. -/
theorem laplacian_apply_le_degree_mul {w : Site d → ℤ} {x : Site d} {c : ℤ}
    (h : ∀ y, OpenAdj ω x y → w x - w y ≤ c) : laplacian ω w x ≤ degree ω x * c := by
  unfold laplacian degree bondIndicator
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ : ω (x, i) = true → w x - w (x + unitVec i) ≤ c := fun hω =>
    h _ ⟨i, Or.inl ⟨rfl, hω⟩⟩
  have h₂ : ω (x - unitVec i, i) = true → w x - w (x - unitVec i) ≤ c := fun hω =>
    h _ ⟨i, Or.inr ⟨(sub_add_cancel x _).symm, hω⟩⟩
  split_ifs with hω₁ hω₂ hω₂
  · linarith [h₁ hω₁, h₂ hω₂]
  · linarith [h₁ hω₁]
  · linarith [h₂ hω₂]
  · simp

/-! ### Topplings that avoid a vertex -/

section Avoid

variable {η : Site d → ℤ} {ys : List (Site d)} {y z : Site d}

/-- A vertex that does not topple along `ys` does not lose grains. -/
theorem le_finalConfig_apply_of_notMem (hz : z ∉ ys) : η z ≤ finalConfig ω η ys z := by
  have := laplacian_apply_nonpos (ω := ω) (w := fun x => (firingCount ys x : ℤ))
    (fun _ => Nat.cast_nonneg _) (by rw [Nat.cast_eq_zero, firingCount_eq_zero_iff]; exact hz)
  rw [finalConfig, Pi.sub_apply]
  linarith

/-- A vertex that does not topple along `ys` gains at least one grain when one of its open
neighbors topples along `ys`. -/
theorem add_one_le_finalConfig_apply (hz : z ∉ ys) (hy : y ∈ ys) (hzy : OpenAdj ω z y) :
    η z + 1 ≤ finalConfig ω η ys z := by
  have := laplacian_apply_le_neg (ω := ω) (w := fun x => (firingCount ys x : ℤ))
    (fun _ => Nat.cast_nonneg _)
    (by rw [Nat.cast_eq_zero, firingCount_eq_zero_iff]; exact hz) hzy
  have hy' : (1 : ℤ) ≤ firingCount ys y := by exact_mod_cast firingCount_pos_iff.2 hy
  rw [finalConfig, Pi.sub_apply]
  linarith

end Avoid

/-- Every element of a list has a last occurrence. -/
private theorem exists_eq_append_cons_notMem {α : Type*} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ s t, l = s ++ a :: t ∧ a ∉ t
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
    by_cases ha : a ∈ l
    · obtain ⟨s, t, rfl, hat⟩ := exists_eq_append_cons_notMem ha
      exact ⟨b :: s, t, rfl, hat⟩
    · obtain rfl : a = b := (List.mem_cons.1 h).resolve_right ha
      exact ⟨[], l, rfl, ha⟩

/-! ### Odometers -/

section Odometer

variable {o : Site d} {n : ℕ} {u : Site d → ℕ} {x y : Site d}

/-- Every vertex that topples lies in the infinite cluster. -/
theorem IsOdometer.mem_infiniteCluster_of_pos (hu : IsOdometer ω o n u) (hx : 0 < u x) :
    x ∈ infiniteCluster ω := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact hxs.mem_infiniteCluster (firingCount_pos_iff.1 hx)

/-- If `x` topples but ends with no grain, then every open neighbor of `x` ends with at least one
grain. After the last toppling of `x`, no open neighbor of `x` topples, so each keeps the grain it
received from `x`. -/
theorem IsOdometer.one_le_heights_of_openAdj (hu : IsOdometer ω o n u) (hux : 0 < u x)
    (hsx : heights ω o n u x = 0) (hxy : OpenAdj ω x y) : 1 ≤ heights ω o n u y := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  obtain ⟨as, bs, rfl, hxbs⟩ := exists_eq_append_cons_notMem (firingCount_pos_iff.1 hux)
  obtain ⟨has, hbs⟩ := isLegalSequence_append.1 hxs
  have hcan := (isLegalSequence_cons.1 hbs).1
  rw [heights_firingCount, finalConfig_append, finalConfig_cons] at hsx ⊢
  -- The sandpile `η₁` right after the last toppling of `x`.
  set η₀ := finalConfig ω (pointMass o n) as
  set η₁ := fire ω x η₀
  have h₀ : ∀ z, 0 ≤ η₀ z := has.finalConfig_nonneg (pointMass_nonneg o n)
  have hη₁x : 0 ≤ η₁ x := fire_nonneg h₀ hcan x
  have hη₁y : 1 ≤ η₁ y := by linarith [add_one_le_fire_apply η₀ hxy.symm, h₀ y]
  have hybs : y ∉ bs := fun hy => by
    linarith [add_one_le_finalConfig_apply (η := η₁) hxbs hy hxy]
  linarith [le_finalConfig_apply_of_notMem (ω := ω) (η := η₁) hybs]

/-- Every vertex that topples ends with a grain, or has an open neighbor that does. -/
theorem IsOdometer.exists_heights_pos_of_pos (hu : IsOdometer ω o n u) (hux : 0 < u x) :
    0 < heights ω o n u x ∨ ∃ y, OpenAdj ω x y ∧ 0 < heights ω o n u y := by
  rcases (hu.heights_nonneg x).lt_or_eq with h | h
  · exact Or.inl h
  · obtain ⟨y, hy⟩ := exists_openAdj_of_mem_infiniteCluster (hu.mem_infiniteCluster_of_pos hux)
    exact Or.inr ⟨y, hy, hu.one_le_heights_of_openAdj hux h.symm hy⟩

/-- A vertex with a grain at the end is `o`, or it topples, or one of its open neighbors
topples. -/
theorem exists_pos_of_heights_pos (hx : 0 < heights ω o n u x) :
    0 < u x ∨ x = o ∨ ∃ y, OpenAdj ω x y ∧ 0 < u y := by
  by_cases hxo : x = o
  · exact Or.inr (Or.inl hxo)
  by_cases hux : 0 < u x
  · exact Or.inl hux
  refine Or.inr (Or.inr ?_)
  by_contra hne
  have hL : laplacian ω (fun z => (u z : ℤ)) x = 0 := by
    refine laplacian_apply_eq_zero (by rw [Nat.cast_eq_zero]; omega) fun z hz => ?_
    have : ¬ 0 < u z := fun h => hne ⟨z, hz, h⟩
    rw [Nat.cast_eq_zero]
    omega
  rw [heights, Pi.sub_apply, pointMass_apply_of_ne hxo, hL, sub_zero] at hx
  exact lt_irrefl 0 hx

/-- The inequality (4.2). Let `s` be the stabilization and `w = u + s / (2 d + 1)`. At every
vertex `x ≠ o` with `w x > 0`, `Δ w x ≥ 1 / (2 d + 1)`.

Away from `o`, `Δ u = s`, so `Δ w x = s x + Δ s x / (2 d + 1)`. If `s x > 0`, then
`Δ s x ≥ -2 d s x` since `s ≥ 0`, and `Δ w x ≥ s x / (2 d + 1)`. If `s x = 0`, then `x` topples
and its open neighbors end with a grain (`IsOdometer.one_le_heights_of_openAdj`), so
`Δ w x ≥ degree ω x / (2 d + 1)`. -/
theorem IsOdometer.inv_le_neg_laplacian (hu : IsOdometer ω o n u) (hxo : x ≠ o)
    (hw : 0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x) :
    (2 * d + 1 : ℝ)⁻¹ ≤
      -laplacian ω (fun y => (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) x := by
  set s := heights ω o n u with hs
  set c : ℝ := (2 * d + 1 : ℝ)⁻¹
  have hD : (0 : ℝ) < 2 * d + 1 := by positivity
  have hc₀ : 0 ≤ c := inv_nonneg.2 hD.le
  have hcD : c * (2 * d + 1) = 1 := inv_mul_cancel₀ hD.ne'
  have hs₀ : ∀ z, 0 ≤ s z := hu.heights_nonneg
  -- Away from `o`, `Δ u = s`.
  have hLu : laplacian ω (fun y => (u y : ℤ)) x = -s x := by
    rw [hs, heights, Pi.sub_apply, pointMass_apply_of_ne hxo, zero_sub, neg_neg]
  have hL : laplacian ω (fun y => (u y : ℝ) + c * s y) x =
      -(s x : ℝ) + c * ((laplacian ω s x : ℤ) : ℝ) := by
    have : laplacian ω (fun y => (u y : ℝ) + c * s y) x =
        ((laplacian ω (fun y => (u y : ℤ)) x : ℤ) : ℝ) + c * ((laplacian ω s x : ℤ) : ℝ) := by
      simp only [laplacian]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [this, hLu, Int.cast_neg]
  rw [hL]
  rcases (hs₀ x).lt_or_eq with hpos | hzero
  · -- If `s x > 0`, the term `s x` dominates.
    have hle : laplacian ω s x ≤ degree ω x * s x :=
      laplacian_apply_le_degree_mul fun y _ => by linarith [hs₀ y]
    have hdeg : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast degree_le ω x
    have h₁ : laplacian ω s x ≤ 2 * d * s x :=
      hle.trans (mul_le_mul_of_nonneg_right hdeg (hs₀ x))
    have h₁' : ((laplacian ω s x : ℤ) : ℝ) ≤ 2 * d * s x := by exact_mod_cast h₁
    have hsx : (1 : ℝ) ≤ s x := by exact_mod_cast (show (1 : ℤ) ≤ s x by omega)
    have key : -(-(s x : ℝ) + c * ((laplacian ω s x : ℤ) : ℝ)) =
        c * ((2 * d + 1) * s x - ((laplacian ω s x : ℤ) : ℝ)) := by
      rw [mul_sub, ← mul_assoc, hcD, one_mul]
      ring
    rw [key]
    exact le_mul_of_one_le_right hc₀ (by linarith)
  · -- If `s x = 0`, then `x` topples and all its open neighbors end with a grain.
    have hux : 0 < u x := by
      rw [← hzero] at hw
      simpa using hw
    have hle : laplacian ω s x ≤ degree ω x * (-1) :=
      laplacian_apply_le_degree_mul fun y hy => by
        linarith [hu.one_le_heights_of_openAdj hux hzero.symm hy]
    have hdeg : (1 : ℤ) ≤ degree ω x := by
      exact_mod_cast one_le_degree (hu.mem_infiniteCluster_of_pos hux)
    have h₁ : ((laplacian ω s x : ℤ) : ℝ) ≤ -1 := by
      have : laplacian ω s x ≤ -1 := by linarith
      exact_mod_cast this
    rw [← hzero, Int.cast_zero, neg_zero, zero_add, ← mul_neg]
    exact le_mul_of_one_le_right hc₀ (by linarith)

end Odometer

end SandpileBall

end

end Papers.sandpile_density
