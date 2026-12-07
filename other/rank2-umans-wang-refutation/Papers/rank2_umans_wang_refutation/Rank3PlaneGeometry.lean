module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

import Papers.rank2_umans_wang_refutation.SharpFiniteLatticePacking
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Discrete 3D Plane-Section Packing, Line Geometry, and Kernel Image Collapse

This internal helper module provides the discrete 3D geometry primitives for the 4-band nested
rank-3 Umans-Wang refutation:

* `Papers.rank2_umans_wang_refutation.IsPrimVec3`, `exists_primVec3_of_ne_zero`,
  `exists_bezout_primVec3`, `cross3_eq_smul_normal_of_onPlane3`, and `exists_plane_of_coplanar3`.
* `Papers.rank2_umans_wang_refutation.planeSection_noncollinear_card_mul_dvd_le` and
  `planeSection_noncollinear_card_mul_max_le`: sharp constant-4 3D plane-section packing bounds
  `|S| * max (|n₁| * L₁, |n₂| * L₂, |n₃| * L₃) ≤ 4 * (L₁ * L₂ * L₃)` via
  `SharpFiniteLatticePacking.noncollinear_card_mul_le_four_of_dvd_det2`.
* `Papers.rank2_umans_wang_refutation.line3_box_geometry` and `card_collinear3_le_max`: 3D
  primitive-line parameterization on `[0, L₁) × [0, L₂) × [0, L₃)`.
* `Papers.rank2_umans_wang_refutation.card_image_3d_le_of_kernel_vec` and
  `card_image_3d_le_of_parallel_normal`: 3D kernel-periodicity and parallel-normal image bounds.
-/

public section

namespace Papers.rank2_umans_wang_refutation

/-! ### 1. 3D Integer Vector Algebra and Primitive Planes -/

/-- The 3D discrete integer box `[0, L₁) × [0, L₂) × [0, L₃)`. -/
abbrev box3 (L₁ L₂ L₃ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range L₁ ×ˢ (Finset.range L₂ ×ˢ Finset.range L₃)

/-- Dot product in `ℤ³`. -/
abbrev dot3 (a v : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * v.1 + a.2.1 * v.2.1 + a.2.2 * v.2.2

/-- Cross product in `ℤ³`. -/
abbrev cross3 (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- Integer difference vector `v - u` in `ℤ³` for `u, v ∈ ℕ³`. -/
abbrev diff3 (u v : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((v.1 : ℤ) - u.1, (v.2.1 : ℤ) - u.2.1, (v.2.2 : ℤ) - u.2.2)

/-- Six times the signed volume of the tetrahedron `(u₀, u₁, u₂, u₃)` in `ℤ³`. -/
abbrev det3 (u₀ u₁ u₂ u₃ : ℕ × ℕ × ℕ) : ℤ :=
  dot3 (cross3 (diff3 u₀ u₁) (diff3 u₀ u₂)) (diff3 u₀ u₃)

/-- Canonical primitive integer vector in `ℤ³`: `gcd(|v₁|, |v₂|, |v₃|) = 1` with
lexicographically positive orientation. -/
@[expose] def IsPrimVec3 (v : ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) = 1 ∧
    (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2.1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2))

/-- Plane incidence predicate `n · u = d` for `u ∈ ℕ³`. -/
abbrev onPlane3 (n : ℤ × ℤ × ℤ) (d : ℤ) (u : ℕ × ℕ × ℕ) : Prop :=
  n.1 * (u.1 : ℤ) + n.2.1 * (u.2.1 : ℤ) + n.2.2 * (u.2.2 : ℤ) = d

/-- A finite subset of `ℕ³` is non-collinear if it contains three points with nonzero edge cross
product. -/
abbrev IsNonCollinear3 (S : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, cross3 (diff3 u v) (diff3 u w) ≠ (0, 0, 0)

/-- A finite subset of `ℕ³` is non-coplanar (3D full-dimensional) if it contains four points with
nonzero tetrahedral determinant. -/
abbrev IsNonCoplanar3 (S : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∃ u₀ ∈ S, ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∃ u₃ ∈ S, det3 u₀ u₁ u₂ u₃ ≠ 0

/-- Every nonzero vector `v ∈ ℤ³` is a nonzero integer multiple of a canonical primitive vector
`w ∈ ℤ³`. -/
theorem exists_primVec3_of_ne_zero {v : ℤ × ℤ × ℤ} (hv : v ≠ (0, 0, 0)) :
    ∃ w : ℤ × ℤ × ℤ, IsPrimVec3 w ∧
      ∃ s : ℤ, s ≠ 0 ∧ v.1 = s * w.1 ∧ v.2.1 = s * w.2.1 ∧ v.2.2 = s * w.2.2 := by
  set g : ℕ := Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have h1 : v.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have h23 : Nat.gcd v.2.1.natAbs v.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    have h2 : v.2.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).1
    have h3 : v.2.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h23).2
    exact hv (Prod.ext (Int.natAbs_eq_zero.mp h1)
      (Prod.ext (Int.natAbs_eq_zero.mp h2) (Int.natAbs_eq_zero.mp h3)))
  have hd1 : (g : ℤ) ∣ v.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (g : ℤ) ∣ v.2.1 :=
    Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hd3 : (g : ℤ) ∣ v.2.2 :=
    Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  set q₁ := v.1 / (g : ℤ); set q₂ := v.2.1 / (g : ℤ); set q₃ := v.2.2 / (g : ℤ)
  have hm1 : (g : ℤ) * q₁ = v.1 := Int.mul_ediv_cancel' hd1
  have hm2 : (g : ℤ) * q₂ = v.2.1 := Int.mul_ediv_cancel' hd2
  have hm3 : (g : ℤ) * q₃ = v.2.2 := Int.mul_ediv_cancel' hd3
  have hgcd_q : Nat.gcd q₁.natAbs (Nat.gcd q₂.natAbs q₃.natAbs) = 1 := by
    set d := Nat.gcd q₁.natAbs (Nat.gcd q₂.natAbs q₃.natAbs)
    have h1 : g * d ∣ v.1.natAbs := by
      have : ((g * d : ℕ) : ℤ) ∣ v.1 := by
        rw [Nat.cast_mul, ← hm1]
        exact mul_dvd_mul_left (g : ℤ) (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      exact Int.ofNat_dvd_left.mp this
    have h2 : g * d ∣ v.2.1.natAbs := by
      have : ((g * d : ℕ) : ℤ) ∣ v.2.1 := by
        rw [Nat.cast_mul, ← hm2]
        exact mul_dvd_mul_left (g : ℤ)
          (Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
      exact Int.ofNat_dvd_left.mp this
    have h3 : g * d ∣ v.2.2.natAbs := by
      have : ((g * d : ℕ) : ℤ) ∣ v.2.2 := by
        rw [Nat.cast_mul, ← hm3]
        exact mul_dvd_mul_left (g : ℤ)
          (Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
      exact Int.ofNat_dvd_left.mp this
    rcases Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3) with ⟨k, hk⟩
    exact Nat.dvd_one.mp ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos (by
      change g = g * d * k at hk; linarith : g * (d * k) = g * 1)).symm⟩
  have hq_ne : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, mul_zero] at hm1; rw [h0.2.1, mul_zero] at hm2; rw [h0.2.2, mul_zero] at hm3
    exact hv (Prod.ext hm1.symm (Prod.ext hm2.symm hm3.symm))
  by_cases hpos : 0 < q₁ ∨ (q₁ = 0 ∧ 0 < q₂) ∨ (q₁ = 0 ∧ q₂ = 0 ∧ 0 < q₃)
  · exact ⟨(q₁, q₂, q₃), ⟨hgcd_q, hpos⟩, (g : ℤ), by omega,
      hm1.symm, hm2.symm, hm3.symm⟩
  · refine ⟨(-q₁, -q₂, -q₃), ⟨by simpa only [Int.natAbs_neg] using hgcd_q, ?_⟩,
      -(g : ℤ), by omega, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩
    dsimp only; omega

/-- Bezout representation for a primitive integer vector in `ℤ³`. -/
theorem exists_bezout_primVec3 {n : ℤ × ℤ × ℤ} (hn : IsPrimVec3 n) :
    ∃ x y z : ℤ, x * n.1 + y * n.2.1 + z * n.2.2 = 1 := by
  set g₂₃ : ℕ := Nat.gcd n.2.1.natAbs n.2.2.natAbs
  have h1 : (1 : ℤ) = (n.1.natAbs : ℤ) * Nat.gcdA n.1.natAbs g₂₃ +
      (g₂₃ : ℤ) * Nat.gcdB n.1.natAbs g₂₃ := by
    have := Nat.gcd_eq_gcd_ab n.1.natAbs g₂₃
    rw [hn.1] at this; exact_mod_cast this
  have h2 : (g₂₃ : ℤ) = (n.2.1.natAbs : ℤ) * Nat.gcdA n.2.1.natAbs n.2.2.natAbs +
      (n.2.2.natAbs : ℤ) * Nat.gcdB n.2.1.natAbs n.2.2.natAbs :=
    Nat.gcd_eq_gcd_ab n.2.1.natAbs n.2.2.natAbs
  have hs : ∀ a : ℤ, ∃ ε : ℤ, (a.natAbs : ℤ) = ε * a := fun a ↦
    if ha : 0 ≤ a then ⟨1, by rw [Int.natAbs_of_nonneg ha]; ring⟩
    else ⟨-1, by rw [Int.ofNat_natAbs_of_nonpos (by omega)]; ring⟩
  obtain ⟨ε₁, hε₁⟩ := hs n.1
  obtain ⟨ε₂, hε₂⟩ := hs n.2.1
  obtain ⟨ε₃, hε₃⟩ := hs n.2.2
  refine ⟨ε₁ * Nat.gcdA n.1.natAbs g₂₃,
    ε₂ * Nat.gcdA n.2.1.natAbs n.2.2.natAbs * Nat.gcdB n.1.natAbs g₂₃,
    ε₃ * Nat.gcdB n.2.1.natAbs n.2.2.natAbs * Nat.gcdB n.1.natAbs g₂₃, ?_⟩
  rw [h2] at h1
  linear_combination -h1 - Nat.gcdA n.1.natAbs g₂₃ * hε₁ -
    Nat.gcdA n.2.1.natAbs n.2.2.natAbs * Nat.gcdB n.1.natAbs g₂₃ * hε₂ -
    Nat.gcdB n.2.1.natAbs n.2.2.natAbs * Nat.gcdB n.1.natAbs g₂₃ * hε₃

/-- Any three points on a primitive plane `Π(n, d)` have edge cross product equal to an integer
multiple `g * n` of the primitive normal `n`. -/
theorem cross3_eq_smul_normal_of_onPlane3 {n : ℤ × ℤ × ℤ} {d : ℤ}
    {u v w : ℕ × ℕ × ℕ}
    (hn : IsPrimVec3 n) (hu : onPlane3 n d u) (hv : onPlane3 n d v) (hw : onPlane3 n d w) :
    ∃ g : ℤ, cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) := by
  set c := cross3 (diff3 u v) (diff3 u w)
  have hdv : n.1 * ((v.1 : ℤ) - u.1) + n.2.1 * ((v.2.1 : ℤ) - u.2.1) +
      n.2.2 * ((v.2.2 : ℤ) - u.2.2) = 0 := by unfold onPlane3 at hu hv; linarith
  have hdw : n.1 * ((w.1 : ℤ) - u.1) + n.2.1 * ((w.2.1 : ℤ) - u.2.1) +
      n.2.2 * ((w.2.2 : ℤ) - u.2.2) = 0 := by unfold onPlane3 at hu hw; linarith
  have h12 : n.1 * c.2.1 = n.2.1 * c.1 := by
    dsimp only [c, cross3, diff3]
    linear_combination -((w.2.2 : ℤ) - u.2.2) * hdv + ((v.2.2 : ℤ) - u.2.2) * hdw
  have h13 : n.1 * c.2.2 = n.2.2 * c.1 := by
    dsimp only [c, cross3, diff3]
    linear_combination ((w.2.1 : ℤ) - u.2.1) * hdv - ((v.2.1 : ℤ) - u.2.1) * hdw
  have h23 : n.2.1 * c.2.2 = n.2.2 * c.2.1 := by
    dsimp only [c, cross3, diff3]
    linear_combination -((w.1 : ℤ) - u.1) * hdv + ((v.1 : ℤ) - u.1) * hdw
  obtain ⟨x, y, z, hbez⟩ := exists_bezout_primVec3 hn
  refine ⟨x * c.1 + y * c.2.1 + z * c.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · linear_combination -c.1 * hbez - y * h12 - z * h13
  · linear_combination -c.2.1 * hbez + x * h12 - z * h23
  · linear_combination -c.2.2 * hbez + x * h13 + y * h23

/-- Every coplanar non-collinear subset of `ℕ³` lies on a primitive integer plane `Π(n, d)`. -/
theorem exists_plane_of_coplanar3 {S : Finset (ℕ × ℕ × ℕ)}
    (hnc : IsNonCollinear3 S) (hcop : ¬ IsNonCoplanar3 S) :
    ∃ (n : ℤ × ℤ × ℤ) (d : ℤ), IsPrimVec3 n ∧ ∀ u ∈ S, onPlane3 n d u := by
  obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hcr⟩ := hnc
  obtain ⟨n, hprim, s, hs_ne, hs1, hs2, hs3⟩ := exists_primVec3_of_ne_zero hcr
  refine ⟨n, n.1 * (u₀.1 : ℤ) + n.2.1 * (u₀.2.1 : ℤ) + n.2.2 * (u₀.2.2 : ℤ),
    hprim, fun u hu ↦ ?_⟩
  have hdet0 : det3 u₀ u₁ u₂ u = 0 := by
    by_contra hnz; exact hcop ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, u, hu, hnz⟩
  have hmul : s * (n.1 * ((u.1 : ℤ) - u₀.1) + n.2.1 * ((u.2.1 : ℤ) - u₀.2.1) +
      n.2.2 * ((u.2.2 : ℤ) - u₀.2.2)) = 0 := by
    have : det3 u₀ u₁ u₂ u = s * (n.1 * ((u.1 : ℤ) - u₀.1) +
        n.2.1 * ((u.2.1 : ℤ) - u₀.2.1) + n.2.2 * ((u.2.2 : ℤ) - u₀.2.2)) := by
      unfold det3 dot3; rw [hs1, hs2, hs3]; ring
    linarith
  have h0 := (mul_eq_zero.mp hmul).resolve_left hs_ne
  unfold onPlane3; linarith

/-! ### 2. Sharp Constant-4 3D Plane-Section Packing -/

/-- **Sharp Constant-4 3D Plane-Section Packing with Extra Triangle Divisor `q`:**
If `S ⊆ box3 L₁ L₂ L₃` is non-collinear on a primitive plane `Π(n, d)` and every
triangle `(u, v, w)` in `S` has `(q : ℤ) ∣ g` (where `(v - u) × (w - u) = g * n`), then
`|S| * (|n₁| * q) ≤ 4 * (L₂ * L₃)`, `|S| * (|n₂| * q) ≤ 4 * (L₁ * L₃)`, and
`|S| * (|n₃| * q) ≤ 4 * (L₁ * L₂)`. -/
theorem planeSection_noncollinear_card_mul_dvd_le {L₁ L₂ L₃ q : ℕ}
    {n : ℤ × ℤ × ℤ} {d : ℤ} {S : Finset (ℕ × ℕ × ℕ)}
    (hS : S ⊆ box3 L₁ L₂ L₃) (hn : IsPrimVec3 n) (hon : ∀ u ∈ S, onPlane3 n d u)
    (hnc : IsNonCollinear3 S)
    (hq : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ g : ℤ,
      cross3 (diff3 u v) (diff3 u w) = (g * n.1, g * n.2.1, g * n.2.2) → (q : ℤ) ∣ g) :
    S.card * (n.1.natAbs * q) ≤ 4 * (L₂ * L₃) ∧
      S.card * (n.2.1.natAbs * q) ≤ 4 * (L₁ * L₃) ∧
      S.card * (n.2.2.natAbs * q) ≤ 4 * (L₁ * L₂) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, w₀, hw₀, hcr₀⟩ := hnc
  obtain ⟨g₀, hg₀⟩ :=
    cross3_eq_smul_normal_of_onPlane3 hn (hon u₀ hu₀) (hon v₀ hv₀) (hon w₀ hw₀)
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hcr₀ (by rw [hg₀, h0]; simp)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : n.1 = 0
    · simp [h1]
    · let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun u ↦ (u.2.1, u.2.2)
      have hinj : Set.InjOn proj (S : Set _) := fun u hu v hv heq ↦ by
        have h2 := congrArg Prod.fst heq; have h3 := congrArg Prod.snd heq
        have hu' := hon u hu; have hv' := hon v hv
        unfold onPlane3 at hu' hv'; dsimp only [proj] at h2 h3
        have : n.1 * ((u.1 : ℤ) - v.1) = 0 := by rw [h2, h3] at hu'; linarith
        have h1eq : u.1 = v.1 := by have := (mul_eq_zero.mp this).resolve_left h1; omega
        exact Prod.ext h1eq (Prod.ext h2 h3)
      have hsub : S.image proj ⊆ Finset.range L₂ ×ˢ Finset.range L₃ := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact (Finset.mem_product.mp (hS hu)).2
      have hnc_im : IsNonCollinear (S.image proj) := by
        refine ⟨proj u₀, Finset.mem_image_of_mem _ hu₀, proj v₀,
          Finset.mem_image_of_mem _ hv₀, proj w₀, Finset.mem_image_of_mem _ hw₀, ?_⟩
        have hdet : det2 (proj u₀) (proj v₀) (proj w₀) = g₀ * n.1 := by
          have := congrArg Prod.fst hg₀; simpa only [det2, proj, cross3, diff3] using this
        rw [hdet]; exact mul_ne_zero hg₀_ne h1
      have hdvd : ∀ a ∈ S.image proj, ∀ b ∈ S.image proj, ∀ c ∈ S.image proj,
          ((n.1.natAbs * q : ℕ) : ℤ) ∣ det2 a b c := by
        intro a ha b hb c hc
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        obtain ⟨g, hg⟩ :=
          cross3_eq_smul_normal_of_onPlane3 hn (hon u hu) (hon v hv) (hon w hw)
        have hdet : det2 (proj u) (proj v) (proj w) = g * n.1 := by
          have := congrArg Prod.fst hg; simpa only [det2, proj, cross3, diff3] using this
        rw [hdet, Nat.cast_mul, mul_comm (g : ℤ) n.1]
        exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) (hq u hu v hv w hw g hg)
      have hpack := noncollinear_card_mul_le_four_of_dvd_det2 hsub hnc_im hdvd
      rw [Finset.card_image_of_injOn hinj] at hpack
      refine hpack.trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  · by_cases h2 : n.2.1 = 0
    · simp [h2]
    · let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun u ↦ (u.2.2, u.1)
      have hinj : Set.InjOn proj (S : Set _) := fun u hu v hv heq ↦ by
        have h3 := congrArg Prod.fst heq; have h1 := congrArg Prod.snd heq
        have hu' := hon u hu; have hv' := hon v hv
        unfold onPlane3 at hu' hv'; dsimp only [proj] at h1 h3
        have : n.2.1 * ((u.2.1 : ℤ) - v.2.1) = 0 := by rw [h1, h3] at hu'; linarith
        have h2eq : u.2.1 = v.2.1 := by have := (mul_eq_zero.mp this).resolve_left h2; omega
        exact Prod.ext h1 (Prod.ext h2eq h3)
      have hsub : S.image proj ⊆ Finset.range L₃ ×ˢ Finset.range L₁ := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        rcases Finset.mem_product.mp (hS hu) with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨_, h3⟩
        exact Finset.mem_product.mpr ⟨h3, h1⟩
      have hnc_im : IsNonCollinear (S.image proj) := by
        refine ⟨proj u₀, Finset.mem_image_of_mem _ hu₀, proj v₀,
          Finset.mem_image_of_mem _ hv₀, proj w₀, Finset.mem_image_of_mem _ hw₀, ?_⟩
        have hdet : det2 (proj u₀) (proj v₀) (proj w₀) = g₀ * n.2.1 := by
          have := congrArg (fun p ↦ p.2.1) hg₀
          simpa only [det2, proj, cross3, diff3] using this
        rw [hdet]; exact mul_ne_zero hg₀_ne h2
      have hdvd : ∀ a ∈ S.image proj, ∀ b ∈ S.image proj, ∀ c ∈ S.image proj,
          ((n.2.1.natAbs * q : ℕ) : ℤ) ∣ det2 a b c := by
        intro a ha b hb c hc
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        obtain ⟨g, hg⟩ :=
          cross3_eq_smul_normal_of_onPlane3 hn (hon u hu) (hon v hv) (hon w hw)
        have hdet : det2 (proj u) (proj v) (proj w) = g * n.2.1 := by
          have := congrArg (fun p ↦ p.2.1) hg
          simpa only [det2, proj, cross3, diff3] using this
        rw [hdet, Nat.cast_mul, mul_comm (g : ℤ) n.2.1]
        exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) (hq u hu v hv w hw g hg)
      have hpack := noncollinear_card_mul_le_four_of_dvd_det2 hsub hnc_im hdvd
      rw [Finset.card_image_of_injOn hinj] at hpack
      refine hpack.trans ?_
      rw [mul_comm L₁ L₃, mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  · by_cases h3 : n.2.2 = 0
    · simp [h3]
    · let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun u ↦ (u.1, u.2.1)
      have hinj : Set.InjOn proj (S : Set _) := fun u hu v hv heq ↦ by
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        have hu' := hon u hu; have hv' := hon v hv
        unfold onPlane3 at hu' hv'; dsimp only [proj] at h1 h2
        have : n.2.2 * ((u.2.2 : ℤ) - v.2.2) = 0 := by rw [h1, h2] at hu'; linarith
        have h3eq : u.2.2 = v.2.2 := by have := (mul_eq_zero.mp this).resolve_left h3; omega
        exact Prod.ext h1 (Prod.ext h2 h3eq)
      have hsub : S.image proj ⊆ Finset.range L₁ ×ˢ Finset.range L₂ := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        rcases Finset.mem_product.mp (hS hu) with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, _⟩
        exact Finset.mem_product.mpr ⟨h1, h2⟩
      have hnc_im : IsNonCollinear (S.image proj) := by
        refine ⟨proj u₀, Finset.mem_image_of_mem _ hu₀, proj v₀,
          Finset.mem_image_of_mem _ hv₀, proj w₀, Finset.mem_image_of_mem _ hw₀, ?_⟩
        have hdet : det2 (proj u₀) (proj v₀) (proj w₀) = g₀ * n.2.2 := by
          have := congrArg (fun p ↦ p.2.2) hg₀
          simpa only [det2, proj, cross3, diff3] using this
        rw [hdet]; exact mul_ne_zero hg₀_ne h3
      have hdvd : ∀ a ∈ S.image proj, ∀ b ∈ S.image proj, ∀ c ∈ S.image proj,
          ((n.2.2.natAbs * q : ℕ) : ℤ) ∣ det2 a b c := by
        intro a ha b hb c hc
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        obtain ⟨g, hg⟩ :=
          cross3_eq_smul_normal_of_onPlane3 hn (hon u hu) (hon v hv) (hon w hw)
        have hdet : det2 (proj u) (proj v) (proj w) = g * n.2.2 := by
          have := congrArg (fun p ↦ p.2.2) hg
          simpa only [det2, proj, cross3, diff3] using this
        rw [hdet, Nat.cast_mul, mul_comm (g : ℤ) n.2.2]
        exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) (hq u hu v hv w hw g hg)
      have hpack := noncollinear_card_mul_le_four_of_dvd_det2 hsub hnc_im hdvd
      rw [Finset.card_image_of_injOn hinj] at hpack
      refine hpack.trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))

/-- **Sharp Constant-4 3D Plane-Section Packing Bound:**
For any primitive plane `Π(n, d)` and non-collinear `S ⊆ box3 L₁ L₂ L₃` inside `Π(n, d)`,
`|S| * max (|n₁| * L₁, |n₂| * L₂, |n₃| * L₃) ≤ 4 * (L₁ * L₂ * L₃)`. -/
theorem planeSection_noncollinear_card_mul_max_le {L₁ L₂ L₃ : ℕ}
    {n : ℤ × ℤ × ℤ} {d : ℤ} {S : Finset (ℕ × ℕ × ℕ)}
    (hS : S ⊆ box3 L₁ L₂ L₃) (hn : IsPrimVec3 n) (hon : ∀ u ∈ S, onPlane3 n d u)
    (hnc : IsNonCollinear3 S) :
    S.card * max (n.1.natAbs * L₁) (max (n.2.1.natAbs * L₂) (n.2.2.natAbs * L₃)) ≤
      4 * (L₁ * L₂ * L₃) := by
  obtain ⟨h1, h2, h3⟩ := planeSection_noncollinear_card_mul_dvd_le (q := 1) hS hn hon hnc
    (fun _ _ _ _ _ _ _ _ ↦ one_dvd _)
  simp only [mul_one] at h1 h2 h3
  rw [mul_max, mul_max]
  refine max_le ?_ (max_le ?_ ?_)
  · calc S.card * (n.1.natAbs * L₁) = S.card * n.1.natAbs * L₁ := by ring
      _ ≤ 4 * (L₂ * L₃) * L₁ := Nat.mul_le_mul_right L₁ h1
      _ = 4 * (L₁ * L₂ * L₃) := by ring
  · calc S.card * (n.2.1.natAbs * L₂) = S.card * n.2.1.natAbs * L₂ := by ring
      _ ≤ 4 * (L₁ * L₃) * L₂ := Nat.mul_le_mul_right L₂ h2
      _ = 4 * (L₁ * L₂ * L₃) := by ring
  · calc S.card * (n.2.2.natAbs * L₃) = S.card * n.2.2.natAbs * L₃ := by ring
      _ ≤ 4 * (L₁ * L₂) * L₃ := Nat.mul_le_mul_right L₃ h3
      _ = 4 * (L₁ * L₂ * L₃) := by ring

/-! ### 3. 3D Primitive-Line Geometry and Kernel / Parallel Image Collapse -/

/-- 3D primitive-line geometry: every collinear `S ⊆ box3 L₁ L₂ L₃` (`|S| ≥ 2`) admits a
primitive direction `w ∈ ℤ³`, base point `u_min ∈ S`, length `k_max ≥ |S| - 1` with
`k_max * |w_j| < L_j`, an integer parameterization `u = u_min + k * w`, and an in-box unit step
`u_min + w ∈ box3 L₁ L₂ L₃`. -/
theorem line3_box_geometry {L₁ L₂ L₃ : ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    (hS : S ⊆ box3 L₁ L₂ L₃) (hcard : 2 ≤ S.card) (hcol : ¬ IsNonCollinear3 S) :
    ∃ (w : ℤ × ℤ × ℤ) (u_min : ℕ × ℕ × ℕ) (k_max : ℕ),
      IsPrimVec3 w ∧ u_min ∈ S ∧ S.card ≤ k_max + 1 ∧
      k_max * w.1.natAbs < L₁ ∧ k_max * w.2.1.natAbs < L₂ ∧ k_max * w.2.2.natAbs < L₃ ∧
      (∀ u ∈ S, ∃ k : ℕ, k ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (k : ℤ) * w.1 ∧
        (u.2.1 : ℤ) = u_min.2.1 + (k : ℤ) * w.2.1 ∧
        (u.2.2 : ℤ) = u_min.2.2 + (k : ℤ) * w.2.2) ∧
      (1 ≤ k_max → ∃ u_step ∈ box3 L₁ L₂ L₃,
        (u_step.1 : ℤ) = u_min.1 + w.1 ∧
        (u_step.2.1 : ℤ) = u_min.2.1 + w.2.1 ∧
        (u_step.2.2 : ℤ) = u_min.2.2 + w.2.2) := by
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hdiff_ne : diff3 a₀ a₁ ≠ (0, 0, 0) := fun h0 ↦ by
    have h1 : (a₁.1 : ℤ) - a₀.1 = 0 := congrArg Prod.fst h0
    have h2 : (a₁.2.1 : ℤ) - a₀.2.1 = 0 := congrArg (fun p ↦ p.2.1) h0
    have h3 : (a₁.2.2 : ℤ) - a₀.2.2 = 0 := congrArg (fun p ↦ p.2.2) h0
    exact hne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  obtain ⟨w, hprim, s, hs_ne, hs1, hs2, hs3⟩ := exists_primVec3_of_ne_zero hdiff_ne
  dsimp only [diff3] at hs1 hs2 hs3
  obtain ⟨bx, by_, bz, hbez⟩ := exists_bezout_primVec3 hprim
  have hparam_z : ∀ u ∈ S, ∀ v ∈ S, ∃ t : ℤ,
      (v.1 : ℤ) = u.1 + t * w.1 ∧
      (v.2.1 : ℤ) = u.2.1 + t * w.2.1 ∧
      (v.2.2 : ℤ) = u.2.2 + t * w.2.2 := by
    have hfrom : ∀ u ∈ S, ∃ t : ℤ,
        (u.1 : ℤ) = a₀.1 + t * w.1 ∧
        (u.2.1 : ℤ) = a₀.2.1 + t * w.2.1 ∧
        (u.2.2 : ℤ) = a₀.2.2 + t * w.2.2 := fun u hu ↦ by
      have hcr0 : cross3 (diff3 a₀ a₁) (diff3 a₀ u) = (0, 0, 0) := by
        by_contra hnz; exact hcol ⟨a₀, ha₀, a₁, ha₁, u, hu, hnz⟩
      have hc1 : s * (w.2.1 * ((u.2.2 : ℤ) - a₀.2.2) -
          w.2.2 * ((u.2.1 : ℤ) - a₀.2.1)) = 0 := by
        have h := congrArg Prod.fst hcr0; dsimp only [cross3, diff3] at h
        rw [hs2, hs3] at h; linarith
      have hc2 : s * (w.2.2 * ((u.1 : ℤ) - a₀.1) - w.1 * ((u.2.2 : ℤ) - a₀.2.2)) = 0 := by
        have h := congrArg (fun p ↦ p.2.1) hcr0; dsimp only [cross3, diff3] at h
        rw [hs3, hs1] at h; linarith
      have hc3 : s * (w.1 * ((u.2.1 : ℤ) - a₀.2.1) - w.2.1 * ((u.1 : ℤ) - a₀.1)) = 0 := by
        have h := congrArg (fun p ↦ p.2.2) hcr0; dsimp only [cross3, diff3] at h
        rw [hs1, hs2] at h; linarith
      have he1 := (mul_eq_zero.mp hc1).resolve_left hs_ne
      have he2 := (mul_eq_zero.mp hc2).resolve_left hs_ne
      have he3 := (mul_eq_zero.mp hc3).resolve_left hs_ne
      refine ⟨bx * ((u.1 : ℤ) - a₀.1) + by_ * ((u.2.1 : ℤ) - a₀.2.1) +
        bz * ((u.2.2 : ℤ) - a₀.2.2), ?_, ?_, ?_⟩
      · linear_combination -((u.1 : ℤ) - a₀.1) * hbez - by_ * he3 + bz * he2
      · linear_combination -((u.2.1 : ℤ) - a₀.2.1) * hbez + bx * he3 - bz * he1
      · linear_combination -((u.2.2 : ℤ) - a₀.2.2) * hbez - bx * he2 + by_ * he1
    intro u hu v hv
    obtain ⟨tu, hu1, hu2, hu3⟩ := hfrom u hu
    obtain ⟨tv, hv1, hv2, hv3⟩ := hfrom v hv
    exact ⟨tv - tu, by linarith, by linarith, by linarith⟩
  let coord : ℕ × ℕ × ℕ → ℕ := fun u ↦
    if w.1 ≠ 0 then u.1 else if w.2.1 ≠ 0 then u.2.1 else u.2.2
  have hcoord_t : ∀ u v : ℕ × ℕ × ℕ, ∀ t : ℤ,
      (v.1 : ℤ) = u.1 + t * w.1 → (v.2.1 : ℤ) = u.2.1 + t * w.2.1 →
      (v.2.2 : ℤ) = u.2.2 + t * w.2.2 → (coord u ≤ coord v ↔ 0 ≤ t) := by
    intro u v t h1 h2 h3
    dsimp only [coord]; split_ifs with hw1 hw2
    · have : 0 < w.1 := by rcases hprim.2 with h | ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · have : 0 < w.2.1 := by rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · have : 0 < w.2.2 := by rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  obtain ⟨u_min, hu_min, hmin⟩ :=
    Finset.exists_min_image S coord (Finset.card_pos.mp (by omega))
  obtain ⟨u_max, hu_max, hmax⟩ :=
    Finset.exists_max_image S coord (Finset.card_pos.mp (by omega))
  obtain ⟨t_max, htm1, htm2, htm3⟩ := hparam_z u_min hu_min u_max hu_max
  have htm_nn : 0 ≤ t_max := (hcoord_t u_min u_max t_max htm1 htm2 htm3).mp (hmin u_max hu_max)
  set k_max : ℕ := t_max.toNat
  have hk_eq : (k_max : ℤ) = t_max := Int.toNat_of_nonneg htm_nn
  rw [← hk_eq] at htm1 htm2 htm3
  have hparam : ∀ u ∈ S, ∃ k : ℕ, k ≤ k_max ∧
      (u.1 : ℤ) = u_min.1 + (k : ℤ) * w.1 ∧
      (u.2.1 : ℤ) = u_min.2.1 + (k : ℤ) * w.2.1 ∧
      (u.2.2 : ℤ) = u_min.2.2 + (k : ℤ) * w.2.2 := fun u hu ↦ by
    obtain ⟨t, ht1, ht2, ht3⟩ := hparam_z u_min hu_min u hu
    have ht_nn : 0 ≤ t := (hcoord_t u_min u t ht1 ht2 ht3).mp (hmin u hu)
    have ht_le : t ≤ k_max := by
      have := (hcoord_t u u_max ((k_max : ℤ) - t) (by linarith) (by linarith) (by linarith)).mp
        (hmax u hu)
      linarith
    exact ⟨t.toNat, by omega, by rw [Int.toNat_of_nonneg ht_nn]; exact ht1,
      by rw [Int.toNat_of_nonneg ht_nn]; exact ht2,
      by rw [Int.toNat_of_nonneg ht_nn]; exact ht3⟩
  have hcard_le : S.card ≤ k_max + 1 := by
    refine (Finset.card_le_card (t := (Finset.range (k_max + 1)).image (fun k : ℕ ↦
      ((u_min.1 + (k : ℤ) * w.1).toNat, (u_min.2.1 + (k : ℤ) * w.2.1).toNat,
        (u_min.2.2 + (k : ℤ) * w.2.2).toNat))) fun u hu ↦ ?_).trans
      (Finset.card_image_le.trans_eq (Finset.card_range _))
    obtain ⟨k, hk, h1, h2, h3⟩ := hparam u hu
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← h1, ← h2, ← h3]; simp
  rcases Finset.mem_product.mp (hS hu_min) with ⟨hmin1, hmin23⟩
  rcases Finset.mem_product.mp hmin23 with ⟨hmin2, hmin3⟩
  rcases Finset.mem_product.mp (hS hu_max) with ⟨hmax1, hmax23⟩
  rcases Finset.mem_product.mp hmax23 with ⟨hmax2, hmax3⟩
  rw [Finset.mem_range] at hmin1 hmin2 hmin3 hmax1 hmax2 hmax3
  have hbd1 : k_max * w.1.natAbs < L₁ := by
    have : k_max * w.1.natAbs = ((u_max.1 : ℤ) - u_min.1).natAbs := by
      rw [show (u_max.1 : ℤ) - u_min.1 = (k_max : ℤ) * w.1 by linarith, Int.natAbs_mul]; simp
    omega
  have hbd2 : k_max * w.2.1.natAbs < L₂ := by
    have : k_max * w.2.1.natAbs = ((u_max.2.1 : ℤ) - u_min.2.1).natAbs := by
      rw [show (u_max.2.1 : ℤ) - u_min.2.1 = (k_max : ℤ) * w.2.1 by linarith, Int.natAbs_mul]
      simp
    omega
  have hbd3 : k_max * w.2.2.natAbs < L₃ := by
    have : k_max * w.2.2.natAbs = ((u_max.2.2 : ℤ) - u_min.2.2).natAbs := by
      rw [show (u_max.2.2 : ℤ) - u_min.2.2 = (k_max : ℤ) * w.2.2 by linarith, Int.natAbs_mul]
      simp
    omega
  refine ⟨w, u_min, k_max, hprim, hu_min, hcard_le, hbd1, hbd2, hbd3, hparam, fun hk1 ↦ ?_⟩
  have hconv : ∀ (a b d L : ℤ), 0 ≤ a → a < L → 0 ≤ b → b < L →
      b = a + (k_max : ℤ) * d → 0 ≤ a + d ∧ a + d < L := by
    intro a b d L ha haL hb hbL hba
    by_cases hs : 0 ≤ d
    · have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k_max by exact_mod_cast hk1) hs; omega
    · have := mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ k_max by exact_mod_cast hk1)
        (show d ≤ 0 by omega); omega
  have hst1 := hconv u_min.1 u_max.1 w.1 L₁ (by omega) (by omega) (by omega) (by omega) htm1
  have hst2 := hconv u_min.2.1 u_max.2.1 w.2.1 L₂ (by omega) (by omega) (by omega) (by omega) htm2
  have hst3 := hconv u_min.2.2 u_max.2.2 w.2.2 L₃ (by omega) (by omega) (by omega) (by omega) htm3
  exact ⟨(((u_min.1 : ℤ) + w.1).toNat, ((u_min.2.1 : ℤ) + w.2.1).toNat,
      ((u_min.2.2 : ℤ) + w.2.2).toNat),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,
    Int.toNat_of_nonneg hst1.1, Int.toNat_of_nonneg hst2.1, Int.toNat_of_nonneg hst3.1⟩

/-- Every collinear `S ⊆ box3 L₁ L₂ L₃` has size at most `max L₁ (max L₂ L₃)`. -/
theorem card_collinear3_le_max {L₁ L₂ L₃ : ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    (hS : S ⊆ box3 L₁ L₂ L₃) (hcol : ¬ IsNonCollinear3 S) :
    S.card ≤ max L₁ (max L₂ L₃) := by
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨w, _, k_max, hprim, _, hle, hb1, hb2, hb3, _, _⟩ := line3_box_geometry hS h2 hcol
    rcases hprim.2 with h | ⟨_, h⟩ | ⟨_, _, h⟩
    · have : k_max < L₁ := by nlinarith [show 1 ≤ w.1.natAbs by omega]
      exact hle.trans (le_trans (by omega) (le_max_left _ _))
    · have : k_max < L₂ := by nlinarith [show 1 ≤ w.2.1.natAbs by omega]
      exact hle.trans (le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · have : k_max < L₃ := by nlinarith [show 1 ≤ w.2.2.natAbs by omega]
      exact hle.trans (le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · by_cases h0 : S.card = 0
    · omega
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have h1 := Finset.mem_range.mp (Finset.mem_product.mp (hS hu)).1
      exact le_trans (by omega) (le_max_left L₁ (max L₂ L₃))

/-- 3D kernel-periodicity image collapse: if `w ≠ (0, 0, 0)` satisfies `a · w = 0`, then the
image of `f(u) = c₀ + a · u` on `box3 L₁ L₂ L₃` has size at most
`|w₁| * L₂ * L₃ + L₁ * |w₂| * L₃ + L₁ * L₂ * |w₃|`. -/
theorem card_image_3d_le_of_kernel_vec {L₁ L₂ L₃ : ℕ} {c₀ : ℤ} {a w : ℤ × ℤ × ℤ}
    (hw : w ≠ (0, 0, 0)) (hker : dot3 a w = 0) :
    ((box3 L₁ L₂ L₃).image fun u ↦ c₀ + a.1 * (u.1 : ℤ) + a.2.1 * (u.2.1 : ℤ) +
      a.2.2 * (u.2.2 : ℤ)).card ≤
      w.1.natAbs * L₂ * L₃ + L₁ * w.2.1.natAbs * L₃ + L₁ * L₂ * w.2.2.natAbs := by
  classical
  set B := box3 L₁ L₂ L₃
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦
    c₀ + a.1 * (u.1 : ℤ) + a.2.1 * (u.2.1 : ℤ) + a.2.2 * (u.2.2 : ℤ)
  let inBox : ℤ → ℕ → Prop := fun x L ↦ 0 ≤ x ∧ x < (L : ℤ)
  set Border := B.filter fun u ↦
    ¬ (inBox ((u.1 : ℤ) - w.1) L₁ ∧ inBox ((u.2.1 : ℤ) - w.2.1) L₂ ∧
      inBox ((u.2.2 : ℤ) - w.2.2) L₃)
  have himg_sub : B.image f ⊆ Border.image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have hstep : ∀ n : ℕ, ∀ v ∈ B,
        (if w.1 ≠ 0 then (if 0 < w.1 then v.1 else L₁ - v.1)
         else if w.2.1 ≠ 0 then (if 0 < w.2.1 then v.2.1 else L₂ - v.2.1)
         else (if 0 < w.2.2 then v.2.2 else L₃ - v.2.2)) ≤ n →
        ∃ v' ∈ Border, f v' = f v := by
      intro n
      induction n with
      | zero =>
        intro v hv hle
        by_cases hbd : v ∈ Border
        · exact ⟨v, hbd, rfl⟩
        · exfalso
          have hnb : inBox ((v.1 : ℤ) - w.1) L₁ ∧ inBox ((v.2.1 : ℤ) - w.2.1) L₂ ∧
              inBox ((v.2.2 : ℤ) - w.2.2) L₃ := by
            by_contra h; exact hbd (Finset.mem_filter.mpr ⟨hv, h⟩)
          dsimp only [inBox] at hnb
          rcases Finset.mem_product.mp hv with ⟨hv1, hv23⟩
          rcases Finset.mem_product.mp hv23 with ⟨hv2, hv3⟩
          rw [Finset.mem_range] at hv1 hv2 hv3
          split_ifs at hle with h1 h1p h2 h2p h3p
          · omega
          · omega
          · omega
          · omega
          · omega
          · have : w.2.2 ≠ 0 := fun h0 ↦ hw (Prod.ext (not_ne_iff.mp h1)
              (Prod.ext (not_ne_iff.mp h2) h0))
            omega
      | succ m ih =>
        intro v hv hle
        by_cases hbd : v ∈ Border
        · exact ⟨v, hbd, rfl⟩
        · have hnb : inBox ((v.1 : ℤ) - w.1) L₁ ∧ inBox ((v.2.1 : ℤ) - w.2.1) L₂ ∧
              inBox ((v.2.2 : ℤ) - w.2.2) L₃ := by
            by_contra h; exact hbd (Finset.mem_filter.mpr ⟨hv, h⟩)
          dsimp only [inBox] at hnb
          set v₁ : ℕ × ℕ × ℕ :=
            (((v.1 : ℤ) - w.1).toNat, ((v.2.1 : ℤ) - w.2.1).toNat,
              ((v.2.2 : ℤ) - w.2.2).toNat)
          have h1e : (v₁.1 : ℤ) = (v.1 : ℤ) - w.1 := Int.toNat_of_nonneg hnb.1.1
          have h2e : (v₁.2.1 : ℤ) = (v.2.1 : ℤ) - w.2.1 := Int.toNat_of_nonneg hnb.2.1.1
          have h3e : (v₁.2.2 : ℤ) = (v.2.2 : ℤ) - w.2.2 := Int.toNat_of_nonneg hnb.2.2.1
          have hv₁B : v₁ ∈ B := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩⟩
          have hf_eq : f v₁ = f v := by
            dsimp only [f]; rw [h1e, h2e, h3e]; unfold dot3 at hker; linarith
          have hdec : (if w.1 ≠ 0 then (if 0 < w.1 then v₁.1 else L₁ - v₁.1)
              else if w.2.1 ≠ 0 then (if 0 < w.2.1 then v₁.2.1 else L₂ - v₁.2.1)
              else (if 0 < w.2.2 then v₁.2.2 else L₃ - v₁.2.2)) ≤ m := by
            split_ifs at hle ⊢ with h1 h1p h2 h2p h3p
            · omega
            · omega
            · omega
            · omega
            · omega
            · have : w.2.2 ≠ 0 := fun h0 ↦ hw (Prod.ext (not_ne_iff.mp h1)
                (Prod.ext (not_ne_iff.mp h2) h0))
              omega
          obtain ⟨v', hv', hfv'⟩ := ih v₁ hv₁B hdec
          exact ⟨v', hv', hfv'.trans hf_eq⟩
    obtain ⟨v', hv', hfv'⟩ := hstep _ u hu le_rfl
    exact Finset.mem_image.mpr ⟨v', hv', hfv'⟩
  have h1d : ∀ (L : ℕ) (d : ℤ),
      ((Finset.range L).filter fun (x : ℕ) ↦ ¬ inBox ((x : ℤ) - d) L).card ≤ d.natAbs := by
    intro L d
    by_cases hd : 0 ≤ d
    · refine (Finset.card_le_card (t := Finset.range d.natAbs) fun x hx ↦ ?_).trans_eq
        (Finset.card_range _)
      rcases Finset.mem_filter.mp hx with ⟨hxL, hnot⟩
      rw [Finset.mem_range] at hxL ⊢; dsimp only [inBox] at hnot; omega
    · refine (Finset.card_le_card
        (t := (Finset.range d.natAbs).image fun k ↦ L - 1 - k) fun x hx ↦ ?_).trans
        (Finset.card_image_le.trans_eq (Finset.card_range _))
      rcases Finset.mem_filter.mp hx with ⟨hxL, hnot⟩
      rw [Finset.mem_range] at hxL; dsimp only [inBox] at hnot
      exact Finset.mem_image.mpr ⟨L - 1 - x, Finset.mem_range.mpr (by omega), by omega⟩
  set S₁ := ((Finset.range L₁).filter fun (x : ℕ) ↦ ¬ inBox ((x : ℤ) - w.1) L₁) ×ˢ
    (Finset.range L₂ ×ˢ Finset.range L₃)
  set S₂ := Finset.range L₁ ×ˢ
    (((Finset.range L₂).filter fun (x : ℕ) ↦ ¬ inBox ((x : ℤ) - w.2.1) L₂) ×ˢ
      Finset.range L₃)
  set S₃ := Finset.range L₁ ×ˢ
    (Finset.range L₂ ×ˢ
      ((Finset.range L₃).filter fun (x : ℕ) ↦ ¬ inBox ((x : ℤ) - w.2.2) L₃))
  have hBsub : Border ⊆ S₁ ∪ S₂ ∪ S₃ := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huB, hnot⟩
    rcases Finset.mem_product.mp huB with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    by_cases c1 : inBox ((u.1 : ℤ) - w.1) L₁
    · by_cases c2 : inBox ((u.2.1 : ℤ) - w.2.1) L₂
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr
          ⟨h2, Finset.mem_filter.mpr ⟨h3, fun c3 ↦ hnot ⟨c1, c2, c3⟩⟩⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨h2, c2⟩, h3⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h1, c1⟩, Finset.mem_product.mpr ⟨h2, h3⟩⟩))
  calc (B.image f).card ≤ (Border.image f).card := Finset.card_le_card himg_sub
    _ ≤ Border.card := Finset.card_image_le
    _ ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hBsub
    _ ≤ S₁.card + S₂.card + S₃.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ w.1.natAbs * L₂ * L₃ + L₁ * w.2.1.natAbs * L₃ + L₁ * L₂ * w.2.2.natAbs := by
          simp only [S₁, S₂, S₃, Finset.card_product, Finset.card_range]
          have c1 := h1d L₁ w.1; have c2 := h1d L₂ w.2.1; have c3 := h1d L₃ w.2.2
          have hm1 : ((Finset.range L₁).filter fun (x : ℕ) ↦
              ¬ inBox ((x : ℤ) - w.1) L₁).card * (L₂ * L₃) ≤
              w.1.natAbs * L₂ * L₃ := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ c1
          have hm2 : L₁ * (((Finset.range L₂).filter fun (x : ℕ) ↦
              ¬ inBox ((x : ℤ) - w.2.1) L₂).card * L₃) ≤ L₁ * w.2.1.natAbs * L₃ := by
            rw [mul_assoc L₁]; exact Nat.mul_le_mul_left L₁ (Nat.mul_le_mul_right L₃ c2)
          have hm3 : L₁ * (L₂ * ((Finset.range L₃).filter fun (x : ℕ) ↦
              ¬ inBox ((x : ℤ) - w.2.2) L₃).card) ≤ L₁ * L₂ * w.2.2.natAbs := by
            rw [mul_assoc L₁]; exact Nat.mul_le_mul_left L₁ (Nat.mul_le_mul_left L₂ c3)
          omega

/-- Parallel-normal image collapse: if `a × n = 0` with `n ≠ (0, 0, 0)`, then `f(u)` depends
only on `n · u`, so `|(box3 L₁ L₂ L₃).image f| ≤ 1 + |n₁| * L₁ + |n₂| * L₂ + |n₃| * L₃`. -/
theorem card_image_3d_le_of_parallel_normal {L₁ L₂ L₃ : ℕ} {c₀ : ℤ}
    {a n : ℤ × ℤ × ℤ} (hn : n ≠ (0, 0, 0)) (hpar : cross3 a n = (0, 0, 0)) :
    ((box3 L₁ L₂ L₃).image fun u ↦ c₀ + a.1 * (u.1 : ℤ) + a.2.1 * (u.2.1 : ℤ) +
      a.2.2 * (u.2.2 : ℤ)).card ≤
      1 + n.1.natAbs * L₁ + n.2.1.natAbs * L₂ + n.2.2.natAbs * L₃ := by
  classical
  set B := box3 L₁ L₂ L₃
  let f : ℕ × ℕ × ℕ → ℤ := fun u ↦
    c₀ + a.1 * (u.1 : ℤ) + a.2.1 * (u.2.1 : ℤ) + a.2.2 * (u.2.2 : ℤ)
  let g : ℕ × ℕ × ℕ → ℤ := fun u ↦
    n.1 * (u.1 : ℤ) + n.2.1 * (u.2.1 : ℤ) + n.2.2 * (u.2.2 : ℤ)
  have hcr1 : a.2.1 * n.2.2 - a.2.2 * n.2.1 = 0 := congrArg Prod.fst hpar
  have hcr2 : a.2.2 * n.1 - a.1 * n.2.2 = 0 := congrArg (fun p ↦ p.2.1) hpar
  have hcr3 : a.1 * n.2.1 - a.2.1 * n.1 = 0 := congrArg (fun p ↦ p.2.2) hpar
  have hdet_eq : ∀ u v : ℕ × ℕ × ℕ, g u = g v → f u = f v := fun u v hgv ↦ by
    have hdiff : n.1 * ((u.1 : ℤ) - v.1) + n.2.1 * ((u.2.1 : ℤ) - v.2.1) +
        n.2.2 * ((u.2.2 : ℤ) - v.2.2) = 0 := by dsimp only [g] at hgv; linarith
    have hm1 : n.1 * (f u - f v) = 0 := by
      dsimp only [f]
      linear_combination a.1 * hdiff - ((u.2.1 : ℤ) - v.2.1) * hcr3 +
        ((u.2.2 : ℤ) - v.2.2) * hcr2
    have hm2 : n.2.1 * (f u - f v) = 0 := by
      dsimp only [f]
      linear_combination a.2.1 * hdiff + ((u.1 : ℤ) - v.1) * hcr3 -
        ((u.2.2 : ℤ) - v.2.2) * hcr1
    have hm3 : n.2.2 * (f u - f v) = 0 := by
      dsimp only [f]
      linear_combination a.2.2 * hdiff - ((u.1 : ℤ) - v.1) * hcr2 +
        ((u.2.1 : ℤ) - v.2.1) * hcr1
    have hne : n.1 ≠ 0 ∨ n.2.1 ≠ 0 ∨ n.2.2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hn (Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2))
    have h0 : f u - f v = 0 := by
      rcases hne with h | h | h
      · exact (mul_eq_zero.mp hm1).resolve_left h
      · exact (mul_eq_zero.mp hm2).resolve_left h
      · exact (mul_eq_zero.mp hm3).resolve_left h
    linarith
  have hcard_le : (B.image f).card ≤ (B.image g).card := by
    by_cases hE : B = ∅
    · simp [hE]
    obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    let lift : ℤ → ℤ := fun t ↦
      if ht : ∃ u ∈ B, g u = t then f (Classical.choose ht) else f u₀
    have hsub : B.image f ⊆ (B.image g).image lift := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      refine Finset.mem_image.mpr ⟨g u, Finset.mem_image_of_mem g hu, ?_⟩
      dsimp only [lift]
      split_ifs with h
      · exact hdet_eq _ u (Classical.choose_spec h).2
      · exact (h ⟨u, hu, rfl⟩).elim
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  set lo : ℤ :=
    (min n.1 0) * (L₁ : ℤ) + (min n.2.1 0) * (L₂ : ℤ) + (min n.2.2 0) * (L₃ : ℤ)
  set hi : ℤ :=
    (max n.1 0) * (L₁ : ℤ) + (max n.2.1 0) * (L₂ : ℤ) + (max n.2.2 0) * (L₃ : ℤ)
  have hg_sub : B.image g ⊆ Finset.Icc lo hi := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
    rcases Finset.mem_product.mp hu with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    rw [Finset.mem_range] at h1 h2 h3
    have hbd : ∀ (c : ℤ) (x L : ℕ), x < L →
        min c 0 * (L : ℤ) ≤ c * (x : ℤ) ∧ c * (x : ℤ) ≤ max c 0 * (L : ℤ) := by
      intro c x L hx
      by_cases hc : 0 ≤ c
      · rw [min_eq_right hc, max_eq_left hc, zero_mul]
        exact ⟨mul_nonneg hc (Nat.cast_nonneg x),
          mul_le_mul_of_nonneg_left (by exact_mod_cast hx.le) hc⟩
      · rw [min_eq_left (by omega : c ≤ 0), max_eq_right (by omega : c ≤ 0), zero_mul]
        exact ⟨mul_le_mul_of_nonpos_left (by exact_mod_cast hx.le) (by omega),
          mul_nonpos_of_nonpos_of_nonneg (by omega) (Nat.cast_nonneg x)⟩
    have b1 := hbd n.1 u.1 L₁ h1; have b2 := hbd n.2.1 u.2.1 L₂ h2
    have b3 := hbd n.2.2 u.2.2 L₃ h3
    exact Finset.mem_Icc.mpr ⟨by dsimp only [g, lo]; linarith, by dsimp only [g, hi]; linarith⟩
  have hlen : (Finset.Icc lo hi).card ≤
      1 + n.1.natAbs * L₁ + n.2.1.natAbs * L₂ + n.2.2.natAbs * L₃ := by
    rw [Int.card_Icc]
    have hdiff : ∀ c : ℤ, max c 0 - min c 0 = |c| := fun c ↦ by
      by_cases hc : 0 ≤ c
      · rw [max_eq_left hc, min_eq_right hc, sub_zero, abs_of_nonneg hc]
      · rw [max_eq_right (by omega), min_eq_left (by omega), zero_sub, abs_of_neg (by omega)]
    have hsum : hi + 1 - lo =
        ((1 + n.1.natAbs * L₁ + n.2.1.natAbs * L₂ + n.2.2.natAbs * L₃ : ℕ) : ℤ) := by
      dsimp only [hi, lo]; push_cast
      rw [← hdiff n.1, ← hdiff n.2.1, ← hdiff n.2.2]; ring
    rw [hsum, Int.toNat_natCast]
  exact hcard_le.trans ((Finset.card_le_card hg_sub).trans hlen)

end Papers.rank2_umans_wang_refutation

end
