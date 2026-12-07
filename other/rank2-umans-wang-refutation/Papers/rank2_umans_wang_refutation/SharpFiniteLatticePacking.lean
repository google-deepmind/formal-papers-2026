module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Constant-4 Finite Lattice Packing and Pair-Cover Bounds

This companion module implements the sharp finite lattice-packing refinement suggested by
`@itkraus` during PR #4 review, improving the constant in `noncollinear_card_mul_prime_le` and
`noncollinear_card_mul_coprime_le` from `25` down to the exact asymptotically sharp constant `4`
and weakening the coprimality hypothesis from `gcd(d, a₁) = 1` to `gcd(d, a₁, a₂) = 1` for all
composite moduli `d`:

* `Papers.rank2_umans_wang_refutation.dvd_det2_of_gcd_three_eq_one`: four-line Bezout identity
  showing `d ∣ det2 u v w` whenever `gcd(d, a₁, a₂) = 1` and `u, v, w ∈ B_d`.
* `Papers.rank2_umans_wang_refutation.noncollinear_sub_two_mul_le_of_dvd_det2` and
  `Papers.rank2_umans_wang_refutation.sharp_noncollinear_sub_two_mul_le`: elementary discrete
  monotone-chain proof of the sharp additive bound `(B_d.card - 2) * d ≤ 2 * (L₁ - 1) * (L₂ - 1)`.
* `Papers.rank2_umans_wang_refutation.sharp_noncollinear_card_mul_le`: sharp multiplicative bound
  `B_d.card * d ≤ 4 * (L₁ - 1) * (L₂ - 1) ≤ 4 * L₁ * L₂` for all moduli `d` with
  `gcd(d, a₁, a₂) = 1`, together with prime and coprime wrappers tightening `25` to `4`.
* `Papers.rank2_umans_wang_refutation.sharp_lattice_packing_witness` and
  `Papers.rank2_umans_wang_refutation.sharp_lattice_packing_constant_four_optimal`: explicit
  4-point sharpness family `x - w * y ≡ 1 (mod w * h + 1)` in `[0, w + 1] × [0, h + 1]` proving
  both constants `4` and `2` are asymptotically exact.
* `Papers.rank2_umans_wang_refutation.sharp_finite_pair_cover_bound` and
  `Papers.rank2_umans_wang_refutation.sharp_finite_pair_cover_bound_int`: exact finite pair-cover
  corollary `(V - 2 * K + 1) * p ≤ 2 * (K - 1) * (L₁ - 1) * (L₂ - 1)`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

/-! ### 1. Bezout Determinant Divisibility under `gcd(d, a₁, a₂) = 1` -/

/-- If `gcd(d, gcd(a₁, a₂)) = 1` and three points `u, v, w ∈ ℕ × ℕ` satisfy
`d ∣ c + a₁ * x + a₂ * y`, then `d ∣ det2 u v w`. Works for every modulus `d` (prime or
composite). -/
theorem dvd_det2_of_gcd_three_eq_one {d : ℕ} {c a₁ a₂ : ℤ} {u v w : ℕ × ℕ}
    (hgcd : Nat.gcd d (Int.gcd a₁ a₂) = 1)
    (hu : (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hv : (d : ℤ) ∣ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ))
    (hw : (d : ℤ) ∣ c + a₁ * (w.1 : ℤ) + a₂ * (w.2 : ℤ)) :
    (d : ℤ) ∣ det2 u v w := by
  have h1 : (d : ℤ) ∣ a₁ * ((v.1 : ℤ) - u.1) + a₂ * ((v.2 : ℤ) - u.2) := by
    rw [show a₁ * ((v.1 : ℤ) - u.1) + a₂ * ((v.2 : ℤ) - u.2) =
      (c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) - (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) by ring]
    exact dvd_sub hv hu
  have h2 : (d : ℤ) ∣ a₁ * ((w.1 : ℤ) - u.1) + a₂ * ((w.2 : ℤ) - u.2) := by
    rw [show a₁ * ((w.1 : ℤ) - u.1) + a₂ * ((w.2 : ℤ) - u.2) =
      (c + a₁ * (w.1 : ℤ) + a₂ * (w.2 : ℤ)) - (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) by ring]
    exact dvd_sub hw hu
  have ha1 : (d : ℤ) ∣ a₁ * det2 u v w := by
    rw [show a₁ * det2 u v w =
      (a₁ * ((v.1 : ℤ) - u.1) + a₂ * ((v.2 : ℤ) - u.2)) * ((w.2 : ℤ) - u.2) -
      (a₁ * ((w.1 : ℤ) - u.1) + a₂ * ((w.2 : ℤ) - u.2)) * ((v.2 : ℤ) - u.2) by unfold det2; ring]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have ha2 : (d : ℤ) ∣ a₂ * det2 u v w := by
    rw [show a₂ * det2 u v w =
      (a₁ * ((w.1 : ℤ) - u.1) + a₂ * ((w.2 : ℤ) - u.2)) * ((v.1 : ℤ) - u.1) -
      (a₁ * ((v.1 : ℤ) - u.1) + a₂ * ((v.2 : ℤ) - u.2)) * ((w.1 : ℤ) - u.1) by unfold det2; ring]
    exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
  have hbez := Int.gcd_eq_gcd_ab a₁ a₂
  have hg : (d : ℤ) ∣ (Int.gcd a₁ a₂ : ℤ) * det2 u v w := by
    rw [hbez, show (a₁ * Int.gcdA a₁ a₂ + a₂ * Int.gcdB a₁ a₂) * det2 u v w =
      Int.gcdA a₁ a₂ * (a₁ * det2 u v w) + Int.gcdB a₁ a₂ * (a₂ * det2 u v w) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ha1 _) (dvd_mul_of_dvd_right ha2 _)
  have hcop : IsCoprime (d : ℤ) (Int.gcd a₁ a₂ : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hgcd)
  exact hcop.dvd_of_dvd_mul_left hg

/-! ### 2. Elementary Box Bound for a Single Triangle (`|det2| ≤ (L₁ - 1) * (L₂ - 1)`) -/

private theorem abs_det2_le_of_min_x {W H : ℕ} {u v w : ℕ × ℕ}
    (_hu1 : u.1 ≤ W) (hu2 : u.2 ≤ H) (hv1 : v.1 ≤ W) (hv2 : v.2 ≤ H)
    (hw1 : w.1 ≤ W) (hw2 : w.2 ≤ H) (huv : u.1 ≤ v.1) (huw : u.1 ≤ w.1) :
    |det2 u v w| ≤ (W : ℤ) * (H : ℤ) := by
  have hdx1 : 0 ≤ (v.1 : ℤ) - u.1 ∧ (v.1 : ℤ) - u.1 ≤ (W : ℤ) := by omega
  have hdx2 : 0 ≤ (w.1 : ℤ) - u.1 ∧ (w.1 : ℤ) - u.1 ≤ (W : ℤ) := by omega
  unfold det2
  rw [abs_le]
  by_cases hvy : u.2 ≤ v.2 <;> by_cases hwy : u.2 ≤ w.2
  · have hdy1 : 0 ≤ (v.2 : ℤ) - u.2 ∧ (v.2 : ℤ) - u.2 ≤ (H : ℤ) := by omega
    have hdy2 : 0 ≤ (w.2 : ℤ) - u.2 ∧ (w.2 : ℤ) - u.2 ≤ (H : ℤ) := by omega
    have hp1 : 0 ≤ ((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2) := mul_nonneg hdx1.1 hdy2.1
    have hp2 : 0 ≤ ((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1) := mul_nonneg hdy1.1 hdx2.1
    have hu1' : ((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2) ≤ (W : ℤ) * (H : ℤ) :=
      mul_le_mul hdx1.2 hdy2.2 hdy2.1 (by omega)
    have hu2' : ((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1) ≤ (H : ℤ) * (W : ℤ) :=
      mul_le_mul hdy1.2 hdx2.2 hdx2.1 (by omega)
    constructor <;> nlinarith
  · have hdy1 : 0 ≤ (v.2 : ℤ) - u.2 := by omega
    have hdy2 : 0 ≤ (u.2 : ℤ) - w.2 := by omega
    have hsum : ((v.2 : ℤ) - u.2) + ((u.2 : ℤ) - w.2) ≤ (H : ℤ) := by omega
    have hp1 : 0 ≤ ((v.1 : ℤ) - u.1) * ((u.2 : ℤ) - w.2) := mul_nonneg hdx1.1 hdy2
    have hp2 : 0 ≤ ((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1) := mul_nonneg hdy1 hdx2.1
    have hu1' : ((v.1 : ℤ) - u.1) * ((u.2 : ℤ) - w.2) ≤ (W : ℤ) * ((u.2 : ℤ) - w.2) :=
      mul_le_mul_of_nonneg_right hdx1.2 hdy2
    have hu2' : ((v.2 : ℤ) - u.2) * ((w.1 : ℤ) - u.1) ≤ ((v.2 : ℤ) - u.2) * (W : ℤ) :=
      mul_le_mul_of_nonneg_left hdx2.2 hdy1
    constructor <;> nlinarith
  · have hdy1 : 0 ≤ (u.2 : ℤ) - v.2 := by omega
    have hdy2 : 0 ≤ (w.2 : ℤ) - u.2 := by omega
    have hsum : ((u.2 : ℤ) - v.2) + ((w.2 : ℤ) - u.2) ≤ (H : ℤ) := by omega
    have hp1 : 0 ≤ ((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2) := mul_nonneg hdx1.1 hdy2
    have hp2 : 0 ≤ ((u.2 : ℤ) - v.2) * ((w.1 : ℤ) - u.1) := mul_nonneg hdy1 hdx2.1
    have hu1' : ((v.1 : ℤ) - u.1) * ((w.2 : ℤ) - u.2) ≤ (W : ℤ) * ((w.2 : ℤ) - u.2) :=
      mul_le_mul_of_nonneg_right hdx1.2 hdy2
    have hu2' : ((u.2 : ℤ) - v.2) * ((w.1 : ℤ) - u.1) ≤ ((u.2 : ℤ) - v.2) * (W : ℤ) :=
      mul_le_mul_of_nonneg_left hdx2.2 hdy1
    constructor <;> nlinarith
  · have hdy1 : 0 ≤ (u.2 : ℤ) - v.2 ∧ (u.2 : ℤ) - v.2 ≤ (H : ℤ) := by omega
    have hdy2 : 0 ≤ (u.2 : ℤ) - w.2 ∧ (u.2 : ℤ) - w.2 ≤ (H : ℤ) := by omega
    have hp1 : 0 ≤ ((v.1 : ℤ) - u.1) * ((u.2 : ℤ) - w.2) := mul_nonneg hdx1.1 hdy2.1
    have hp2 : 0 ≤ ((u.2 : ℤ) - v.2) * ((w.1 : ℤ) - u.1) := mul_nonneg hdy1.1 hdx2.1
    have hu1' : ((v.1 : ℤ) - u.1) * ((u.2 : ℤ) - w.2) ≤ (W : ℤ) * (H : ℤ) :=
      mul_le_mul hdx1.2 hdy2.2 hdy2.1 (by omega)
    have hu2' : ((u.2 : ℤ) - v.2) * ((w.1 : ℤ) - u.1) ≤ (H : ℤ) * (W : ℤ) :=
      mul_le_mul hdy1.2 hdx2.2 hdx2.1 (by omega)
    constructor <;> nlinarith

/-- Every triangle `(u, v, w)` in `[0, L₁) × [0, L₂)` has `|det2 u v w| ≤ (L₁ - 1) * (L₂ - 1)`. -/
theorem natAbs_det2_le_box_area {L₁ L₂ : ℕ} {u v w : ℕ × ℕ}
    (hu : u ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hv : v ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hw : w ∈ Finset.range L₁ ×ˢ Finset.range L₂) :
    (det2 u v w).natAbs ≤ (L₁ - 1) * (L₂ - 1) := by
  have hu1 := Finset.mem_range.mp (Finset.mem_product.mp hu).1
  have hu2 := Finset.mem_range.mp (Finset.mem_product.mp hu).2
  have hv1 := Finset.mem_range.mp (Finset.mem_product.mp hv).1
  have hv2 := Finset.mem_range.mp (Finset.mem_product.mp hv).2
  have hw1 := Finset.mem_range.mp (Finset.mem_product.mp hw).1
  have hw2 := Finset.mem_range.mp (Finset.mem_product.mp hw).2
  have habs : |det2 u v w| ≤ ((L₁ - 1 : ℕ) : ℤ) * ((L₂ - 1 : ℕ) : ℤ) := by
    by_cases huv : u.1 ≤ v.1
    · by_cases huw : u.1 ≤ w.1
      · exact abs_det2_le_of_min_x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) huv huw
      · rw [show det2 u v w = det2 w u v by unfold det2; ring]
        exact abs_det2_le_of_min_x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
    · by_cases hvw : v.1 ≤ w.1
      · rw [show det2 u v w = det2 v w u by unfold det2; ring]
        exact abs_det2_le_of_min_x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hvw (by omega)
      · rw [show det2 u v w = det2 w u v by unfold det2; ring]
        exact abs_det2_le_of_min_x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
  have hcast : ((det2 u v w).natAbs : ℤ) ≤ (((L₁ - 1) * (L₂ - 1) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, Nat.cast_mul]; exact habs
  exact_mod_cast hcast

/-! ### 3. Discrete Monotone-Chain Proof of `(S.card - 2) * d ≤ 2 * (L₁ - 1) * (L₂ - 1)` -/

private abbrev ptLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private abbrev ptLe (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private theorem ptLt_trans {a b c : ℕ × ℕ} (h1 : ptLt a b) (h2 : ptLt b c) : ptLt a c := by
  unfold ptLt at *; omega

private theorem ptLt_irrefl (a : ℕ × ℕ) : ¬ ptLt a a := by
  unfold ptLt; omega

private instance : IsTrans (ℕ × ℕ) ptLe where
  trans _ _ _ h1 h2 := by unfold ptLe at *; omega

private instance : Std.Antisymm ptLe where
  antisymm a b h1 h2 := by unfold ptLe at *; exact Prod.ext (by omega) (by omega)

private instance : Std.Total ptLe where
  total _ _ := by unfold ptLe; omega

private abbrev inRightHalf (v : ℤ × ℤ) : Prop :=
  0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)

private abbrev cross2 (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

private theorem cross2_trans_le {u v w : ℤ × ℤ}
    (hu : inRightHalf u) (hv : inRightHalf v) (hw : inRightHalf w)
    (h1 : cross2 u v ≤ 0) (h2 : cross2 v w ≤ 0) : cross2 u w ≤ 0 := by
  unfold inRightHalf cross2 at *
  rcases hv with hvx | ⟨hvx, hvy⟩
  · have hmul : v.1 * (u.1 * w.2 - u.2 * w.1) ≤ 0 := by
      have : v.1 * (u.1 * w.2 - u.2 * w.1) =
          u.1 * (v.1 * w.2 - v.2 * w.1) + w.1 * (u.1 * v.2 - u.2 * v.1) := by ring
      have hu1 : 0 ≤ u.1 := by omega
      have hw1 : 0 ≤ w.1 := by omega
      nlinarith
    nlinarith
  · rw [hvx, mul_zero, sub_zero] at h1
    have hu0 : 0 ≤ u.1 := by omega
    have hu1 : u.1 = 0 := by nlinarith
    have hu2 : 0 < u.2 := by omega
    have hw1 : 0 ≤ w.1 := by omega
    rw [hu1, zero_mul, zero_sub]
    nlinarith

private theorem cross2_trans_ge {u v w : ℤ × ℤ}
    (hu : inRightHalf u) (hv : inRightHalf v) (hw : inRightHalf w)
    (h1 : 0 ≤ cross2 u v) (h2 : 0 ≤ cross2 v w) : 0 ≤ cross2 u w := by
  unfold inRightHalf cross2 at *
  rcases hv with hvx | ⟨hvx, hvy⟩
  · have hmul : 0 ≤ v.1 * (u.1 * w.2 - u.2 * w.1) := by
      have : v.1 * (u.1 * w.2 - u.2 * w.1) =
          u.1 * (v.1 * w.2 - v.2 * w.1) + w.1 * (u.1 * v.2 - u.2 * v.1) := by ring
      have hu1 : 0 ≤ u.1 := by omega
      have hw1 : 0 ≤ w.1 := by omega
      nlinarith
    nlinarith
  · rw [hvx, zero_mul, zero_sub] at h2
    have hw0 : 0 ≤ w.1 := by omega
    have hw1 : w.1 = 0 := by nlinarith
    have hw2 : 0 < w.2 := by omega
    have hu1 : 0 ≤ u.1 := by omega
    rw [hw1, mul_zero, sub_zero]
    nlinarith

private theorem cross2_zero_trans {u v w : ℤ × ℤ}
    (hv : inRightHalf v) (h1 : cross2 u v = 0) (h2 : cross2 v w = 0) : cross2 u w = 0 := by
  unfold inRightHalf cross2 at *
  rcases hv with hvx | ⟨_, hvy⟩
  · have hm : v.1 * (u.1 * w.2 - u.2 * w.1) =
        u.1 * (v.1 * w.2 - v.2 * w.1) + w.1 * (u.1 * v.2 - u.2 * v.1) := by ring
    rw [h1, h2, mul_zero, mul_zero, add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by omega)
  · have hm : v.2 * (u.1 * w.2 - u.2 * w.1) =
        w.2 * (u.1 * v.2 - u.2 * v.1) + u.2 * (v.1 * w.2 - v.2 * w.1) := by ring
    rw [h1, h2, mul_zero, mul_zero, add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by omega)

private def pushUpper : List (ℕ × ℕ) → ℕ × ℕ → List (ℕ × ℕ) × ℕ
  | b :: a :: rest, p =>
      if 0 < det2 a b p then
        let res := pushUpper (a :: rest) p
        (res.1, res.2 + 1)
      else (p :: b :: a :: rest, 0)
  | U, p => (p :: U, 0)

private def pushLower : List (ℕ × ℕ) → ℕ × ℕ → List (ℕ × ℕ) × ℕ
  | b :: a :: rest, p =>
      if det2 a b p < 0 then
        let res := pushLower (a :: rest) p
        (res.1, res.2 + 1)
      else (p :: b :: a :: rest, 0)
  | L, p => (p :: L, 0)

private def trap2Rev : List (ℕ × ℕ) → ℤ
  | b :: a :: rest => ((b.1 : ℤ) - a.1) * ((b.2 : ℤ) + a.2) + trap2Rev (a :: rest)
  | _ => 0

private def ChainConcave : List (ℕ × ℕ) → Prop
  | c :: b :: a :: rest => det2 a b c ≤ 0 ∧ ChainConcave (b :: a :: rest)
  | _ => True

private def ChainConvex : List (ℕ × ℕ) → Prop
  | c :: b :: a :: rest => 0 ≤ det2 a b c ∧ ChainConvex (b :: a :: rest)
  | _ => True

private theorem trap2Rev_pop_eq (a b p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    trap2Rev (p :: a :: rest) - trap2Rev (p :: b :: a :: rest) = det2 a b p := by
  simp only [trap2Rev]; unfold det2; ring

private theorem pushUpper_spec {S : Finset (ℕ × ℕ)} {d : ℕ}
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, (d : ℤ) ∣ det2 u v w)
    {p : ℕ × ℕ} (hp : p ∈ S) :
    ∀ U : List (ℕ × ℕ), U ≠ [] →
      (∀ x ∈ U, x ∈ S) → (∀ x ∈ U, ptLt x p) →
      U.Pairwise (fun b a ↦ ptLt a b) → ChainConcave U →
      let res := pushUpper U p
      res.1.head? = some p ∧ res.1.getLast? = U.getLast? ∧
      res.1.length + res.2 = U.length + 1 ∧
      (∀ x ∈ res.1, x ∈ S) ∧
      res.1.Pairwise (fun b a ↦ ptLt a b) ∧
      ChainConcave res.1 ∧
      (res.2 : ℤ) ≤ trap2Rev res.1 - trap2Rev (p :: U) ∧
      (res.2 : ℤ) * (d : ℤ) ≤ trap2Rev res.1 - trap2Rev (p :: U)
  | [], hne, _, _, _, _ => (hne rfl).elim
  | [q], _, hmem, hlt, _, _ => by
      refine ⟨rfl, rfl, by simp [pushUpper], fun x hx ↦ ?_, ?_, trivial,
        by simp [pushUpper], by simp [pushUpper]⟩
      · simp only [pushUpper, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hmem x (by simp)
      · exact List.pairwise_cons.mpr
          ⟨fun x hx ↦ (List.mem_singleton.mp hx) ▸ hlt q (by simp), List.pairwise_singleton _ _⟩
  | b :: a :: rest, _, hmem, hlt, hpw, hcc => by
      dsimp only [pushUpper]
      split_ifs with hdet
      · have hpw_tail : (a :: rest).Pairwise (fun y x ↦ ptLt x y) := (List.pairwise_cons.mp hpw).2
        have hcc_tail : ChainConcave (a :: rest) := by
          cases rest with
          | nil => trivial
          | cons z zs => exact hcc.2
        have ih := pushUpper_spec hd hp (a :: rest) (List.cons_ne_nil _ _)
          (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)) hpw_tail hcc_tail
        rcases ih with ⟨hh, hl, hlen, hsub, hpw', hcc', hge1, hged⟩
        have hlast_eq : (a :: rest).getLast? = (b :: a :: rest).getLast? := by
          simp [List.getLast?_cons_cons]
        have hd_le : (d : ℤ) ≤ det2 a b p :=
          Int.le_of_dvd hdet (hd a (hmem a (by simp)) b (hmem b (by simp)) p hp)
        have hpop := trap2Rev_pop_eq a b p rest
        refine ⟨hh, hl.trans hlast_eq, by simp only [List.length_cons] at hlen ⊢; omega,
          hsub, hpw', hcc', ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
      · refine ⟨rfl, rfl, by simp, fun x hx ↦ ?_, ?_, ⟨by omega, hcc⟩, by simp, by simp⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hp
          · exact hmem x hx'
        · exact List.pairwise_cons.mpr ⟨fun x hx ↦ hlt x hx, hpw⟩

private theorem pushLower_spec {S : Finset (ℕ × ℕ)} {d : ℕ}
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, (d : ℤ) ∣ det2 u v w)
    {p : ℕ × ℕ} (hp : p ∈ S) :
    ∀ L : List (ℕ × ℕ), L ≠ [] →
      (∀ x ∈ L, x ∈ S) → (∀ x ∈ L, ptLt x p) →
      L.Pairwise (fun b a ↦ ptLt a b) → ChainConvex L →
      let res := pushLower L p
      res.1.head? = some p ∧ res.1.getLast? = L.getLast? ∧
      res.1.length + res.2 = L.length + 1 ∧
      (∀ x ∈ res.1, x ∈ S) ∧
      res.1.Pairwise (fun b a ↦ ptLt a b) ∧
      ChainConvex res.1 ∧
      (res.2 : ℤ) ≤ trap2Rev (p :: L) - trap2Rev res.1 ∧
      (res.2 : ℤ) * (d : ℤ) ≤ trap2Rev (p :: L) - trap2Rev res.1
  | [], hne, _, _, _, _ => (hne rfl).elim
  | [q], _, hmem, hlt, _, _ => by
      refine ⟨rfl, rfl, by simp [pushLower], fun x hx ↦ ?_, ?_, trivial,
        by simp [pushLower], by simp [pushLower]⟩
      · simp only [pushLower, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hp
        · exact hmem x (by simp)
      · exact List.pairwise_cons.mpr
          ⟨fun x hx ↦ (List.mem_singleton.mp hx) ▸ hlt q (by simp), List.pairwise_singleton _ _⟩
  | b :: a :: rest, _, hmem, hlt, hpw, hcv => by
      dsimp only [pushLower]
      split_ifs with hdet
      · have hpw_tail : (a :: rest).Pairwise (fun y x ↦ ptLt x y) := (List.pairwise_cons.mp hpw).2
        have hcv_tail : ChainConvex (a :: rest) := by
          cases rest with
          | nil => trivial
          | cons z zs => exact hcv.2
        have ih := pushLower_spec hd hp (a :: rest) (List.cons_ne_nil _ _)
          (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)) hpw_tail hcv_tail
        rcases ih with ⟨hh, hl, hlen, hsub, hpw', hcv', hge1, hged⟩
        have hlast_eq : (a :: rest).getLast? = (b :: a :: rest).getLast? := by
          simp [List.getLast?_cons_cons]
        have hd_le : (d : ℤ) ≤ -det2 a b p :=
          Int.le_of_dvd (by omega)
            (dvd_neg.mpr (hd a (hmem a (by simp)) b (hmem b (by simp)) p hp))
        have hpop := trap2Rev_pop_eq a b p rest
        refine ⟨hh, hl.trans hlast_eq, by simp only [List.length_cons] at hlen ⊢; omega,
          hsub, hpw', hcv', ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
      · refine ⟨rfl, rfl, by simp, fun x hx ↦ ?_, ?_, ⟨by omega, hcv⟩, by simp, by simp⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hp
          · exact hmem x hx'
        · exact List.pairwise_cons.mpr ⟨fun x hx ↦ hlt x hx, hpw⟩

private def buildHull : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ →
    List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ
  | [], st => st
  | p :: rest, (U, L, pops) =>
      let uRes := pushUpper U p
      let lRes := pushLower L p
      buildHull rest (uRes.1, lRes.1, pops + uRes.2 + lRes.2)

private theorem buildHull_spec {S : Finset (ℕ × ℕ)} {d : ℕ}
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, (d : ℤ) ∣ det2 u v w)
    {p₀ : ℕ × ℕ} :
    ∀ (rem : List (ℕ × ℕ)) (U L : List (ℕ × ℕ)) (pops seen : ℕ) (q : ℕ × ℕ),
      U.head? = some q → L.head? = some q →
      U.getLast? = some p₀ → L.getLast? = some p₀ →
      (∀ x ∈ U, x ∈ S) → (∀ x ∈ L, x ∈ S) →
      U.Pairwise (fun b a ↦ ptLt a b) → L.Pairwise (fun b a ↦ ptLt a b) →
      ChainConcave U → ChainConvex L →
      U.length + L.length + pops = 2 * seen →
      (pops : ℤ) ≤ trap2Rev U - trap2Rev L →
      (pops : ℤ) * (d : ℤ) ≤ trap2Rev U - trap2Rev L →
      (∀ x ∈ rem, x ∈ S) → (∀ x ∈ rem, ptLt q x) → rem.Pairwise ptLt →
      let res := buildHull rem (U, L, pops)
      ∃ q_end : ℕ × ℕ,
        res.1.head? = some q_end ∧ res.2.1.head? = some q_end ∧
        res.1.getLast? = some p₀ ∧ res.2.1.getLast? = some p₀ ∧
        (∀ x ∈ res.1, x ∈ S) ∧ (∀ x ∈ res.2.1, x ∈ S) ∧
        res.1.Pairwise (fun b a ↦ ptLt a b) ∧ res.2.1.Pairwise (fun b a ↦ ptLt a b) ∧
        ChainConcave res.1 ∧ ChainConvex res.2.1 ∧
        res.1.length + res.2.1.length + res.2.2 = 2 * (seen + rem.length) ∧
        (res.2.2 : ℤ) ≤ trap2Rev res.1 - trap2Rev res.2.1 ∧
        (res.2.2 : ℤ) * (d : ℤ) ≤ trap2Rev res.1 - trap2Rev res.2.1
  | [], U, L, pops, seen, q, hUh, hLh, hUl, hLl, hUm, hLm, hUpw, hLpw, hUcc, hLcv,
      hlen, hge1, hged, _, _, _ =>
      ⟨q, hUh, hLh, hUl, hLl, hUm, hLm, hUpw, hLpw, hUcc, hLcv,
        by simpa [buildHull] using hlen, hge1, hged⟩
  | p :: rest, U, L, pops, seen, q, hUh, hLh, hUl, hLl, hUm, hLm, hUpw, hLpw, hUcc, hLcv,
      hlen, hge1, hged, hrmem, hrlt, hrpw => by
      have hU_ne : U ≠ [] := by intro h; rw [h] at hUh; cases hUh
      have hL_ne : L ≠ [] := by intro h; rw [h] at hLh; cases hLh
      have hqp : ptLt q p := hrlt p (by simp)
      have hUlt : ∀ x ∈ U, ptLt x p := fun x hx ↦ by
        cases U with
        | nil => exact (hU_ne rfl).elim
        | cons u us =>
            have huq : u = q := Option.some.inj hUh
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact huq ▸ hqp
            · exact ptLt_trans ((List.pairwise_cons.mp hUpw).1 x hxs) (huq ▸ hqp)
      have hLlt : ∀ x ∈ L, ptLt x p := fun x hx ↦ by
        cases L with
        | nil => exact (hL_ne rfl).elim
        | cons l ls =>
            have hlq : l = q := Option.some.inj hLh
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact hlq ▸ hqp
            · exact ptLt_trans ((List.pairwise_cons.mp hLpw).1 x hxs) (hlq ▸ hqp)
      have hU_spec := pushUpper_spec hd (hrmem p (by simp)) U hU_ne hUm hUlt hUpw hUcc
      have hL_spec := pushLower_spec hd (hrmem p (by simp)) L hL_ne hLm hLlt hLpw hLcv
      rcases hU_spec with ⟨hUh', hUl', hUlen', hUm', hUpw', hUcc', hUge1, hUged⟩
      rcases hL_spec with ⟨hLh', hLl', hLlen', hLm', hLpw', hLcv', hLge1, hLged⟩
      have hcancel : trap2Rev (p :: U) - trap2Rev (p :: L) = trap2Rev U - trap2Rev L := by
        cases U with
        | nil => exact (hU_ne rfl).elim
        | cons u us =>
            cases L with
            | nil => exact (hL_ne rfl).elim
            | cons l ls =>
                have huq : u = q := Option.some.inj hUh
                have hlq : l = q := Option.some.inj hLh
                subst huq; subst hlq
                simp only [trap2Rev]; ring
      have hih := buildHull_spec hd (p₀ := p₀) rest (pushUpper U p).1 (pushLower L p).1
        (pops + (pushUpper U p).2 + (pushLower L p).2) (seen + 1) p
        hUh' hLh' (hUl'.trans hUl) (hLl'.trans hLl) hUm' hLm' hUpw' hLpw' hUcc' hLcv'
        (by omega) (by push_cast; linarith) (by push_cast; linarith)
        (fun x hx ↦ hrmem x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ (List.pairwise_cons.mp hrpw).1 x hx)
        (List.pairwise_cons.mp hrpw).2
      simpa only [buildHull, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hih

/-! #### Chain Geometry: Upper Bounds and Disjoint Interiors -/

private theorem trap2Rev_le_of_box {H : ℕ} :
    ∀ (C : List (ℕ × ℕ)) (hi lo : ℕ × ℕ),
      C.head? = some hi → C.getLast? = some lo →
      C.Pairwise (fun b a ↦ ptLt a b) → (∀ x ∈ C, x.2 ≤ H) →
      trap2Rev C ≤ ((hi.1 : ℤ) - lo.1) * (2 * (H : ℤ))
  | [], _, _, hh, _, _, _ => by cases hh
  | [a], hi, lo, hh, hl, _, _ => by
      have h1 : a = hi := Option.some.inj hh
      have h2 : a = lo := Option.some.inj hl
      subst h1; subst h2; simp [trap2Rev]
  | b :: a :: rest, hi, lo, hh, hl, hpw, hH => by
      have hb : b = hi := Option.some.inj hh; subst hb
      have hlast : (a :: rest).getLast? = some lo := by simpa [List.getLast?_cons_cons] using hl
      have ih := trap2Rev_le_of_box (a :: rest) a lo rfl hlast
        (List.pairwise_cons.mp hpw).2 (fun x hx ↦ hH x (List.mem_cons_of_mem _ hx))
      have hab : ptLt a b := (List.pairwise_cons.mp hpw).1 a (by simp)
      have hdx : 0 ≤ (b.1 : ℤ) - a.1 := by unfold ptLt at hab; omega
      have hbaH : (b.2 : ℤ) + a.2 ≤ 2 * (H : ℤ) := by
        have := hH b (by simp); have := hH a (by simp); omega
      have hstep : ((b.1 : ℤ) - a.1) * ((b.2 : ℤ) + a.2) ≤
          ((b.1 : ℤ) - a.1) * (2 * (H : ℤ)) :=
        mul_le_mul_of_nonneg_left hbaH hdx
      simp only [trap2Rev]
      linarith

private theorem trap2Rev_nonneg :
    ∀ C : List (ℕ × ℕ), C.Pairwise (fun b a ↦ ptLt a b) → 0 ≤ trap2Rev C
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | b :: a :: rest, hpw => by
      have ih := trap2Rev_nonneg (a :: rest) (List.pairwise_cons.mp hpw).2
      have hab : ptLt a b := (List.pairwise_cons.mp hpw).1 a (by simp)
      have hdx : 0 ≤ (b.1 : ℤ) - a.1 := by unfold ptLt at hab; omega
      have hstep : 0 ≤ ((b.1 : ℤ) - a.1) * ((b.2 : ℤ) + a.2) :=
        mul_nonneg hdx (by omega)
      simp only [trap2Rev]; linarith

private def revSteps : List (ℕ × ℕ) → List (ℤ × ℤ)
  | b :: a :: rest => ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) :: revSteps (a :: rest)
  | _ => []

private theorem revSteps_inRightHalf :
    ∀ C : List (ℕ × ℕ), C.Pairwise (fun b a ↦ ptLt a b) →
      ∀ v ∈ revSteps C, inRightHalf v
  | [], _, _, hv => by cases hv
  | [_], _, _, hv => by cases hv
  | b :: a :: rest, hpw, v, hv => by
      simp only [revSteps, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · have hab := (List.pairwise_cons.mp hpw).1 a (by simp)
        unfold ptLt at hab; unfold inRightHalf; dsimp only; omega
      · exact revSteps_inRightHalf (a :: rest) (List.pairwise_cons.mp hpw).2 v hv'

private theorem revSteps_pairwise_concave :
    ∀ C : List (ℕ × ℕ), C.Pairwise (fun b a ↦ ptLt a b) → ChainConcave C →
      (revSteps C).Pairwise (fun v₂ v₁ ↦ cross2 v₁ v₂ ≤ 0)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.Pairwise.nil
  | [b, a], _, _ => by simp [revSteps]
  | c :: b :: a :: rest, hpw, hcc => by
      have hpw_tail := (List.pairwise_cons.mp hpw).2
      have ih := revSteps_pairwise_concave (b :: a :: rest) hpw_tail hcc.2
      simp only [revSteps] at ih ⊢
      refine List.pairwise_cons.mpr ⟨fun v hv ↦ ?_, ih⟩
      have hba_rh : inRightHalf ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) :=
        revSteps_inRightHalf (c :: b :: a :: rest) hpw _ (by simp [revSteps])
      have hcb_rh : inRightHalf ((c.1 : ℤ) - b.1, (c.2 : ℤ) - b.2) :=
        revSteps_inRightHalf (c :: b :: a :: rest) hpw _ (by simp [revSteps])
      have hhead : cross2 ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2)
          ((c.1 : ℤ) - b.1, (c.2 : ℤ) - b.2) ≤ 0 := by
        have : cross2 ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2)
            ((c.1 : ℤ) - b.1, (c.2 : ℤ) - b.2) = det2 a b c := by
          unfold cross2 det2; ring
        linarith [hcc.1]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hhead
      · have hv_rh := revSteps_inRightHalf (b :: a :: rest) hpw_tail v (List.mem_cons_of_mem _ hv')
        exact cross2_trans_le hv_rh hba_rh hcb_rh ((List.pairwise_cons.mp ih).1 v hv') hhead

private theorem revSteps_pairwise_convex :
    ∀ C : List (ℕ × ℕ), C.Pairwise (fun b a ↦ ptLt a b) → ChainConvex C →
      (revSteps C).Pairwise (fun v₂ v₁ ↦ 0 ≤ cross2 v₁ v₂)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.Pairwise.nil
  | [b, a], _, _ => by simp [revSteps]
  | c :: b :: a :: rest, hpw, hcv => by
      have hpw_tail := (List.pairwise_cons.mp hpw).2
      have ih := revSteps_pairwise_convex (b :: a :: rest) hpw_tail hcv.2
      simp only [revSteps] at ih ⊢
      refine List.pairwise_cons.mpr ⟨fun v hv ↦ ?_, ih⟩
      have hba_rh : inRightHalf ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2) :=
        revSteps_inRightHalf (c :: b :: a :: rest) hpw _ (by simp [revSteps])
      have hcb_rh : inRightHalf ((c.1 : ℤ) - b.1, (c.2 : ℤ) - b.2) :=
        revSteps_inRightHalf (c :: b :: a :: rest) hpw _ (by simp [revSteps])
      have hhead : 0 ≤ cross2 ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2)
          ((c.1 : ℤ) - b.1, (c.2 : ℤ) - b.2) := by
        have : cross2 ((b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2)
            ((c.1 : ℤ) - b.1, (c.2 : ℤ) - b.2) = det2 a b c := by
          unfold cross2 det2; ring
        linarith [hcv.1]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hhead
      · have hv_rh := revSteps_inRightHalf (b :: a :: rest) hpw_tail v (List.mem_cons_of_mem _ hv')
        exact cross2_trans_ge hv_rh hba_rh hcb_rh ((List.pairwise_cons.mp ih).1 v hv') hhead

private def sumVec : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | v :: vs => (v.1 + (sumVec vs).1, v.2 + (sumVec vs).2)

private theorem sumVec_revSteps :
    ∀ (C : List (ℕ × ℕ)) (hi lo : ℕ × ℕ),
      C.head? = some hi → C.getLast? = some lo →
      sumVec (revSteps C) = ((hi.1 : ℤ) - lo.1, (hi.2 : ℤ) - lo.2)
  | [], _, _, hh, _ => by cases hh
  | [a], hi, lo, hh, hl => by
      have h1 : a = hi := Option.some.inj hh
      have h2 : a = lo := Option.some.inj hl
      subst h1; subst h2; simp [revSteps, sumVec]
  | b :: a :: rest, hi, lo, hh, hl => by
      have hb : b = hi := Option.some.inj hh; subst hb
      have hlast : (a :: rest).getLast? = some lo := by simpa [List.getLast?_cons_cons] using hl
      have ih := sumVec_revSteps (a :: rest) a lo rfl hlast
      simp only [revSteps, sumVec, ih]
      exact Prod.ext (by ring) (by ring)

private theorem revSteps_split (U₁ U₂ : List (ℕ × ℕ)) (v : ℕ × ℕ) :
    revSteps (U₁ ++ v :: U₂) = revSteps (U₁ ++ [v]) ++ revSteps (v :: U₂) := by
  induction U₁ with
  | nil => simp [revSteps]
  | cons x xs ih =>
      cases xs with
      | nil => simp [revSteps]
      | cons y ys =>
          simp only [List.cons_append, revSteps, List.cons_append] at ih ⊢
          exact congrArg _ ih

private theorem cross2_sumVec_left (vs : List (ℤ × ℤ)) (w : ℤ × ℤ) :
    cross2 (sumVec vs) w = (vs.map fun v ↦ cross2 v w).sum := by
  induction vs with
  | nil => simp [sumVec, cross2]
  | cons v vs ih => simp only [sumVec, List.map_cons, List.sum_cons, ← ih]; unfold cross2; ring

private theorem cross2_sumVec_right (u : ℤ × ℤ) (ws : List (ℤ × ℤ)) :
    cross2 u (sumVec ws) = (ws.map fun w ↦ cross2 u w).sum := by
  induction ws with
  | nil => simp [sumVec, cross2]
  | cons w ws ih => simp only [sumVec, List.map_cons, List.sum_cons, ← ih]; unfold cross2; ring

private theorem sum_nonpos_of_forall_nonpos {l : List ℤ} (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons]
      linarith [h x (by simp), ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

private theorem eq_zero_of_sum_nonpos {l : List ℤ} (h : ∀ x ∈ l, x ≤ 0) (hs : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
      simp only [List.sum_cons] at hs
      have ha : a ≤ 0 := h a (by simp)
      have has : as.sum ≤ 0 :=
        sum_nonpos_of_forall_nonpos (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · linarith
      · exact ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) (by linarith) x hx'

private theorem sum_nonneg_of_forall_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.sum_cons]
      linarith [h x (by simp), ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

private theorem eq_zero_of_sum_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (hs : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
      simp only [List.sum_cons] at hs
      have ha : 0 ≤ a := h a (by simp)
      have has : 0 ≤ as.sum :=
        sum_nonneg_of_forall_nonneg (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · linarith
      · exact ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) (by linarith) x hx'

private theorem det2_eq_zero_of_collinear_line {lo hi u v w : ℕ × ℕ} (hne : lo ≠ hi)
    (hu : det2 lo u hi = 0) (hv : det2 lo v hi = 0) (hw : det2 lo w hi = 0) :
    det2 u v w = 0 := by
  set dx : ℤ := (hi.1 : ℤ) - lo.1
  set dy : ℤ := (hi.2 : ℤ) - lo.2
  have hne' : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Prod.ext (by omega) (by omega))
  have h1 : dx * ((v.2 : ℤ) - u.2) = dy * ((v.1 : ℤ) - u.1) := by
    unfold det2 at hu hv; dsimp only [dx, dy]; linarith
  have h2 : dx * ((w.2 : ℤ) - u.2) = dy * ((w.1 : ℤ) - u.1) := by
    unfold det2 at hu hw; dsimp only [dx, dy]; linarith
  rcases hne' with hdx | hdy
  · have hm : dx * det2 u v w = 0 := by
      rw [show dx * det2 u v w =
        ((v.1 : ℤ) - u.1) * (dx * ((w.2 : ℤ) - u.2)) -
        (dx * ((v.2 : ℤ) - u.2)) * ((w.1 : ℤ) - u.1) by unfold det2; ring, h1, h2]; ring
    exact (mul_eq_zero.mp hm).resolve_left hdx
  · have hm : dy * det2 u v w = 0 := by
      rw [show dy * det2 u v w =
        (dy * ((v.1 : ℤ) - u.1)) * ((w.2 : ℤ) - u.2) -
        ((v.2 : ℤ) - u.2) * (dy * ((w.1 : ℤ) - u.1)) by unfold det2; ring, ← h1, ← h2]; ring
    exact (mul_eq_zero.mp hm).resolve_left hdy

private theorem trap2Rev_eq_chord_of_collinear {lo hi : ℕ × ℕ} (hne : lo ≠ hi) :
    ∀ C : List (ℕ × ℕ), C.head? = some hi → C.getLast? = some lo →
      (∀ x ∈ C, det2 lo x hi = 0) →
      trap2Rev C = ((hi.1 : ℤ) - lo.1) * ((hi.2 : ℤ) + lo.2)
  | [], hh, _, _ => by cases hh
  | [a], hh, hl, _ => by
      have h1 : a = hi := Option.some.inj hh
      have h2 : a = lo := Option.some.inj hl
      exact (hne (h2.symm.trans h1)).elim
  | [b, a], hh, hl, _ => by
      have h1 : b = hi := Option.some.inj hh
      have h2 : a = lo := Option.some.inj hl
      subst h1; subst h2; simp [trap2Rev]
  | c :: b :: a :: rest, hh, hl, hcol => by
      have hc : hi = c := (Option.some.inj hh).symm; subst hc
      have hlast : (hi :: a :: rest).getLast? = some lo := by
        simpa [List.getLast?_cons_cons] using hl
      have hdet0 : det2 a b hi = 0 :=
        det2_eq_zero_of_collinear_line hne (hcol a (by simp)) (hcol b (by simp)) (hcol hi (by simp))
      have ih := trap2Rev_eq_chord_of_collinear hne (hi :: a :: rest) rfl hlast
        (fun x hx ↦ hcol x (by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
      linarith [trap2Rev_pop_eq a b hi rest]

private theorem concave_chain_collinear_of_det_zero {C : List (ℕ × ℕ)} {hi lo v : ℕ × ℕ}
    (hh : C.head? = some hi) (hl : C.getLast? = some lo)
    (hpw : C.Pairwise (fun b a ↦ ptLt a b)) (hcc : ChainConcave C)
    (hv : v ∈ C) (hv_hi : v ≠ hi) (hv_lo : v ≠ lo) :
    det2 lo v hi ≤ 0 ∧
      (det2 lo v hi = 0 → ∀ x ∈ C, det2 lo x hi = 0) := by
  obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem hv
  have hU₁_ne : U₁ ≠ [] := by
    intro h; subst h; exact hv_hi (Option.some.inj hh)
  have hU₂_ne : U₂ ≠ [] := by
    intro h; subst h; rw [List.getLast?_concat] at hl; exact hv_lo (Option.some.inj hl)
  have htop_head : (U₁ ++ [v]).head? = some hi := by
    cases U₁ with
    | nil => exact (hU₁_ne rfl).elim
    | cons u us => simpa using hh
  have htop_last : (U₁ ++ [v]).getLast? = some v := List.getLast?_concat
  have hbot_last : (v :: U₂).getLast? = some lo := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl; exact hl
  have hsum_top := sumVec_revSteps (U₁ ++ [v]) hi v htop_head htop_last
  have hsum_bot := sumVec_revSteps (v :: U₂) v lo rfl hbot_last
  have hsplit := revSteps_split U₁ U₂ v
  have hpw_steps := revSteps_pairwise_concave (U₁ ++ v :: U₂) hpw hcc
  rw [hsplit, List.pairwise_append] at hpw_steps
  have hcross_le : ∀ s ∈ revSteps (U₁ ++ [v]), ∀ t ∈ revSteps (v :: U₂), cross2 t s ≤ 0 :=
    hpw_steps.2.2
  have hdet_eq : det2 lo v hi =
      ((revSteps (v :: U₂)).map fun t ↦
        ((revSteps (U₁ ++ [v])).map fun s ↦ cross2 t s).sum).sum := by
    have h1 : det2 lo v hi =
        cross2 (sumVec (revSteps (v :: U₂))) (sumVec (revSteps (U₁ ++ [v]))) := by
      rw [hsum_bot, hsum_top]; unfold det2 cross2; ring
    rw [h1, cross2_sumVec_left]
    congr 1; exact List.map_congr_left fun t _ ↦ cross2_sumVec_right t _
  have hdet_le : det2 lo v hi ≤ 0 := by
    rw [hdet_eq]
    refine sum_nonpos_of_forall_nonpos fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    refine sum_nonpos_of_forall_nonpos fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨s, hs, rfl⟩
    exact hcross_le s hs t ht
  refine ⟨hdet_le, fun hdet0 ↦ ?_⟩
  have hall_zero : ∀ s ∈ revSteps (U₁ ++ [v]), ∀ t ∈ revSteps (v :: U₂), cross2 t s = 0 := by
    intro s hs t ht
    rw [hdet_eq] at hdet0
    have hinner0 := eq_zero_of_sum_nonpos (fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨t', ht', rfl⟩
      exact sum_nonpos_of_forall_nonpos fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨s', hs', rfl⟩; exact hcross_le s' hs' t' ht')
      hdet0 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact eq_zero_of_sum_nonpos (fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨s', hs', rfl⟩; exact hcross_le s' hs' t ht)
      hinner0 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have htop_ne : revSteps (U₁ ++ [v]) ≠ [] := by
    cases U₁ with
    | nil => exact (hU₁_ne rfl).elim
    | cons u us =>
        cases us with
        | nil => simp [revSteps]
        | cons u' us' => simp [revSteps]
  have hbot_ne : revSteps (v :: U₂) ≠ [] := by
    cases U₂ with
    | nil => exact (hU₂_ne rfl).elim
    | cons u us => simp [revSteps]
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ htop_ne
  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ hbot_ne
  have hs₀_rh : inRightHalf s₀ :=
    revSteps_inRightHalf (U₁ ++ v :: U₂) hpw s₀ (hsplit ▸ List.mem_append_left _ hs₀)
  have ht₀_rh : inRightHalf t₀ :=
    revSteps_inRightHalf (U₁ ++ v :: U₂) hpw t₀ (hsplit ▸ List.mem_append_right _ ht₀)
  have hall_par : ∀ a ∈ revSteps (U₁ ++ v :: U₂), ∀ b ∈ revSteps (U₁ ++ v :: U₂),
      cross2 a b = 0 := fun a ha b hb ↦ by
    have hpar_s₀ : ∀ x ∈ revSteps (U₁ ++ v :: U₂), cross2 x s₀ = 0 := fun x hx ↦ by
      rw [hsplit, List.mem_append] at hx
      rcases hx with hxs | hxt
      · have h1 : cross2 t₀ x = 0 := hall_zero x hxs t₀ ht₀
        have h2 : cross2 t₀ s₀ = 0 := hall_zero s₀ hs₀ t₀ ht₀
        have h1' : cross2 x t₀ = 0 := by unfold cross2 at h1 ⊢; linarith
        exact cross2_zero_trans ht₀_rh h1' h2
      · exact hall_zero s₀ hs₀ x hxt
    have h1 := hpar_s₀ a ha
    have h2 : cross2 s₀ b = 0 := by
      have := hpar_s₀ b hb; unfold cross2 at this ⊢; linarith
    exact cross2_zero_trans hs₀_rh h1 h2
  intro x hx
  by_cases hxh : x = hi
  · subst hxh; unfold det2; ring
  by_cases hxl : x = lo
  · subst hxl; unfold det2; ring
  obtain ⟨A₁, A₂, hxeq⟩ := List.append_of_mem hx
  have hA₁_ne : A₁ ≠ [] := by
    intro h; subst h; rw [hxeq] at hh; exact hxh (Option.some.inj hh)
  have hA₂_ne : A₂ ≠ [] := by
    intro h; subst h; rw [hxeq, List.getLast?_concat] at hl; exact hxl (Option.some.inj hl)
  have hAt_head : (A₁ ++ [x]).head? = some hi := by
    cases A₁ with
    | nil => exact (hA₁_ne rfl).elim
    | cons u us => rw [hxeq] at hh; simpa using hh
  have hAb_last : (x :: A₂).getLast? = some lo := by
    rw [hxeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl; exact hl
  have hst := sumVec_revSteps (A₁ ++ [x]) hi x hAt_head List.getLast?_concat
  have hsb := sumVec_revSteps (x :: A₂) x lo rfl hAb_last
  have hsp := revSteps_split A₁ A₂ x
  have h1 : det2 lo x hi =
      ((revSteps (x :: A₂)).map fun t ↦
        ((revSteps (A₁ ++ [x])).map fun s ↦ cross2 t s).sum).sum := by
    have h2 : det2 lo x hi =
        cross2 (sumVec (revSteps (x :: A₂))) (sumVec (revSteps (A₁ ++ [x]))) := by
      rw [hsb, hst]; unfold det2 cross2; ring
    rw [h2, cross2_sumVec_left]
    congr 1; exact List.map_congr_left fun t _ ↦ cross2_sumVec_right t _
  rw [h1]
  have hzero : ∀ t ∈ revSteps (x :: A₂), ∀ s ∈ revSteps (A₁ ++ [x]), cross2 t s = 0 :=
    fun t ht s hs ↦ hall_par t (by rw [hxeq, hsp]; exact List.mem_append_right _ ht)
      s (by rw [hxeq, hsp]; exact List.mem_append_left _ hs)
  have hsum0 : ∀ l : List ℤ, (∀ z ∈ l, z = 0) → l.sum = 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons z zs ih =>
        simp only [List.sum_cons, hl z (by simp), zero_add]
        exact ih (fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))
  exact hsum0 _ fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    exact hsum0 _ fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨s, hs, rfl⟩
      exact hzero t ht s hs

private theorem convex_chain_collinear_of_det_zero {C : List (ℕ × ℕ)} {hi lo v : ℕ × ℕ}
    (hh : C.head? = some hi) (hl : C.getLast? = some lo)
    (hpw : C.Pairwise (fun b a ↦ ptLt a b)) (hcv : ChainConvex C)
    (hv : v ∈ C) (hv_hi : v ≠ hi) (hv_lo : v ≠ lo) :
    0 ≤ det2 lo v hi ∧
      (det2 lo v hi = 0 → ∀ x ∈ C, det2 lo x hi = 0) := by
  obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem hv
  have hU₁_ne : U₁ ≠ [] := by
    intro h; subst h; exact hv_hi (Option.some.inj hh)
  have hU₂_ne : U₂ ≠ [] := by
    intro h; subst h; rw [List.getLast?_concat] at hl; exact hv_lo (Option.some.inj hl)
  have htop_head : (U₁ ++ [v]).head? = some hi := by
    cases U₁ with
    | nil => exact (hU₁_ne rfl).elim
    | cons u us => simpa using hh
  have hbot_last : (v :: U₂).getLast? = some lo := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl; exact hl
  have hsum_top := sumVec_revSteps (U₁ ++ [v]) hi v htop_head List.getLast?_concat
  have hsum_bot := sumVec_revSteps (v :: U₂) v lo rfl hbot_last
  have hsplit := revSteps_split U₁ U₂ v
  have hpw_steps := revSteps_pairwise_convex (U₁ ++ v :: U₂) hpw hcv
  rw [hsplit, List.pairwise_append] at hpw_steps
  have hcross_ge : ∀ s ∈ revSteps (U₁ ++ [v]), ∀ t ∈ revSteps (v :: U₂), 0 ≤ cross2 t s :=
    hpw_steps.2.2
  have hdet_eq : det2 lo v hi =
      ((revSteps (v :: U₂)).map fun t ↦
        ((revSteps (U₁ ++ [v])).map fun s ↦ cross2 t s).sum).sum := by
    have h1 : det2 lo v hi =
        cross2 (sumVec (revSteps (v :: U₂))) (sumVec (revSteps (U₁ ++ [v]))) := by
      rw [hsum_bot, hsum_top]; unfold det2 cross2; ring
    rw [h1, cross2_sumVec_left]
    congr 1; exact List.map_congr_left fun t _ ↦ cross2_sumVec_right t _
  have hdet_ge : 0 ≤ det2 lo v hi := by
    rw [hdet_eq]
    refine sum_nonneg_of_forall_nonneg fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    refine sum_nonneg_of_forall_nonneg fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨s, hs, rfl⟩
    exact hcross_ge s hs t ht
  refine ⟨hdet_ge, fun hdet0 ↦ ?_⟩
  have hall_zero : ∀ s ∈ revSteps (U₁ ++ [v]), ∀ t ∈ revSteps (v :: U₂), cross2 t s = 0 := by
    intro s hs t ht
    rw [hdet_eq] at hdet0
    have hinner0 := eq_zero_of_sum_nonneg (fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨t', ht', rfl⟩
      exact sum_nonneg_of_forall_nonneg fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨s', hs', rfl⟩; exact hcross_ge s' hs' t' ht')
      hdet0 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact eq_zero_of_sum_nonneg (fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨s', hs', rfl⟩; exact hcross_ge s' hs' t ht)
      hinner0 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have htop_ne : revSteps (U₁ ++ [v]) ≠ [] := by
    cases U₁ with
    | nil => exact (hU₁_ne rfl).elim
    | cons u us =>
        cases us with
        | nil => simp [revSteps]
        | cons u' us' => simp [revSteps]
  have hbot_ne : revSteps (v :: U₂) ≠ [] := by
    cases U₂ with
    | nil => exact (hU₂_ne rfl).elim
    | cons u us => simp [revSteps]
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ htop_ne
  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ hbot_ne
  have hs₀_rh : inRightHalf s₀ :=
    revSteps_inRightHalf (U₁ ++ v :: U₂) hpw s₀ (hsplit ▸ List.mem_append_left _ hs₀)
  have ht₀_rh : inRightHalf t₀ :=
    revSteps_inRightHalf (U₁ ++ v :: U₂) hpw t₀ (hsplit ▸ List.mem_append_right _ ht₀)
  have hall_par : ∀ a ∈ revSteps (U₁ ++ v :: U₂), ∀ b ∈ revSteps (U₁ ++ v :: U₂),
      cross2 a b = 0 := fun a ha b hb ↦ by
    have hpar_s₀ : ∀ x ∈ revSteps (U₁ ++ v :: U₂), cross2 x s₀ = 0 := fun x hx ↦ by
      rw [hsplit, List.mem_append] at hx
      rcases hx with hxs | hxt
      · have h1 : cross2 t₀ x = 0 := hall_zero x hxs t₀ ht₀
        have h2 : cross2 t₀ s₀ = 0 := hall_zero s₀ hs₀ t₀ ht₀
        have h1' : cross2 x t₀ = 0 := by unfold cross2 at h1 ⊢; linarith
        exact cross2_zero_trans ht₀_rh h1' h2
      · exact hall_zero s₀ hs₀ x hxt
    have h1 := hpar_s₀ a ha
    have h2 : cross2 s₀ b = 0 := by
      have := hpar_s₀ b hb; unfold cross2 at this ⊢; linarith
    exact cross2_zero_trans hs₀_rh h1 h2
  intro x hx
  by_cases hxh : x = hi
  · subst hxh; unfold det2; ring
  by_cases hxl : x = lo
  · subst hxl; unfold det2; ring
  obtain ⟨A₁, A₂, hxeq⟩ := List.append_of_mem hx
  have hA₁_ne : A₁ ≠ [] := by
    intro h; subst h; rw [hxeq] at hh; exact hxh (Option.some.inj hh)
  have hA₂_ne : A₂ ≠ [] := by
    intro h; subst h; rw [hxeq, List.getLast?_concat] at hl; exact hxl (Option.some.inj hl)
  have hAt_head : (A₁ ++ [x]).head? = some hi := by
    cases A₁ with
    | nil => exact (hA₁_ne rfl).elim
    | cons u us => rw [hxeq] at hh; simpa using hh
  have hAb_last : (x :: A₂).getLast? = some lo := by
    rw [hxeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl; exact hl
  have hst := sumVec_revSteps (A₁ ++ [x]) hi x hAt_head List.getLast?_concat
  have hsb := sumVec_revSteps (x :: A₂) x lo rfl hAb_last
  have hsp := revSteps_split A₁ A₂ x
  have h1 : det2 lo x hi =
      ((revSteps (x :: A₂)).map fun t ↦
        ((revSteps (A₁ ++ [x])).map fun s ↦ cross2 t s).sum).sum := by
    have h2 : det2 lo x hi =
        cross2 (sumVec (revSteps (x :: A₂))) (sumVec (revSteps (A₁ ++ [x]))) := by
      rw [hsb, hst]; unfold det2 cross2; ring
    rw [h2, cross2_sumVec_left]
    congr 1; exact List.map_congr_left fun t _ ↦ cross2_sumVec_right t _
  rw [h1]
  have hzero : ∀ t ∈ revSteps (x :: A₂), ∀ s ∈ revSteps (A₁ ++ [x]), cross2 t s = 0 :=
    fun t ht s hs ↦ hall_par t (by rw [hxeq, hsp]; exact List.mem_append_right _ ht)
      s (by rw [hxeq, hsp]; exact List.mem_append_left _ hs)
  have hsum0 : ∀ l : List ℤ, (∀ z ∈ l, z = 0) → l.sum = 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons z zs ih =>
        simp only [List.sum_cons, hl z (by simp), zero_add]
        exact ih (fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))
  exact hsum0 _ fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    exact hsum0 _ fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨s, hs, rfl⟩
      exact hzero t ht s hs

private theorem trap2Rev_eq_zero_of_head_eq_last {C : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hh : C.head? = some a) (hl : C.getLast? = some a)
    (hpw : C.Pairwise (fun b x ↦ ptLt x b)) :
    C.length = 1 ∧ trap2Rev C = 0 := by
  cases C with
  | nil => cases hh
  | cons x xs =>
      cases xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons y ys =>
          have hx : x = a := Option.some.inj hh
          have ha_mem : a ∈ y :: ys :=
            List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hl)
          exact (ptLt_irrefl a (hx ▸ (List.pairwise_cons.mp hpw).1 a ha_mem)).elim

/-- Pure discrete geometric sharp packing bound: if `S ⊆ [0, L₁) × [0, L₂)` is non-collinear and
every triangle `(u, v, w)` in `S` satisfies `d ∣ det2 u v w`, then
`(S.card - 2) * d ≤ 2 * (L₁ - 1) * (L₂ - 1)`. -/
theorem noncollinear_sub_two_mul_le_of_dvd_det2 {L₁ L₂ d : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (hnc : IsNonCollinear S)
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, (d : ℤ) ∣ det2 u v w) :
    (S.card - 2) * d ≤ 2 * (L₁ - 1) * (L₂ - 1) := by
  classical
  have hcard3 : 3 ≤ S.card := by
    obtain ⟨u, hu, v, hv, w, hw, hdet⟩ := hnc
    have huv : u ≠ v := by rintro rfl; unfold det2 at hdet; omega
    have huw : u ≠ w := by rintro rfl; unfold det2 at hdet; omega
    have hvw : v ≠ w := by rintro rfl; unfold det2 at hdet; exact hdet (by ring)
    have hsub : ({u, v, w} : Finset (ℕ × ℕ)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({u, v, w} : Finset (ℕ × ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
    exact h3 ▸ Finset.card_le_card hsub
  set pts := S.sort ptLe
  have hpts_len : pts.length = S.card := Finset.length_sort ptLe
  have hpts_nodup : pts.Nodup := Finset.sort_nodup S ptLe
  have hpts_mem : ∀ x, x ∈ pts ↔ x ∈ S := fun x ↦ Finset.mem_sort ptLe
  have hpts_pwLe : pts.Pairwise ptLe := Finset.pairwise_sort S ptLe
  have hpts_pwLt : pts.Pairwise ptLt := by
    have hcomb := hpts_pwLe.and hpts_nodup
    exact hcomb.imp fun {a b} ⟨hle, hne⟩ ↦ by
      unfold ptLe at hle; unfold ptLt
      rcases hle with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, lt_of_le_of_ne h2 (fun heq ↦ hne (Prod.ext h1 heq))⟩
  cases hpts_eq : pts with
  | nil => rw [hpts_eq] at hpts_len; simp at hpts_len; omega
  | cons p₀ rest =>
      have hp₀_S : p₀ ∈ S := (hpts_mem p₀).mp (by rw [hpts_eq]; simp)
      have hrest_S : ∀ x ∈ rest, x ∈ S := fun x hx ↦
        (hpts_mem x).mp (by rw [hpts_eq]; exact List.mem_cons_of_mem _ hx)
      have hrest_gt : ∀ x ∈ rest, ptLt p₀ x := by
        rw [hpts_eq] at hpts_pwLt; exact (List.pairwise_cons.mp hpts_pwLt).1
      have hrest_pw : rest.Pairwise ptLt := by
        rw [hpts_eq] at hpts_pwLt; exact (List.pairwise_cons.mp hpts_pwLt).2
      have hlen_rest : 1 + rest.length = S.card := by
        rw [hpts_eq, List.length_cons] at hpts_len; omega
      obtain ⟨q_end, hUh, hLh, hUl, hLl, hUm, hLm, hUpw, hLpw, hUcc, hLcv,
          hsum_len, hge1, hged⟩ :=
        buildHull_spec hd (p₀ := p₀) rest [p₀] [p₀] 0 1 p₀
          rfl rfl rfl rfl (by simp [hp₀_S]) (by simp [hp₀_S])
          (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
          trivial trivial rfl (by simp [trap2Rev]) (by simp [trap2Rev])
          hrest_S hrest_gt hrest_pw
      set res := buildHull rest ([p₀], [p₀], 0)
      set U := res.1; set L := res.2.1; set pops := res.2.2
      rw [hlen_rest] at hsum_len
      have hU_nodup : U.Nodup :=
        hUpw.imp fun {a b} (h : ptLt b a) (heq : a = b) ↦ ptLt_irrefl b (heq ▸ h)
      have hL_nodup : L.Nodup :=
        hLpw.imp fun {a b} (h : ptLt b a) (heq : a = b) ↦ ptLt_irrefl b (heq ▸ h)
      have hU_sub : U.toFinset ⊆ S := fun x hx ↦ hUm x (List.mem_toFinset.mp hx)
      have hL_sub : L.toFinset ⊆ S := fun x hx ↦ hLm x (List.mem_toFinset.mp hx)
      have hU_card : U.toFinset.card = U.length := List.toFinset_card_of_nodup hU_nodup
      have hL_card : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nodup
      have hq_ne_p0 : p₀ ≠ q_end := by
        intro heq; rw [← heq] at hUh hLh
        have ⟨hU1, htU⟩ := trap2Rev_eq_zero_of_head_eq_last hUh hUl hUpw
        have ⟨hL1, htL⟩ := trap2Rev_eq_zero_of_head_eq_last hLh hLl hLpw
        rw [htU, htL, sub_self] at hge1; omega
      have hinter : U.toFinset ∩ L.toFinset ⊆ ({p₀, q_end} : Finset (ℕ × ℕ)) := by
        intro v hv
        simp only [Finset.mem_inter, List.mem_toFinset] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨hv_lo, hv_hi⟩
        have hU_col := concave_chain_collinear_of_det_zero hUh hUl hUpw hUcc hv.1 hv_hi hv_lo
        have hL_col := convex_chain_collinear_of_det_zero hLh hLl hLpw hLcv hv.2 hv_hi hv_lo
        have hdet0 : det2 p₀ v q_end = 0 := le_antisymm hU_col.1 hL_col.1
        have hUt := trap2Rev_eq_chord_of_collinear hq_ne_p0 U hUh hUl (hU_col.2 hdet0)
        have hLt := trap2Rev_eq_chord_of_collinear hq_ne_p0 L hLh hLl (hL_col.2 hdet0)
        have hpops0 : pops = 0 := by rw [hUt, hLt, sub_self] at hge1; omega
        have hU_le : U.length ≤ S.card := hU_card ▸ Finset.card_le_card hU_sub
        have hL_le : L.length ≤ S.card := hL_card ▸ Finset.card_le_card hL_sub
        have hU_eq_S : U.toFinset = S :=
          Finset.eq_of_subset_of_card_le hU_sub (by rw [hU_card]; omega)
        obtain ⟨u, hu, v', hv', w, hw, hdet_ne⟩ := hnc
        rw [← hU_eq_S, List.mem_toFinset] at hu hv' hw
        exact hdet_ne (det2_eq_zero_of_collinear_line hq_ne_p0
          (hU_col.2 hdet0 u hu) (hU_col.2 hdet0 v' hv') (hU_col.2 hdet0 w hw))
      have hUL_sum : U.length + L.length ≤ S.card + 2 := by
        have hcu := Finset.card_union_add_card_inter U.toFinset L.toFinset
        have hunion : (U.toFinset ∪ L.toFinset).card ≤ S.card :=
          Finset.card_le_card (Finset.union_subset hU_sub hL_sub)
        have hinter_c : (U.toFinset ∩ L.toFinset).card ≤ 2 :=
          (Finset.card_le_card hinter).trans (Finset.card_le_two)
        rw [hU_card, hL_card] at hcu; omega
      have hpops_ge : S.card - 2 ≤ pops := by omega
      have hU_box : ∀ x ∈ U, x.2 ≤ L₂ - 1 := fun x hx ↦ by
        have hx2 := Finset.mem_range.mp (Finset.mem_product.mp (hS (hUm x hx))).2; omega
      have hq_x : q_end.1 ≤ L₁ - 1 := by
        have hq_mem : q_end ∈ U := List.mem_of_head? hUh
        have hq1 := Finset.mem_range.mp (Finset.mem_product.mp (hS (hUm q_end hq_mem))).1; omega
      have htrapU : trap2Rev U ≤ ((L₁ - 1 : ℕ) : ℤ) * (2 * ((L₂ - 1 : ℕ) : ℤ)) := by
        have h1 := trap2Rev_le_of_box U q_end p₀ hUh hUl hUpw hU_box
        have h2 : ((q_end.1 : ℤ) - p₀.1) ≤ ((L₁ - 1 : ℕ) : ℤ) := by omega
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by omega))
      have htrapL : 0 ≤ trap2Rev L := trap2Rev_nonneg L hLpw
      have hreal_bound : ((S.card - 2 : ℕ) : ℤ) * (d : ℤ) ≤
          2 * ((L₁ - 1 : ℕ) : ℤ) * ((L₂ - 1 : ℕ) : ℤ) := by
        calc ((S.card - 2 : ℕ) : ℤ) * (d : ℤ)
            ≤ (pops : ℤ) * (d : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hpops_ge) (by omega)
          _ ≤ trap2Rev U - trap2Rev L := hged
          _ ≤ ((L₁ - 1 : ℕ) : ℤ) * (2 * ((L₂ - 1 : ℕ) : ℤ)) := by linarith
          _ = 2 * ((L₁ - 1 : ℕ) : ℤ) * ((L₂ - 1 : ℕ) : ℤ) := by ring
      exact_mod_cast hreal_bound

/-- Pure discrete geometric sharp constant-4 packing bound: if `S ⊆ [0, L₁) × [0, L₂)` is
non-collinear and every triangle in `S` has `d ∣ det2 u v w`, then
`S.card * d ≤ 4 * (L₁ - 1) * (L₂ - 1)`. -/
theorem noncollinear_card_mul_le_four_of_dvd_det2 {L₁ L₂ d : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.range L₁ ×ˢ Finset.range L₂)
    (hnc : IsNonCollinear S)
    (hd : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, (d : ℤ) ∣ det2 u v w) :
    S.card * d ≤ 4 * (L₁ - 1) * (L₂ - 1) := by
  by_cases h4 : 4 ≤ S.card
  · have hadd := noncollinear_sub_two_mul_le_of_dvd_det2 hS hnc hd
    have hle : S.card ≤ 2 * (S.card - 2) := by omega
    calc S.card * d ≤ 2 * (S.card - 2) * d := Nat.mul_le_mul_right d hle
      _ = 2 * ((S.card - 2) * d) := by ring
      _ ≤ 2 * (2 * (L₁ - 1) * (L₂ - 1)) := Nat.mul_le_mul_left 2 hadd
      _ = 4 * (L₁ - 1) * (L₂ - 1) := by ring
  · obtain ⟨u, hu, v, hv, w, hw, hdet⟩ := hnc
    have hd_le : d ≤ (det2 u v w).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) (Int.ofNat_dvd_left.mp (hd u hu v hv w hw))
    have hbox := natAbs_det2_le_box_area (hS hu) (hS hv) (hS hw)
    have hle3 : S.card ≤ 3 := by omega
    calc S.card * d ≤ 3 * ((L₁ - 1) * (L₂ - 1)) := Nat.mul_le_mul hle3 (hd_le.trans hbox)
      _ ≤ 4 * (L₁ - 1) * (L₂ - 1) := by nlinarith

/-! ### 4. Sharp Composite-Modulus, Prime, and Coprime Packing Bounds -/

/-- **Sharp Additive Composite-Modulus Lattice Packing (PR #4 refinement by `@itkraus`):**
For any modulus `d` with `gcd(d, gcd(a₁, a₂)) = 1`, if the modular solution set
`B_d = {u ∈ [0, L₁) × [0, L₂) | d ∣ c + a₁ * u.1 + a₂ * u.2}` is non-collinear, then
`(B_d.card - 2) * d ≤ 2 * (L₁ - 1) * (L₂ - 1)`. -/
theorem sharp_noncollinear_sub_two_mul_le {L₁ L₂ d : ℕ} {c a₁ a₂ : ℤ}
    (hgcd : Nat.gcd d (Int.gcd a₁ a₂) = 1)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    (((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card - 2) * d ≤
      2 * (L₁ - 1) * (L₂ - 1) :=
  noncollinear_sub_two_mul_le_of_dvd_det2 (Finset.filter_subset _ _) hnc fun _ hu _ hv _ hw ↦
    dvd_det2_of_gcd_three_eq_one hgcd (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

/-- **Sharp Constant-4 Composite-Modulus Lattice Packing (PR #4 refinement by `@itkraus`):**
Under `gcd(d, gcd(a₁, a₂)) = 1` and non-collinearity of `B_d`,
`B_d.card * d ≤ 4 * (L₁ - 1) * (L₂ - 1)`. -/
theorem sharp_noncollinear_card_mul_le {L₁ L₂ d : ℕ} {c a₁ a₂ : ℤ}
    (hgcd : Nat.gcd d (Int.gcd a₁ a₂) = 1)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * d ≤
      4 * (L₁ - 1) * (L₂ - 1) :=
  noncollinear_card_mul_le_four_of_dvd_det2 (Finset.filter_subset _ _) hnc fun _ hu _ hv _ hw ↦
    dvd_det2_of_gcd_three_eq_one hgcd (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

/-- Sharp constant-4 packing bound in the `4 * (L₁ * L₂)` box-area form. -/
theorem sharp_noncollinear_card_mul_le_four_mul {L₁ L₂ d : ℕ} {c a₁ a₂ : ℤ}
    (hgcd : Nat.gcd d (Int.gcd a₁ a₂) = 1)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * d ≤
      4 * (L₁ * L₂) :=
  (sharp_noncollinear_card_mul_le hgcd hnc).trans <| by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))

/-- Sharp prime-modulus wrapper tightening `noncollinear_card_mul_prime_le` from `25` to `4`
(with the stronger `(L₁ - 1) * (L₂ - 1)` box factor and without needing `1 ≤ L₁, L₂`). -/
theorem sharp_noncollinear_card_mul_prime_le {L₁ L₂ p : ℕ} {c a₁ a₂ : ℤ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * p ≤
      4 * (L₁ - 1) * (L₂ - 1) := by
  have hgcd : Nat.gcd p (Int.gcd a₁ a₂) = 1 := by
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (Int.gcd a₁ a₂)) with h1 | hp'
    · exact h1
    · exfalso
      have hdvd : p ∣ Int.gcd a₁ a₂ := hp' ▸ Nat.gcd_dvd_right p (Int.gcd a₁ a₂)
      exact hnot ⟨dvd_trans (Int.ofNat_dvd.mpr hdvd) (Int.gcd_dvd_left a₁ a₂),
        dvd_trans (Int.ofNat_dvd.mpr hdvd) (Int.gcd_dvd_right a₁ a₂)⟩
  exact sharp_noncollinear_card_mul_le hgcd hnc

/-- Sharp coprime-modulus wrapper tightening `noncollinear_card_mul_coprime_le` from `25` to `4`. -/
theorem sharp_noncollinear_card_mul_coprime_le {L₁ L₂ m : ℕ} {c a₁ a₂ : ℤ}
    (hcop : Nat.Coprime m a₁.natAbs)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (m : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * m ≤
      4 * (L₁ - 1) * (L₂ - 1) := by
  have hgcd : Nat.gcd m (Int.gcd a₁ a₂) = 1 :=
    Nat.dvd_one.mp <| hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left a₁.natAbs a₂.natAbs))
  exact sharp_noncollinear_card_mul_le hgcd hnc

/-! ### 5. Exact Sharpness Witness Family (`x - w * y ≡ 1 (mod w * h + 1)`) -/

/-- **Sharpness Witness Family (due to `@itkraus`):**
For all `w, h ≥ 2` and `p = w * h + 1`, the solution set of `x - w * y ≡ 1 (mod p)` inside
`[0, w + 1] × [0, h + 1]` (`L₁ = w + 2, L₂ = h + 2`) equals the four-point non-collinear set
`{(1, 0), (w + 1, 1), (0, h), (w, h + 1)}`, with `gcd(p, 1, -w) = 1` and cardinality `4`. -/
theorem sharp_lattice_packing_witness {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h) :
    let p := w * h + 1
    let B_p := (Finset.range (w + 2) ×ˢ Finset.range (h + 2)).filter
      fun u ↦ (p : ℤ) ∣ (-1 : ℤ) + 1 * (u.1 : ℤ) + (-(w : ℤ)) * (u.2 : ℤ)
    Nat.gcd p (Int.gcd (1 : ℤ) (-(w : ℤ))) = 1 ∧
      B_p = {(1, 0), (w + 1, 1), (0, h), (w, h + 1)} ∧
      B_p.card = 4 ∧ IsNonCollinear B_p := by
  dsimp only
  set p := w * h + 1
  set B_p := (Finset.range (w + 2) ×ˢ Finset.range (h + 2)).filter
    fun u ↦ (p : ℤ) ∣ (-1 : ℤ) + 1 * (u.1 : ℤ) + (-(w : ℤ)) * (u.2 : ℤ)
  have hgcd : Nat.gcd p (Int.gcd (1 : ℤ) (-(w : ℤ))) = 1 := by
    simp [Int.gcd]
  have hset : B_p = {(1, 0), (w + 1, 1), (0, h), (w, h + 1)} := by
    ext ⟨x, y⟩
    simp only [B_p, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, ⟨k, hk⟩⟩
      have hwh : w < p := by dsimp only [p]; nlinarith
      have hlow : -2 * (p : ℤ) < (-1 : ℤ) + 1 * (x : ℤ) + (-(w : ℤ)) * (y : ℤ) := by
        have h1 : (y : ℤ) ≤ (h : ℤ) + 1 := by omega
        have h2 : (w : ℤ) * (y : ℤ) ≤ (w : ℤ) * ((h : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left h1 (by omega)
        dsimp only [p] at hwh ⊢; push_cast; linarith
      have hhi : (-1 : ℤ) + 1 * (x : ℤ) + (-(w : ℤ)) * (y : ℤ) < (p : ℤ) := by
        have : (0 : ℤ) ≤ (w : ℤ) * (y : ℤ) := by positivity
        dsimp only [p] at hwh ⊢; push_cast; linarith
      have hk_range : k = 0 ∨ k = -1 := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by dsimp only [p]; positivity
        have hk_gt : -2 < k := by nlinarith
        have hk_lt : k < 1 := by nlinarith
        omega
      rcases hk_range with rfl | rfl
      · have hxy : (x : ℤ) = (w : ℤ) * (y : ℤ) + 1 := by linarith
        have hy_le : y ≤ 1 := by
          by_contra h2
          have : (2 : ℤ) ≤ (y : ℤ) := by omega
          have : (w : ℤ) * 2 ≤ (w : ℤ) * (y : ℤ) := mul_le_mul_of_nonneg_left this (by omega)
          omega
        have hy01 : y = 0 ∨ y = 1 := by omega
        rcases hy01 with rfl | rfl
        · left; omega
        · right; left; omega
      · have hxy : (x : ℤ) + (w : ℤ) * (h : ℤ) = (w : ℤ) * (y : ℤ) := by
          dsimp only [p] at hk; push_cast at hk; linarith
        have hy_ge : h ≤ y := by
          by_contra hlt
          have : (y : ℤ) + 1 ≤ (h : ℤ) := by omega
          have : (w : ℤ) * (y : ℤ) + (w : ℤ) ≤ (w : ℤ) * (h : ℤ) := by nlinarith
          omega
        have hy_cases : y = h ∨ y = h + 1 := by omega
        rcases hy_cases with rfl | rfl
        · right; right; left; exact ⟨by nlinarith, rfl⟩
        · right; right; right
          have : (x : ℤ) = (w : ℤ) := by push_cast at hxy; linarith
          exact ⟨by omega, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, ⟨0, by ring⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨0, by push_cast; ring⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨-1, by dsimp only [p]; push_cast; ring⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨-1, by dsimp only [p]; push_cast; ring⟩⟩
  have hcard : B_p.card = 4 := by
    have h1 : (1, 0) ∉ ({(w + 1, 1), (0, h), (w, h + 1)} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have h2 : (w + 1, 1) ∉ ({(0, h), (w, h + 1)} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have h3 : (0, h) ∉ ({(w, h + 1)} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [hset, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hnc : IsNonCollinear B_p := by
    refine ⟨(1, 0), by rw [hset]; simp, (w + 1, 1), by rw [hset]; simp,
      (0, h), by rw [hset]; simp, ?_⟩
    unfold det2; dsimp only; push_cast; nlinarith
  exact ⟨hgcd, hset, hcard, hnc⟩

/-- Both constants `4` in `B_d.card * d ≤ 4 * L₁ * L₂` and `2` in
`(B_d.card - 2) * d ≤ 2 * (L₁ - 1) * (L₂ - 1)` are asymptotically exact: for every `ε > 0`,
the sharpness family exceeds `(4 - ε) * L₁ * L₂` and `(2 - ε) * (L₁ - 1) * (L₂ - 1)`. -/
theorem sharp_lattice_packing_constant_four_optimal {ε : ℝ} (hε : 0 < ε) :
    ∃ (L₁ L₂ d : ℕ) (c a₁ a₂ : ℤ),
      2 ≤ L₁ ∧ 2 ≤ L₂ ∧ 1 ≤ d ∧ Nat.gcd d (Int.gcd a₁ a₂) = 1 ∧
      IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
      (4 - ε) * ((L₁ * L₂ : ℕ) : ℝ) <
        ((((Finset.range L₁ ×ˢ Finset.range L₂).filter
          fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card * d : ℕ) : ℝ) ∧
      (2 - ε) * (((L₁ - 1) * (L₂ - 1) : ℕ) : ℝ) <
        (((((Finset.range L₁ ×ˢ Finset.range L₂).filter
          fun u ↦ (d : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card - 2) * d : ℕ) : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (32 / ε)
  set m : ℕ := max 2 m₀
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_eps : 32 / ε < (m : ℝ) :=
    hm₀.trans_le (by exact_mod_cast le_max_right 2 m₀)
  have hm_mul : 32 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_eps
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨hgcd, _, hcard, hnc⟩ := sharp_lattice_packing_witness hm2 hm2
  refine ⟨m + 2, m + 2, m * m + 1, -1, 1, -(m : ℤ), by omega, by omega, by omega,
    hgcd, hnc, ?_, ?_⟩
  · rw [hcard]
    push_cast
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  · rw [hcard]
    simp only [show (4 : ℕ) - 2 = 2 by rfl]
    push_cast
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith

/-! ### 6. Exact Finite Pair-Cover Corollary (`@itkraus`) -/

/-- **Exact Finite Pair-Cover Bound (`ℤ` form, due to `@itkraus`):**
Suppose `p ∈ P` has `gcd(p, gcd(a₁, a₂)) = 1`, its solution set
`B_p = {u ∈ [0, L₁) × [0, L₂) | p ∣ c + a₁ * u.1 + a₂ * u.2}` is non-collinear, every other
`q ∈ P \ {p}` shares a solution with `p` in `[0, L₁) × [0, L₂)`, and every point of `B_p` is
divisible by at most `K` elements of `P`. Then
`(P.card - 2 * K + 1) * p ≤ 2 * (K - 1) * (L₁ - 1) * (L₂ - 1)`. -/
theorem sharp_finite_pair_cover_bound_int {L₁ L₂ p K : ℕ} {c a₁ a₂ : ℤ} {P : Finset ℕ}
    (hpP : p ∈ P) (hgcd : Nat.gcd p (Int.gcd a₁ a₂) = 1)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hcov : ∀ q ∈ P, q ≠ p → ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
      (q : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hcap : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) →
      (P.filter fun (q : ℕ) ↦ (q : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card ≤ K) :
    ((P.card : ℤ) - 2 * (K : ℤ) + 1) * (p : ℤ) ≤
      2 * ((K : ℤ) - 1) * ((L₁ : ℤ) - 1) * ((L₂ : ℤ) - 1) := by
  classical
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set B_p := B.filter fun u ↦ (p : ℤ) ∣ f u
  have hpack := sharp_noncollinear_sub_two_mul_le (L₁ := L₁) (L₂ := L₂) (d := p)
    (c := c) (a₁ := a₁) (a₂ := a₂) hgcd hnc
  have hL_ge : 1 ≤ L₁ ∧ 1 ≤ L₂ := by
    obtain ⟨u, hu, _, _, _, _, _⟩ := hnc
    have huB := (Finset.mem_filter.mp hu).1
    exact ⟨by have := Finset.mem_range.mp (Finset.mem_product.mp huB).1; omega,
      by have := Finset.mem_range.mp (Finset.mem_product.mp huB).2; omega⟩
  have hK_pos : 1 ≤ K := by
    obtain ⟨u, hu, _, _, _, _, _⟩ := hnc
    have huF := Finset.mem_filter.mp hu
    have hp_mem : p ∈ P.filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u :=
      Finset.mem_filter.mpr ⟨hpP, huF.2⟩
    exact (Finset.card_pos.mpr ⟨p, hp_mem⟩).trans_le (hcap u huF.1 huF.2)
  have hBp_ge2 : 2 ≤ B_p.card := by
    obtain ⟨u, hu, v, hv, w, hw, hdet⟩ := hnc
    have huv : u ≠ v := by rintro rfl; unfold det2 at hdet; omega
    have hsub : ({u, v} : Finset (ℕ × ℕ)) ⊆ B_p := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({u, v} : Finset (ℕ × ℕ)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    exact h2 ▸ Finset.card_le_card hsub
  have hcov_sub :
      P.erase p ⊆ B_p.biUnion fun u ↦ (P.erase p).filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqP⟩
    obtain ⟨u, huB, hpu, hqu⟩ := hcov q hqP hqp
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hpu⟩,
      Finset.mem_filter.mpr ⟨hq, hqu⟩⟩
  have hP_sub : P.card - 1 ≤ B_p.card * (K - 1) := by
    have h1 : (P.erase p).card = P.card - 1 := Finset.card_erase_of_mem hpP
    rw [← h1]
    calc (P.erase p).card
        ≤ (B_p.biUnion fun u ↦ (P.erase p).filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u).card :=
          Finset.card_le_card hcov_sub
      _ ≤ ∑ u ∈ B_p, ((P.erase p).filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ B_p, (K - 1) := Finset.sum_le_sum fun u hu ↦ by
          have huF := Finset.mem_filter.mp hu
          have heq : (P.erase p).filter (fun (q : ℕ) ↦ (q : ℤ) ∣ f u) =
              (P.filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u).erase p := by
            ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpP, huF.2⟩)]
          exact Nat.sub_le_sub_right (hcap u huF.1 huF.2) 1
      _ = B_p.card * (K - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨p, hpP⟩
  have hP_int : (P.card : ℤ) - 1 ≤ (B_p.card : ℤ) * ((K : ℤ) - 1) := by
    have : ((P.card - 1 : ℕ) : ℤ) ≤ ((B_p.card * (K - 1) : ℕ) : ℤ) := by exact_mod_cast hP_sub
    rw [Nat.cast_sub hP_pos, Nat.cast_mul, Nat.cast_sub hK_pos] at this
    simpa using this
  have hpack_int : ((B_p.card : ℤ) - 2) * (p : ℤ) ≤
      2 * ((L₁ : ℤ) - 1) * ((L₂ : ℤ) - 1) := by
    have : (((B_p.card - 2) * p : ℕ) : ℤ) ≤ ((2 * (L₁ - 1) * (L₂ - 1) : ℕ) : ℤ) := by
      exact_mod_cast hpack
    rw [Nat.cast_mul, Nat.cast_sub hBp_ge2, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hL_ge.1, Nat.cast_sub hL_ge.2] at this
    simpa using this
  have hsub_int : (P.card : ℤ) - 2 * (K : ℤ) + 1 ≤ ((B_p.card : ℤ) - 2) * ((K : ℤ) - 1) := by
    linarith
  have hK1_nn : (0 : ℤ) ≤ (K : ℤ) - 1 := by omega
  calc ((P.card : ℤ) - 2 * (K : ℤ) + 1) * (p : ℤ)
      ≤ ((B_p.card : ℤ) - 2) * ((K : ℤ) - 1) * (p : ℤ) :=
        mul_le_mul_of_nonneg_right hsub_int (by omega)
    _ = ((K : ℤ) - 1) * (((B_p.card : ℤ) - 2) * (p : ℤ)) := by ring
    _ ≤ ((K : ℤ) - 1) * (2 * ((L₁ : ℤ) - 1) * ((L₂ : ℤ) - 1)) :=
        mul_le_mul_of_nonneg_left hpack_int hK1_nn
    _ = 2 * ((K : ℤ) - 1) * ((L₁ : ℤ) - 1) * ((L₂ : ℤ) - 1) := by ring

/-- **Exact Finite Pair-Cover Bound (`ℕ` form, due to `@itkraus`):**
Unconditional natural-number corollary
`(P.card + 1 - 2 * K) * p ≤ 2 * (K - 1) * (L₁ - 1) * (L₂ - 1)`. -/
theorem sharp_finite_pair_cover_bound {L₁ L₂ p K : ℕ} {c a₁ a₂ : ℤ} {P : Finset ℕ}
    (hpP : p ∈ P) (hgcd : Nat.gcd p (Int.gcd a₁ a₂) = 1)
    (hnc : IsNonCollinear ((Finset.range L₁ ×ˢ Finset.range L₂).filter
      fun u ↦ (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hcov : ∀ q ∈ P, q ≠ p → ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
      (q : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hcap : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      (p : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) →
      (P.filter fun (q : ℕ) ↦ (q : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card ≤ K) :
    (P.card + 1 - 2 * K) * p ≤ 2 * (K - 1) * (L₁ - 1) * (L₂ - 1) := by
  by_cases hle : 2 * K ≤ P.card + 1
  · have hint := sharp_finite_pair_cover_bound_int hpP hgcd hnc hcov hcap
    have hL_ge : 1 ≤ L₁ ∧ 1 ≤ L₂ := by
      obtain ⟨u, hu, _, _, _, _, _⟩ := hnc
      have huB := (Finset.mem_filter.mp hu).1
      exact ⟨by have := Finset.mem_range.mp (Finset.mem_product.mp huB).1; omega,
        by have := Finset.mem_range.mp (Finset.mem_product.mp huB).2; omega⟩
    have hK_pos : 1 ≤ K := by
      obtain ⟨u, hu, _, _, _, _, _⟩ := hnc
      have huF := Finset.mem_filter.mp hu
      exact (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, huF.2⟩⟩).trans_le
        (hcap u huF.1 huF.2)
    have hcast : (((P.card + 1 - 2 * K) * p : ℕ) : ℤ) ≤
        ((2 * (K - 1) * (L₁ - 1) * (L₂ - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hK_pos, Nat.cast_sub hL_ge.1, Nat.cast_sub hL_ge.2]
      push_cast; linarith
    exact_mod_cast hcast
  · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]; exact Nat.zero_le _

end Papers.rank2_umans_wang_refutation

end
