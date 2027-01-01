/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Recovering a sharp edge count from one sharp incidence bound

The correction term `A` is arbitrary. The ordinary bound has `A = 0`, while
the refined bound has `A = (d - 1) * Δ`. Positivity of the coefficient of
the edge count is essential, and uses the stated range of the face index.
-/

namespace Cubical.MPW

/-- In an individual non-facet inequality equality forces equality for edges.
The coefficient of the edge surplus is `choose (d-1) (i-1)`. -/
theorem edge_eq_of_face_eq {d i N e F A : ℕ} (hi : 1 ≤ i) (hid : i ≤ d)
    (hedge : (d + 1) * N + A ≤ 2 * e + 2 ^ d)
    (hinc : 2 * (d - 1).choose (i - 1) * e ≤
      2 ^ i * F + (i - 1) * d.choose i * N)
    (heq : (d.choose i + (d - 1).choose (i - 1)) * N +
      (d - 1).choose (i - 1) * A = 2 ^ i * F + 2 ^ d * (d - 1).choose (i - 1)) :
    (d + 1) * N + A = 2 * e + 2 ^ d := by
  let c := (d - 1).choose (i - 1)
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hdi : d * c = d.choose i * i := by
    have hd' : d - 1 + 1 = d := by omega
    have hi' : i - 1 + 1 = i := by omega
    simpa only [hd', hi'] using Nat.add_one_mul_choose_eq (d - 1) (i - 1)
  apply le_antisymm hedge
  apply Nat.le_of_mul_le_mul_left _ hc
  change 2 * c * e ≤ _ at hinc
  change (d.choose i + c) * N + c * A = 2 ^ i * F + 2 ^ d * c at heq
  calc
    c * (2 * e + 2 ^ d) = 2 * c * e + 2 ^ d * c := by ring
    _ ≤ 2 ^ i * F + (i - 1) * d.choose i * N + 2 ^ d * c := Nat.add_le_add_right hinc _
    _ = (d.choose i + c) * N + c * A + (i - 1) * d.choose i * N := by
      rw [heq]
      ring
    _ = (d.choose i * (i - 1 + 1) + c) * N + c * A := by ring
    _ = c * ((d + 1) * N + A) := by
      rw [Nat.sub_add_cancel hi, ← hdi]
      ring

/-- The same implication for the facet inequality in its undivided form.
The coefficient of the edge surplus is now `d - 2`. -/
theorem edge_eq_of_facet_eq {d N e F A : ℕ} (hd : 3 ≤ d)
    (hedge : (d + 1) * N + A ≤ 2 * e + 2 ^ d)
    (hinc : 2 * (d - 2) * e ≤ 2 ^ (d - 1) * F + d * (d - 3) * N)
    (heq : 2 * (d - 1) * N + (d - 2) * A =
      2 ^ (d - 1) * F + (d - 2) * 2 ^ d) :
    (d + 1) * N + A = 2 * e + 2 ^ d := by
  have hcoeff : (d - 2) * (d + 1) = 2 * (d - 1) + d * (d - 3) := by
    have h₁ : d - 1 + 1 = d := by omega
    have h₂ : d - 2 + 2 = d := by omega
    have h₃ : d - 3 + 3 = d := by omega
    nlinarith
  apply le_antisymm hedge
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d - 2 by omega)
  calc
    (d - 2) * (2 * e + 2 ^ d) = 2 * (d - 2) * e + (d - 2) * 2 ^ d := by ring
    _ ≤ 2 ^ (d - 1) * F + d * (d - 3) * N + (d - 2) * 2 ^ d :=
      Nat.add_le_add_right hinc _
    _ = 2 * (d - 1) * N + (d - 2) * A + d * (d - 3) * N := by rw [heq]; ring
    _ = (2 * (d - 1) + d * (d - 3)) * N + (d - 2) * A := by ring
    _ = (d - 2) * ((d + 1) * N + A) := by rw [← hcoeff]; ring

end Cubical.MPW

namespace Cubical.Counting

/-- Equality in the average forces equality before averaging, in both
colourings, not just for a choice of the larger colour class. -/
theorem both_asymmetric_eq {d b w e : ℕ} (hd : 1 ≤ d)
    (hb : d * b + w ≤ e + 2 ^ (d - 1))
    (hw : d * w + b ≤ e + 2 ^ (d - 1))
    (heq : (d + 1) * (b + w) = 2 * e + 2 ^ d) :
    d * b + w = e + 2 ^ (d - 1) ∧ d * w + b = e + 2 ^ (d - 1) := by
  have hp : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hp, Nat.mul_add, Nat.add_mul, Nat.add_mul] at heq
  omega

/-- With the larger class on the vector side, equality in the refined
inequality forces equality in the corresponding one-sided count. -/
theorem larger_asymmetric_eq {d b w e : ℕ} (hd : 1 ≤ d) (hb : w ≤ b)
    (heq : (d + 1) * (b + w) + (d - 1) * (b - w) = 2 * e + 2 ^ d) :
    d * b + w = e + 2 ^ (d - 1) := by
  have hp : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hcoeff : (d + 1) * (b + w) + (d - 1) * (b - w) = 2 * (d * b + w) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  rw [hcoeff, hp] at heq
  omega

/-- The surplus is additive across a cut along a common cube facet. If it
vanishes on the large polytope, nonnegativity on the pieces forces both
pieces to be sharp. -/
theorem both_pieces_eq {d n n₁ n₂ e e₁ e₂ : ℕ} (hd : 2 ≤ d)
    (hv : n₁ + n₂ = n + 2 ^ (d - 1))
    (he : e₁ + e₂ = e + (d - 1) * 2 ^ (d - 2))
    (h₁ : (d + 1) * n₁ ≤ 2 * e₁ + 2 ^ d)
    (h₂ : (d + 1) * n₂ ≤ 2 * e₂ + 2 ^ d)
    (heq : (d + 1) * n = 2 * e + 2 ^ d) :
    (d + 1) * n₁ = 2 * e₁ + 2 ^ d ∧ (d + 1) * n₂ = 2 * e₂ + 2 ^ d := by
  have hp : 2 ^ (d - 2) * 2 = 2 ^ (d - 1) := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have hp' : 2 ^ (d - 1) * 2 = 2 ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hs : (d + 1) * n₁ + (d + 1) * n₂ =
      2 * e₁ + 2 ^ d + (2 * e₂ + 2 ^ d) := by
    calc
      _ = (d + 1) * n + (d - 1 + 2) * 2 ^ (d - 1) := by
        rw [← Nat.mul_add, hv, Nat.mul_add, show d - 1 + 2 = d + 1 by omega]
      _ = 2 * e + 2 ^ d + ((d - 1) * (2 ^ (d - 2) * 2) + 2 ^ (d - 1) * 2) := by
        rw [heq, hp]
        ring
      _ = 2 * (e₁ + e₂) + 2 ^ d + 2 ^ d := by rw [he, hp']; ring
      _ = _ := by ring
  omega

end Cubical.Counting

end Papers.arxiv_2612_40165
