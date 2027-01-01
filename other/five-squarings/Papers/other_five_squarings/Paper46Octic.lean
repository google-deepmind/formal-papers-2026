/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace Papers.other_five_squarings

@[expose] public section

/-!
# A monic octic as a quartic square plus a cubic

The coefficients in degrees seven down to four determine those of the
quartic in that order. Each step divides by two, regardless of the octic.
-/

namespace Paper46Octic

open Polynomial

/-- Match the five leading coefficients of a monic octic by a square.
The four remaining coefficients need no sign or nonvanishing assumptions. -/
theorem monic_octic_decomposition (W : ℝ[X]) (hW : W.Monic) (hd : W.natDegree = 8) :
    ∃ a b c d e f g h : ℝ,
      W = (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ^ 2 +
          (C e * X ^ 3 + C f * X ^ 2 + C g * X + C h) := by
  let a := W.coeff 7 / 2
  let b := (W.coeff 6 - a ^ 2) / 2
  let c := (W.coeff 5 - 2 * a * b) / 2
  let d := (W.coeff 4 - 2 * a * c - b ^ 2) / 2
  have h7 : W.coeff 7 = 2 * a := by unfold a; ring
  have h6 : W.coeff 6 = 2 * b + a ^ 2 := by unfold b; ring
  have h5 : W.coeff 5 = 2 * c + 2 * a * b := by unfold c; ring
  have h4 : W.coeff 4 = 2 * d + 2 * a * c + b ^ 2 := by unfold d; ring
  refine ⟨a, b, c, d, W.coeff 3 - 2 * a * d - 2 * b * c,
    W.coeff 2 - 2 * b * d - c ^ 2, W.coeff 1 - 2 * c * d, W.coeff 0 - d ^ 2, ?_⟩
  have he := hW.as_sum
  rw [hd] at he
  norm_num [Finset.sum_range_succ] at he
  rw [h7, h6, h5, h4] at he
  refine he.trans ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

end Paper46Octic

end

end Papers.other_five_squarings
