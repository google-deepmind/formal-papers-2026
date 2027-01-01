/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Lib.NumSub
public import Papers.arxiv_2608_30945.RAM.Weighted.Num

/-!
# Multiword subtraction adapter for the weighted Algorithm 4 layout

Wraps `RAM.Lib.SubNum.program` under the interface (`NumAddReg`, `numSubCode`, `numSubCode_spec`)
expected by `RAM/Ops/Contract.lean`. Its five interface registers (`rA`, `rB`, `rLimbW`, `rFr`,
`rOut`) match `RAM.Lib.SubNum.{a, b, ell, fr, outAddr}` identically, and `RAM.Lib.SubNum.exec`
discharges the specification in `28 * d_x + 36 ≤ 34 * d_x + 40` instructions.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

open Cslib.WordRAM

/-! ## Interface registers for `numSubCode`, matching `RAM.Lib.SubNum` -/

namespace NumAddReg
/-- Address of first operand `x`. -/
abbrev rA : Fin 16 := RAM.Lib.SubNum.a
/-- Address of second operand `y`. -/
abbrev rB : Fin 16 := RAM.Lib.SubNum.b
/-- Limb width `ℓ`. -/
abbrev rLimbW : Fin 16 := RAM.Lib.SubNum.ell
/-- Frontier pointer (updated to new frontier). -/
abbrev rFr : Fin 16 := RAM.Lib.SubNum.fr
/-- Output address of `x - y` (old `rFr`). -/
abbrev rOut : Fin 16 := RAM.Lib.SubNum.outAddr
end NumAddReg

section NumSub
open NumAddReg

/-- Subtracts `y ≤ x` in base `2 ^ rLimbW` at the frontier `rFr` by delegating directly to
`RAM.Lib.SubNum.program`. Kept as a thin adapter with the exact signature expected by
`RAM/Ops/Contract.lean`. -/
@[expose] def numSubCode : Code .standard 16 :=
  RAM.Lib.SubNum.program

/-- `numSubCode` is `rand`-free. -/
theorem isRandFree_numSubCode : numSubCode.IsRandFree :=
  RAM.Lib.SubNum.isRandFree

/-- Postcondition of `numSubCode`: stores `xv - yv` at `fr`, advances `rFr`, preserves memory
below `fr` and input registers `rA`, `rB`, `rLimbW`, and leaves memory at or above the new
frontier zero. -/
structure NumSubPost (ℓ a b fr xv yv : ℕ) (s y : Data 16) : Prop where
  /-- Output pointer `rOut` equals the initial frontier `fr`. -/
  regs_rOut_eq : y.regs rOut = fr
  /-- Frontier `rFr` advances past the encoded difference `xv - yv`. -/
  regs_rFr_eq : y.regs rFr = fr + (encodeNum ℓ (xv - yv)).length
  /-- Memory at `fr` holds the base-`2 ^ ℓ` encoding of `xv - yv`. -/
  holdsDiff : HoldsNum y.mem fr ℓ (xv - yv)
  /-- Every memory cell strictly below `fr` is unchanged. -/
  frame_below : ∀ p, p < fr → y.mem p = s.mem p
  /-- Every memory cell at or above the new frontier is `0`. -/
  zero_above : ∀ p, fr + (encodeNum ℓ (xv - yv)).length ≤ p → y.mem p = 0
  /-- Register `rA` still holds `a`. -/
  regs_rA_eq : y.regs rA = a
  /-- Register `rB` still holds `b`. -/
  regs_rB_eq : y.regs rB = b
  /-- Register `rLimbW` still holds `ℓ`. -/
  regs_rLimbW_eq : y.regs rLimbW = ℓ

/-- Specification of `numSubCode`: subtracts `y ≤ x` at the frontier in `34 * d_x + 40`
instructions (via `RAM.Lib.SubNum.exec` in `28 * d_x + 36`), preserving `< fr` and keeping
`≥ new fr` zero. -/
theorem numSubCode_spec {w ℓ a b fr xv yv : ℕ} (hℓ : 1 ≤ ℓ) (hle : yv ≤ xv)
    (hBaseFit : Fits w (2 * 2 ^ ℓ)) (hFrFit : Fits w (fr + 2 + (Nat.digits (2 ^ ℓ) xv).length))
    (haFr : a + (encodeNum ℓ xv).length ≤ fr) (hbFr : b + (encodeNum ℓ yv).length ≤ fr)
    {s : Data 16} (hx : HoldsNum s.mem a ℓ xv) (hy : HoldsNum s.mem b ℓ yv)
    (hzero : ∀ p, fr ≤ p → s.mem p = 0)
    (hrA : s.regs rA = a) (hrB : s.regs rB = b)
    (hrL : s.regs rLimbW = ℓ) (hrFr : s.regs rFr = fr) :
    ∃ y, ExecWithin w numSubCode s y (34 * (Nat.digits (2 ^ ℓ) xv).length + 40) ∧
      NumSubPost ℓ a b fr xv yv s y := by
  have hfBase : Fits w (2 ^ ℓ) := hBaseFit.of_le (by omega)
  have hdisjA : s.regs RAM.Lib.SubNum.a + 2 + RAM.Lib.numDigits (s.regs RAM.Lib.SubNum.ell) xv ≤
      s.regs RAM.Lib.SubNum.fr := by
    rw [hrA, hrL, hrFr]; rw [length_encodeNum] at haFr; dsimp only [RAM.Lib.numDigits]; omega
  have hdisjB : s.regs RAM.Lib.SubNum.b + 2 + RAM.Lib.numDigits (s.regs RAM.Lib.SubNum.ell) yv ≤
      s.regs RAM.Lib.SubNum.fr := by
    rw [hrB, hrL, hrFr]; rw [length_encodeNum] at hbFr; dsimp only [RAM.Lib.numDigits]; omega
  obtain ⟨y, hyExec, hSpec⟩ := RAM.Lib.SubNum.exec s
    (by rw [hrL]; exact hℓ) (by rw [hrL]; exact hfBase) hle
    (by rw [hrA, hrL]; exact hx) (by rw [hrB, hrL]; exact hy)
    hdisjA hdisjB (by rw [hrFr, hrL]; exact hFrFit)
  have hfr' : y.regs rFr = fr + (encodeNum ℓ (xv - yv)).length := by
    rw [hSpec.fr_eq, hrFr, hrL, length_encodeNum]; dsimp only [RAM.Lib.numDigits]; omega
  have hza := hSpec.zeroAbove (by rw [hrFr]; exact hzero)
  refine ⟨y, hyExec.mono (by rw [hrL]; dsimp only [RAM.Lib.numDigits]; omega),
    ⟨hSpec.out_eq.trans hrFr, hfr', ?_, ?_, ?_, hSpec.a_eq.trans hrA, hSpec.b_eq.trans hrB,
      hSpec.ell_eq.trans hrL⟩⟩
  · simpa only [hrFr, hrL] using hSpec.holds
  · intro p hp
    exact hSpec.frame.eq_of_lt (by rw [hrFr]; exact hp)
  · intro p hp
    exact hza p (by rw [hfr']; exact hp)

end NumSub

end Papers.arxiv_2608_30945.RAM.Weighted

end
