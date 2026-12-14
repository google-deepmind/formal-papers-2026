/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs
public import Papers.arxiv_2608_30945.RAM.Lib.NumBasic
public import Papers.arxiv_2608_30945.RAM.Lib.NumBits
public import Papers.arxiv_2608_30945.RAM.Lib.NumAdd
public import Papers.arxiv_2608_30945.RAM.Lib.NumSub
public import Papers.arxiv_2608_30945.RAM.Lib.NumSum
public import Papers.arxiv_2608_30945.RAM.Lib.NumConvert

/-!
# Multiword integer routines on the word RAM

This module re-exports the multiword integer representation predicates and structured word-RAM
routines of `Papers.arxiv_2608_30945.RAM.Lib`:

* `NumDefs`: frame predicates (`MemUnchangedOutside`, `ZeroAbove`), representation predicates
  (`HoldsNum`, `HoldsInt`, `numDigits`, `intDigits`), and base-`2 ^ ℓ` digit lemmas.
* `NumBasic`: `SkipNum` (`O(1)`), `WriteZero`, `WriteWordNum`, `NegateNum`, `ReadWord`,
  `CompareNum`, and `MinAddr`.
* `NumBits`: `IntBitsCode` (`numBits` / `MinCostFlow.intBits`), `ScanNumAddrs`, and `PrefixSum`.
* `NumAdd`: `memSlice` lemmas and `AddNum` (multiword addition).
* `NumSub`: `SubNum` (multiword subtraction for `v ≤ u`).
* `NumSum`: `SumNums` (amortized linear-time sum of a list of multiword numbers).
* `NumConvert`: `ConvertInt` (linear-time signed base conversion `2 ^ ℓ → 2 ^ ℓ'`).
-/
