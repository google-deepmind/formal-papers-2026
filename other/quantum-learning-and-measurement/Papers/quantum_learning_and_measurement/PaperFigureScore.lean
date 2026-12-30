/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperFigureWalk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact nonnegative integer tallies for all 26 bins and the median and maximum cutoffs
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `stamp` is given by `1+65536*((if 2815 ≤ t then 1 else 0) + 65536*((if 2825 ≤ t then 1 else 0)
+ 65536*((if 4465 ≤ t then 1 else 0) + 65536*((if 4475 ≤ t then 1 else 0) + 65536*(65536^k)))))`.
-/
def stamp (t k : ℕ) : ℕ :=
  1+65536*((if 2815 ≤ t then 1 else 0) + 65536*((if 2825 ≤ t then 1 else 0) +
    65536*((if 4465 ≤ t then 1 else 0) + 65536*((if 4475 ≤ t then 1 else 0) +
    65536*(65536^k)))))

/-- `placeN` in exact nonnegative integer tallies for all 26 bins and the median and maximum
cutoffs. -/
def placeN (u : ℕ) :=
  let d := (17*mesh)*(17*mesh)
  let t := 10000*u*u/d
  let k := (650*u*u + d)/(6*d)
  stamp t k

/-- `addFirst` in exact nonnegative integer tallies for all 26 bins and the median and maximum
cutoffs. -/
def addFirst (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addFirst f n + f n

/-- `countCode` in exact nonnegative integer tallies for all 26 bins and the median and maximum
cutoffs. -/
def countCode (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, g, u => placeN (progress u g + e)
  | s+1,g,u => addFirst (fun a => countCode e s (g-a) (progress u a)) (g+1)

lemma stamp_mono {t k t' k' : ℕ} (ht : t ≤ t') (hk : k ≤ k') :
    stamp t k ≤ stamp t' k' := by
  have hm (b : ℕ) : (if b ≤ t then 1 else 0 : ℕ) ≤ (if b ≤ t' then 1 else 0) := by
    split_ifs <;> omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 65536) hk
  have h1 := hm 2815
  have h2 := hm 2825
  have h3 := hm 4465
  have h4 := hm 4475
  unfold stamp
  omega

/-- `indexR` is given by `⌊(650*x+1)/6⌋₊`. -/
def indexR (x : ℝ) := ⌊(650*x+1)/6⌋₊
/-- `testR` is given by `⌊10000*x⌋₊`. -/
def testR (x : ℝ) := ⌊10000*x⌋₊
/-- `stampR` is given by `stamp (testR x) (indexR x)`. -/
def stampR (x : ℝ) := stamp (testR x) (indexR x)

theorem stampR_mono : Monotone stampR := by
  intro a b hab
  exact stamp_mono (Nat.floor_mono (by linarith only [hab] : 10000*a ≤ 10000*b))
    (Nat.floor_mono (by linarith only [hab] : (650*a+1)/6 ≤ (650*b+1)/6))

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
