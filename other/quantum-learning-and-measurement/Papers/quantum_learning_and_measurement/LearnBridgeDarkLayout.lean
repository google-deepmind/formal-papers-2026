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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkExtrapolate
public import Papers.quantum_learning_and_measurement.LearnBridgeBandCutoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two design scales with no upper restriction on the moment exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

open scoped Classical in
/-- Fields of `Cover` for two design scales with no upper restriction on the moment exponent:
`positive`, `accuracy`, `small`, `reach`, `first`. -/
structure Cover (s δ : ℝ) (J : ℕ) : Prop where
  /-- `Cover.positive` has type `0 < s`. -/
  positive : 0 < s
  /-- `Cover.accuracy` has type `0 < δ`. -/
  accuracy : 0 < δ
  /-- `Cover.small` has type `δ ≤ 1`. -/
  small : δ ≤ 1
  /-- `Cover.reach` has type `1 ≤ δ * dyad J s`. -/
  reach : 1 ≤ δ * dyad J s
  /-- `Cover.first` has type `∀ j < J, δ * dyad j s < 1`. -/
  first : ∀ j < J, δ * dyad j s < 1

open scoped Classical in
theorem cover_exists (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ J, Cover s δ J := by
  have he : ∃ j, 1 ≤ δ * dyad j s := by
    obtain ⟨j,hj⟩ := exists_nat_gt (extent s δ)
    refine ⟨j,(extent_reach hs hd).mp (hj.le.trans ?_)⟩
    unfold size
    exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  exact ⟨Nat.find he,hs,hd,hd',Nat.find_spec he,
    fun _ hj => lt_of_not_ge (Nat.find_min he hj)⟩

open scoped Classical in
theorem Cover.extent_le (hd : Cover s δ J) : extent s δ ≤ size J :=
  (extent_reach hd.positive hd.accuracy).mpr hd.reach

open scoped Classical in
theorem Cover.max_size (hd : Cover s δ J) : size J ≤ 2 * extent s δ := by
  have hs := hd.positive
  have h := hd.accuracy
  cases J with
  | zero =>
    rw [size_zero]
    have h₁ : 1 ≤ extent s δ := by
      rw [extent,Real.rpow_neg h.le,← Real.inv_rpow h.le]
      exact Real.one_le_rpow (one_le_inv₀ h |>.mpr hd.small) (by positivity)
    linarith
  | succ j =>
    have hh : size j < extent s δ :=
      lt_of_not_ge (fun hu => (hd.first j (Nat.lt_succ_self _)).not_ge
        ((extent_reach hs h).mp hu))
    rw [size_succ]
    linarith

open scoped Classical in
theorem Cover.tail (hd : Cover s δ J) : 1 / dyad J s ≤ δ :=
  (div_le_iff₀ (dyad_pos _ _)).mpr hd.reach

open scoped Classical in
theorem Cover.ceil (hd : Cover s δ J) : δ * dyad J s ≤ (2:ℝ)^s := by
  have hs := hd.positive
  cases J with
  | zero =>
    rw [dyad_zero,mul_one]
    exact hd.small.trans (Real.one_le_rpow (by norm_num) hs.le)
  | succ j =>
    have h := hd.first j (Nat.lt_succ_self _)
    rw [dyad_mul,← mul_assoc]
    rw [show dyad 1 s = (2:ℝ)^s by simp [dyad,size]]
    exact mul_le_of_le_one_left (by positivity) h.le

open scoped Classical in
/-- Fields of `Layout` for two design scales with no upper restriction on the moment exponent:
`frame`, `dense`, `tiles`, `positive`. -/
structure Layout (s δ : ℝ) (K J : ℕ) : Prop where
  /-- `Layout.frame` has type `Cover s δ J`. -/
  frame : Cover s δ J
  /-- `Layout.dense` has type `Cover (s+1/2) δ K`. -/
  dense : Cover (s+1/2) δ K
  /-- `Layout.tiles` has type `2*⌊s⌋₊ ≤ 2^K`. -/
  tiles : 2*⌊s⌋₊ ≤ 2^K
  /-- `Layout.positive` has type `K ≠ 0`. -/
  positive : K ≠ 0

open scoped Classical in
theorem Layout.le (hd : Layout s δ K J) : K ≤ J := by
  by_contra! h
  exact (hd.dense.first J h).not_ge
    (hd.frame.reach.trans (mul_le_mul_of_nonneg_left
      (dyad_exp J (by linarith : s ≤ s+1/2)) hd.frame.accuracy.le))


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
