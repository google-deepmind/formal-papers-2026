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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSumThreshold
public import Papers.quantum_learning_and_measurement.LearnBridgeClippedLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single clipped sequence of screening stages for every band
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

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open scoped Classical in
/-- Fields of `Ladder` for A single clipped sequence of screening stages for every band: `large`,
`rounds`, `feedback`, `first`, `stop`. -/
structure Ladder (x : ℝ) (r m : ℕ) : Prop where
  /-- `Ladder.large` has type `1 < x`. -/
  large : 1 < x
  /-- `Ladder.rounds` has type `m ≤ r`. -/
  rounds : m ≤ r
  /-- `Ladder.feedback` has type `r ≠ 0 → m ≠ 0`. -/
  feedback : r ≠ 0 → m ≠ 0
  /-- `Ladder.first` has type `Info.depth (m+1) x = Info.depth (r+1) x`. -/
  first : Info.depth (m+1) x = Info.depth (r+1) x
  /-- `Ladder.stop` has type `∀ i < m, 1 < Info.depth i x`. -/
  stop : ∀ i < m, 1 < Info.depth i x

open scoped Classical in
theorem ladder_exists (hx : 1 < x) (r : ℕ) : ∃ m, Ladder x r m := by
  let he := Info.depth_eventually hx.le
  let q := Nat.find he
  have hq : Info.depth q x = 1 := Nat.find_spec he
  have hh : q ≠ 0 := fun h => hx.ne (by rw [h,Info.depth] at hq; exact hq.symm)
  refine ⟨min r q,hx,min_le_left _ _,?_,?_,?_⟩
  · intro hr
    omega
  · rcases le_total r q with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    exact le_antisymm
      (((Info.depth_decreases hx.le (Nat.le_succ q)).trans_eq hq).trans
        (Info.depth_one _ hx.le))
      (Info.depth_decreases hx.le (by omega))
  intro i hi
  exact lt_of_le_of_ne (Info.depth_one i hx.le)
    (Ne.symm (Nat.find_min he (hi.trans_le (min_le_right _ _))))

open scoped Classical in
/-- `rung` is given by `4 * Info.depth (m+1-i) x`. -/
def rung (x : ℝ) (m i : ℕ) := 4 * Info.depth (m+1-i) x

open scoped Classical in
theorem Ladder.initial (hl : Ladder x r m₀) :
    rung x m₀ 0 = 4 * Info.depth (r+1) x := by rw [rung,Nat.sub_zero,hl.first]

open scoped Classical in
theorem endpoint (x : ℝ) (m : ℕ) : rung x m m = 4 * Info.depth 1 x := by
  rw [rung,show m+1-m=1 by omega]

open scoped Classical in
theorem Ladder.minimum (hl : Ladder x r m₀) (i : ℕ) : 4 ≤ rung x m₀ i := by
  rw [rung]
  linarith [Info.depth_one (m₀+1-i) hl.large.le]

open scoped Classical in
theorem Ladder.next (hl : Ladder x r m₀) (hi : i₀ < m₀) :
    rung x m₀ (i₀+1) ≤ 4 * Real.exp (rung x m₀ i₀ / 4) := by
  have hp := zero_lt_one.trans_le (Info.depth_one (m₀-i₀) hl.large.le)
  rw [rung,rung,show m₀+1-(i₀+1)=m₀-i₀ by omega,
    show m₀+1-i₀=m₀-i₀+1 by omega,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),Info.depth]
  exact mul_le_mul_of_nonneg_left ((Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr
      (le_max_right _ _)))
    (by norm_num)

open scoped Classical in
theorem Ladder.rise (hl : Ladder x r m₀) (hi : i₀ < m₀) (hi' : 2 ≤ i₀) :
    rung x m₀ i₀ + 4 ≤ rung x m₀ (i₀+1) := by
  have h := hl.stop (m₀+1-i₀) (by omega)
  rw [rung,rung,show m₀+1-(i₀+1)=m₀-i₀ by omega]
  rw [show m₀+1-i₀=m₀-i₀+1 by omega,Info.depth] at h ⊢
  rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le]
  linarith [Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le (Info.depth_one (m₀-i₀) hl.large.le))]

open scoped Classical in
theorem Ladder.linear (hl : Ladder x r m₀) (hi : i₀ ≤ m₀) :
    (i₀:ℝ)+1 ≤ rung x m₀ i₀ := by
  induction i₀ with
  | zero => norm_num; linarith [hl.minimum 0]
  | succ i ih =>
    push_cast
    rcases lt_or_ge i 2 with hi' | hi'
    · have hh : (i:ℝ) < 2 := by exact_mod_cast hi'
      linarith [hl.minimum (i+1)]
    linarith [ih (by omega),hl.rise (by omega : i < m₀) hi']


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
