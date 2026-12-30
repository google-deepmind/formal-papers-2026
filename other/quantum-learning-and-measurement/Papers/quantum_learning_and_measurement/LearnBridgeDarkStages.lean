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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkProposal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Screening records, decisions and integer charges on an individual frequency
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

variable {steps : Fin (m₀ + 1) → ℕ} {U : Feature ι}

open scoped Classical in
/-- Abbreviation for `∀ i, Data ι (steps i)`. -/
abbrev Sheet (ι : Type) (steps : Fin (m₀ + 1) → ℕ) := ∀ i, Data ι (steps i)

open scoped Classical in
instance sheetFinite (ι : Type) [Fintype ι] (steps : Fin (m₀ + 1) → ℕ) :
    Fintype (Sheet ι steps) := Pi.instFintype

open scoped Classical in
/-- `screen` in screening records, decisions and integer charges on an individual frequency. -/
def screen (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (steps : Fin (m₀ + 1) → ℕ) : Law (Sheet ι steps) :=
  independent (Y := fun i => Data ι (steps i)) (fun i => observe B T P n (steps i))

open scoped Classical in
/-- `Ready` is given by `∀ i : Fin (m₀+1), i.val < j → Keep B T u U (w i)`. -/
def Ready (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) (j : ℕ) := ∀ i : Fin (m₀+1), i.val < j → Keep B T u U (w i)

open scoped Classical in
/-- `Passed` is given by `Ready B T u U w (m₀+1)`. -/
def Passed (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) := Ready B T u U w (m₀+1)

open scoped Classical in
/-- `asked` is given by `if Ready B T u U w i.val then width ι * steps i else 0`. -/
def asked (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) (i : Fin (m₀ + 1)) :=
  if Ready B T u U w i.val then width ι * steps i else 0

open scoped Classical in
/-- `sweepCost` is given by `∑ i, asked B T u U w i`. -/
def sweepCost (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) := ∑ i, asked B T u U w i

open scoped Classical in
/-- `orders` is given by `taps B (request B t h (rung x m i.val) (i.val+1))`. -/
def orders (B : BinaryDevice) (h t x : ℝ) (m : ℕ) (i : Fin (m + 1)) :=
  taps B (request B t h (rung x m i.val) (i.val+1))

open scoped Classical in
/-- `Certified` is given by `∀ i, Budget B h u (rung x m₀ i.val) (i.val+1) (steps i) ∧ steps i *
B.κ ≤ 2 * request B t h (rung x m₀ i.val) (i.val+1)`. -/
def Certified (B : BinaryDevice) (h t u x : ℝ) (steps : Fin (m₀ + 1) → ℕ) : Prop :=
  ∀ i, Budget B h u (rung x m₀ i.val) (i.val+1) (steps i) ∧
    steps i * B.κ ≤ 2 * request B t h (rung x m₀ i.val) (i.val+1)

open scoped Classical in
theorem certified (B : BinaryDevice) (hl : Ladder x r m₀) (hh : 0 ≤ h)
    (ht : 0 < t) (ht' : t ≤ 1) (hu : t ≤ u) :
    Certified B h t u x (orders B h t x m₀) := by
  intro i
  have hi : 1 ≤ (i.val:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hr := hl.linear (Nat.le_of_lt_succ i.isLt)
  exact ⟨proposal ht hu hh hi hr (taps_ge B _),
    taps_le B (request_one B ht ht' hh hi hr)⟩

open scoped Classical in
theorem screen_one (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (steps : Fin (m₀ + 1) → ℕ) (i : Fin (m₀ + 1)) (f : Data ι (steps i) → ℝ) :
    (screen B T P n steps).avg (fun w => f (w i)) = (observe B T P n (steps i)).avg f :=
  independent_one (Y := fun i => Data ι (steps i)) (fun i => observe B T P n (steps i)) i f

open scoped Classical in
theorem asked_cast (B : BinaryDevice) (T : Tuning M G) (u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) (i : Fin (m₀ + 1)) :
    B.κ * (asked B T u U w i : ℝ) =
      width ι * (steps i * B.κ) * mark (Ready B T u U w i.val) := by
  unfold asked mark
  split <;> push_cast <;> ring


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
