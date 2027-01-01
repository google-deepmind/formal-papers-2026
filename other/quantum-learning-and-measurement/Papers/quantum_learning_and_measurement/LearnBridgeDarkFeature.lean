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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSmall
public import Papers.quantum_learning_and_measurement.LearnBridgePilotMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two signed mode matrices as one bounded array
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

open scoped Classical in
/-- Abbreviation for `Bool × ι × ι`. -/
abbrev Index (ι : Type) := Bool × ι × ι
open scoped Classical in
/-- Abbreviation for `Index ι → ℂ`. -/
abbrev Feature (ι : Type) := Index ι → ℂ
open scoped Classical in
/-- Abbreviation for `Bool × Station ι`. -/
abbrev Menu (ι : Type) := Bool × Station ι

open scoped Classical in
/-- `signed` is given by `if e then -n else n`. -/
def signed (n : ℤ) (e : Bool) := if e then -n else n

open scoped Classical in
/-- `target` is given by `fun i => P.mode i.2.1 i.2.2 (signed n i.1)`. -/
def target (P : Spectrum ι M) (n : ℤ) : Feature ι :=
  fun i => P.mode i.2.1 i.2.2 (signed n i.1)

open scoped Classical in
theorem both_signed (P : Spectrum ι M) (n : ℤ) (e : Bool) :
    P.both (signed n e) = P.both n := by
  cases e <;> simp [signed,Spectrum.both,add_comm]

open scoped Classical in
theorem entry_norm (P : Spectrum ι M) (i j : ι) (n : ℤ) :
    ‖P.mode i j n‖ ≤ P.both n := by
  rw [P.mode_gram]
  refine (norm_inner_le_norm _ _).trans ?_
  have h (i : ι) : ‖P.coefficient i n‖^2 ≤ P.power n := by
    rw [← P.power_trace n]
    exact single_le_sum (f := fun j => ‖P.coefficient j n‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [Spectrum.both]
  nlinarith [h i,h j,sq_nonneg (‖P.coefficient i n‖-‖P.coefficient j n‖),P.power_nonneg (-n)]

open scoped Classical in
theorem target_bound (P : Spectrum ι M) (n : ℤ) :
    ‖target P n‖ ≤ P.both n := by
  refine (pi_norm_le_iff_of_nonneg (P.both_nonneg _)).mpr fun i => ?_
  exact (entry_norm P _ _ _).trans_eq (both_signed P n i.1)

open scoped Classical in
/-- `traceFactor` is given by `2 * (Fintype.card ι : ℝ)`. -/
def traceFactor (ι : Type) [Fintype ι] := 2 * (Fintype.card ι : ℝ)

open scoped Classical in
theorem trace_bound (P : Spectrum ι M) (n : ℤ) :
    P.both n ≤ traceFactor ι * ‖target P n‖ := by
  have h (e : Bool) : P.power (signed n e) ≤ Fintype.card ι * ‖target P n‖ := by
    calc
      _ = ‖∑ i, P.mode i i (signed n e)‖ := by
        rw [P.mode_trace,Complex.norm_real,Real.norm_of_nonneg (P.power_nonneg _)]
      _ ≤ _ := (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
        norm_le_pi_norm (target P n) (e,i,i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  have he := add_le_add (h false) (h true)
  simpa [Spectrum.both,signed,traceFactor,two_mul,add_mul] using he


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
