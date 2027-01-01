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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkFeature

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The noisy sine and cosine measurement menu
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
/-- `level` is given by `1 + T.amp^2`. -/
def level (T : Tuning M G) := 1 + T.amp^2

open scoped Classical in
theorem level_one (T : Tuning M G) : 1 ≤ level T := le_add_of_nonneg_right (sq_nonneg _)

open scoped Classical in
theorem level_pos (T : Tuning M G) : 0 < level T := zero_lt_one.trans_le (level_one T)

open scoped Classical in
/-- `ideal` is given by `T.event P (signed n z.1) z.2`. -/
def ideal (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (z : Menu ι) :=
  T.event P (signed n z.1) z.2

open scoped Classical in
/-- `weightAt` is given by `if z.2.2.2.1 then 1 else T.band P n`. -/
def weightAt (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (z : Menu ι) :=
  if z.2.2.2.1 then 1 else T.band P n

open scoped Classical in
theorem proxy (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (z : Menu ι) :
    Proxy B (level T) (P.both n) (weightAt T P n z) (ideal T P n z) := by
  have hA := level_one T
  have hw := T.band_nonneg P n
  have hw' := T.band_le P n
  have hb : T.band P n ≤ level T * P.both n :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (P.both_nonneg _)
  have hρ := B.rho_nonneg
  have hρ' := le_mul_of_one_le_left hρ hA
  rcases z with ⟨e,a,b,f,z⟩
  cases f
  · refine ⟨hA,hw,hw'.trans hA,?_,Or.inr hb⟩
    change (T.band P n)^2 * _ ≤ _
    rw [mul_add,mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_left hρ (pow_le_one₀ hw hw')).trans hρ'
    exact (mul_le_of_le_one_right (sq_nonneg _) (ideal T P n _).property.2).trans
      ((by nlinarith : (T.band P n)^2 ≤ T.band P n).trans hb)
  have hp : (ideal T P n (e,a,b,true,z)).val ≤ level T * P.both n := by
    have hh := T.probability_rare P (signed n e) a b z
    rw [Tuning.band,both_signed] at hh
    exact hh.trans hb
  refine ⟨hA,zero_le_one,hA,?_,Or.inl ⟨rfl,hp⟩⟩
  change (1:ℝ)^2 * _ ≤ _
  rw [one_pow,one_mul,mul_add]
  exact add_le_add hρ' hp

open scoped Classical in
/-- Abbreviation for `Menu ι → Outcomes k`. -/
abbrev Data (ι : Type) (k : ℕ) := Menu ι → Outcomes k

open scoped Classical in
instance dataFinite (ι : Type) [Fintype ι] (k : ℕ) : Fintype (Data ι k) := by
  unfold Data
  exact Pi.instFintype

open scoped Classical in
/-- `observe` in the noisy sine and cosine measurement menu. -/
def observe (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (k : ℕ) :
    Law (Data ι k) := independent (Y := fun _ : Menu ι => Outcomes k) (fun z => shots B (ideal T P
        n z) k)

open scoped Classical in
/-- `recover` is given by `fun i => T.estimate (fun z => reading B (y (i.1,z))) i.2.1 i.2.2`. -/
def recover (B : BinaryDevice) (T : Tuning M G) (y : Data ι k) : Feature ι :=
  fun i => T.estimate (fun z => reading B (y (i.1,z))) i.2.1 i.2.2

open scoped Classical in
/-- `discrepancy` is given by `weightAt T P n z * |reading B (y z) - (ideal T P n z).val|`. -/
def discrepancy (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (y : Data ι k) (z : Menu ι) :=
  weightAt T P n z * |reading B (y z) - (ideal T P n z).val|

open scoped Classical in
theorem discrepancy_nonneg (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (y : Data ι k) (z : Menu ι) : 0 ≤ discrepancy B T P n y z :=
  mul_nonneg (proxy B T P n z).nonneg (abs_nonneg _)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
