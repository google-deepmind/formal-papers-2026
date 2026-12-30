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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkScalePrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pilot and reporting samples in one record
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
/-- Fields of `Issue` for pilot and reporting samples in one record: `pre`, `post`. -/
structure Issue where
  /-- `Issue.pre` has type `ℕ`. -/
  pre : ℕ
  /-- `Issue.post` has type `Outcomes pre → ℕ`. -/
  post : Outcomes pre → ℕ

namespace Issue
variable [Nonempty ι]

open scoped Classical in
/-- Abbreviation for `Σ w : Outcomes D.pre, Data ι (D.post w)`. -/
abbrev Record (D : Issue) (ι : Type) :=
  Σ w : Outcomes D.pre, Data ι (D.post w)

open scoped Classical in
/-- `law` is given by `joint (iid (coin (pilot B T P n)) D.pre) (fun w => observe B T P n (D.post
w))`. -/
def law (D : Issue) (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) :
    Law (D.Record ι) :=
  joint (iid (coin (pilot B T P n)) D.pre) (fun w => observe B T P n (D.post w))

open scoped Classical in
/-- `guess` is given by `recover B T y.2`. -/
def guess (D : Issue) (B : BinaryDevice) (T : Tuning M G) (y : D.Record ι) :=
  recover B T y.2

open scoped Classical in
/-- `price` is given by `D.pre + width ι * D.post y.1`. -/
def price (D : Issue) (y : D.Record ι) := D.pre + width ι * D.post y.1

open scoped Classical in
/-- `fixed` is given by `⟨0, fun _ => k⟩`. -/
def fixed (k : ℕ) : Issue := ⟨0, fun _ => k⟩

open scoped Classical in
/-- `adaptive` is given by `⟨k, depth T ι⟩`. -/
def adaptive (T : Tuning M G) (ι : Type) [Fintype ι] (k : ℕ) : Issue := ⟨k, depth T ι⟩

open scoped Classical in
theorem fixed_avg (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (k : ℕ) (f : Data ι k → ℝ) :
    ((fixed k).law B T P n).avg (fun y => f y.2) = (observe B T P n k).avg f := by
  rw [law,joint_avg]
  exact Law.const (iid (coin (pilot B T P n)) 0) ((observe B T P n k).avg f)

open scoped Classical in
/-- `bill` is given by `1/t + (B.ρ+haze M ℓ)/t^2 + extra s δ r ℓ`. -/
def bill (B : BinaryDevice) (M s δ t : ℝ) (r ℓ : ℕ) :=
  1/t + (B.ρ+haze M ℓ)/t^2 + extra s δ r ℓ

open scoped Classical in
/-- `order` is given by `if s = 1 ∧ r ≠ 0 then adaptive T ι (taps B (1/t)) else fixed (taps B
(bill B M s δ t r ℓ))`. -/
def order (B : BinaryDevice) (T : Tuning M G) (ι : Type) [Fintype ι]
    (s δ t : ℝ) (r ℓ : ℕ) : Issue :=
  if s = 1 ∧ r ≠ 0 then adaptive T ι (taps B (1/t))
  else fixed (taps B (bill B M s δ t r ℓ))

open scoped Classical in
theorem bill_lower (B : BinaryDevice) (hm : 0 ≤ M) (s δ t : ℝ) (r ℓ : ℕ) :
    1/t ≤ bill B M s δ t r ℓ := by
  have := haze_nonneg hm ℓ
  have := B.rho_nonneg
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (B.ρ+haze M ℓ)/t^2)).trans
    (le_add_of_nonneg_right (extra_nonneg _ _ _ _))

open scoped Classical in
theorem fixed_bounds (B : BinaryDevice) (hm : 0 ≤ M) (ht : 0 < t) (hδ : 0 < δ)
    (h : ¬(s = 1 ∧ r ≠ 0)) (ℓ : ℕ) :
    let k := taps B (bill B M s δ t r ℓ)
    1 ≤ k*B.κ*t ∧ B.ρ + haze M ℓ ≤ k*B.κ*t^2 ∧ 1/dyad ℓ s ≤ k*B.κ*δ^2 := by
  have hg := taps_ge B (bill B M s δ t r ℓ)
  refine ⟨(div_le_iff₀ ht).mp ((bill_lower B hm s δ t r ℓ).trans hg),
    (div_le_iff₀ (sq_pos_of_pos ht)).mp (le_trans ?_ hg),
    (div_le_iff₀ (sq_pos_of_pos hδ)).mp (le_trans ?_ hg)⟩
  · exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1/t)).trans
      (le_add_of_nonneg_right (extra_nonneg _ _ _ _))
  have := haze_nonneg hm ℓ
  have := B.rho_nonneg
  rw [bill,extra,ite_eq_right h]
  exact le_add_of_nonneg_left (by positivity)


end Issue
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
