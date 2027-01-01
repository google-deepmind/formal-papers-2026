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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkMGF

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Debiasing a binary channel and clipping to the physical interval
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

open scoped Classical in
/-- `seen` has type `Set.Icc (0:ℝ) 1` in debiasing a binary channel and clipping to the physical
interval. -/
def seen (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) : Set.Icc (0:ℝ) 1 :=
  ⟨B.b + B.κ * p.val, by
    constructor
    · exact add_nonneg B.lower (mul_nonneg B.contrast.le p.property.1)
    · linarith [B.upper,B.valid,mul_le_mul_of_nonneg_left p.property.2 B.contrast.le]⟩

open scoped Classical in
theorem seen_channel (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) :
    coin (seen B p) = B.noisy (coin p) := by
  have h : (coin (seen B p)).p = (B.noisy (coin p)).p := by
    funext y
    cases y <;> simp [coin,seen,BinaryDevice.noisy,BinaryDevice.background]
    ring
  cases hx : coin (seen B p)
  cases hy : B.noisy (coin p)
  simp only [hx,hy] at h
  congr

open scoped Classical in
theorem seen_value (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) :
    (seen B p).val = B.κ * (B.ρ + p.val) := by rw [mul_add,B.from_rho]; rfl

open scoped Classical in
/-- `shots` is given by `iid (coin (seen B p)) k`. -/
def shots (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) (k : ℕ) :=
  iid (coin (seen B p)) k

open scoped Classical in
/-- `reading` is given by `min 1 (max 0 ((frequency w - B.b) / B.κ))`. -/
def reading (B : BinaryDevice) (w : Outcomes k) :=
  min 1 (max 0 ((frequency w - B.b) / B.κ))

open scoped Classical in
theorem reading_range (B : BinaryDevice) (w : Outcomes k) : reading B w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

open scoped Classical in
theorem reading_one (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) (w : Outcomes k) :
    |reading B w - p.val| ≤ 1 := by
  have h := reading_range B w
  exact abs_le.mpr ⟨by linarith [h.1,p.property.2],by linarith [h.2,p.property.1]⟩

open scoped Classical in
theorem reading_error (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) (w : Outcomes k) :
    (k:ℝ) * B.κ * |reading B w - p.val| ≤ |count w - k*(seen B p).val| := by
  rcases k.eq_zero_or_pos with hk | hk
  · simp [hk]
  have h : |reading B w - p.val| ≤ |(frequency w - B.b)/B.κ - p.val| := by
    unfold reading
    have := p.property.1
    have := p.property.2
    grind
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) B.contrast.le)).trans_eq ?_
  rw [← abs_of_pos (mul_pos (Nat.cast_pos.mpr hk) B.contrast),← abs_mul]
  have hκ := B.contrast
  unfold frequency count seen
  congr 1
  dsimp
  field_simp
  ring

open scoped Classical in
theorem reading_mgf (B : BinaryDevice) (p : Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (k : ℕ) :
    (shots B p k).avg (fun w => Real.exp (k * B.κ * x * |reading B w - p.val|)) ≤
      2 * Real.exp (k * B.κ * x * ((B.ρ+p.val)*(Real.exp x - 1))) := by
  refine le_trans ?_ ((absolute_mgf (seen B p) hx k).trans_eq ?_)
  · refine Law.mono _ fun w => Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_left (reading_error B p w) hx]
  rw [seen_value]
  ring_nf


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
