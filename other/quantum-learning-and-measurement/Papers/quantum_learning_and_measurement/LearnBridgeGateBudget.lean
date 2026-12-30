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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Eligibility and actual rounded charges of every prescribed stage
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}

open scoped Classical in
/-- Fields of `Valid` for eligibility and actual rounded charges of every prescribed stage:
`trim`, `available`, `fee`. -/
structure Valid (B : BinaryDevice) (t h x : ℝ) (N : ℕ) (steps : Fin (L + 1) → ℕ) : Prop where
  /-- `Valid.trim` has type `Trim x N L`. -/
  trim : Trim x N L
  /-- `Valid.available` has type `∀ i, Budget B h t (rung x L i.val) (i.val+1) (steps i)`. -/
  available : ∀ i, Budget B h t (rung x L i.val) (i.val+1) (steps i)
  /-- `Valid.fee` has type `∀ i, steps i * B.κ ≤`. -/
  fee : ∀ i, steps i * B.κ ≤
    32 * (request B t 0 (rung x L i.val) (i.val+1) + Real.log x * surcharge t h)

open scoped Classical in
theorem valid (B : BinaryDevice) (ht : 0 < t) (ht' : t ≤ 1) (hh : 0 ≤ h)
    (hl : Trim x N L) : Valid B t h x N (orders B t h x L) := by
  have h1 (i : Fin (L+1)) : 1 ≤ (i.val:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have h2 (i : Fin (L+1)) :
      1 ≤ 8 * allocation B t h x L i.val :=
    (request_one B ht ht' hh (h1 i) (hl.adapt.linear (Nat.le_of_lt_succ i.isLt))).trans
      (allocation_lower B ht hh hl (Nat.le_of_lt_succ i.isLt))
  refine ⟨hl,fun i => ?_,fun i => ?_⟩
  · have hi := Nat.le_of_lt_succ i.isLt
    refine proposal ht le_rfl hh (h1 i) (hl.adapt.linear hi) ?_
    exact (allocation_lower B ht hh hl hi).trans
      ((Nat.le_ceil _).trans (Original.effective B _))
  have hm : 1 ≤ effective B t h x L i.val := (h2 i).trans (Nat.le_ceil _)
  have hu : effective B t h x L i.val < 8 * allocation B t h x L i.val + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans (h2 i))
  refine (taps_le B hm).trans ?_
  linarith [h2 i,allocation_upper B (h := h) ht hl i.val]

open scoped Classical in
theorem exact_band (B : BinaryDevice) (hd : Cover s δ J) (hℓ : ℓ ≤ J) (N : ℕ) :
    ∃ L, Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (2 * size ℓ) N
      (orders B (Project.quota s δ J ℓ) (Project.height s ℓ) (2 * size ℓ) L) := by
  obtain ⟨L,hL⟩ := trim (by linarith [size_one ℓ] : 2 ≤ 2 * size ℓ) N
  exact ⟨L,valid B (Project.quota_pos _ hd.accuracy _ _)
    ((Project.quota_le hd.positive hd.accuracy hℓ).trans hd.small) (Project.height_nn _ _) hL⟩


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
