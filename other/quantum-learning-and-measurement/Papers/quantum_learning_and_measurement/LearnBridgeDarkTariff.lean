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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSurcharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One common summable envelope for all band counts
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
/-- `basicFee` is given by `scanVolume B δ J r + 1/δ^2`. -/
def basicFee (B : BinaryDevice) (δ : ℝ) (J r : ℕ) :=
  scanVolume B δ J r + 1/δ^2

open scoped Classical in
/-- `denseEdge` is given by `if ℓ ≤ K then size ℓ / size K else 0`. -/
def denseEdge (K ℓ : ℕ) := if ℓ ≤ K then size ℓ / size K else 0

open scoped Classical in
/-- `decay` is given by `1 / dyad ℓ (order s / 4)`. -/
def decay (s : ℝ) (ℓ : ℕ) := 1 / dyad ℓ (order s / 4)

open scoped Classical in
/-- `share` is given by `edge J ℓ + decay s ℓ + denseEdge K ℓ`. -/
def share (s : ℝ) (K J ℓ : ℕ) := edge J ℓ + decay s ℓ + denseEdge K ℓ

open scoped Classical in
/-- `tariff` is given by `basicFee B δ J r * share s K J ℓ`. -/
def tariff (B : BinaryDevice) (s δ : ℝ) (K J r ℓ : ℕ) :=
  basicFee B δ J r * share s K J ℓ

open scoped Classical in
theorem basicFee_pos (B : BinaryDevice) (hδ : 0 < δ) (J r : ℕ) :
    0 < basicFee B δ J r :=
  add_pos (scanVolume_pos B hδ J r) (by positivity)

open scoped Classical in
theorem denseEdge_nonneg (K ℓ : ℕ) : 0 ≤ denseEdge K ℓ := by
  have := size_pos K
  have := size_pos ℓ
  unfold denseEdge
  split <;> positivity

open scoped Classical in
theorem decay_pos (s : ℝ) (ℓ : ℕ) : 0 < decay s ℓ :=
  one_div_pos.mpr (dyad_pos _ _)

open scoped Classical in
theorem share_pos (s : ℝ) (K J ℓ : ℕ) : 0 < share s K J ℓ :=
  add_pos_of_pos_of_nonneg (add_pos (edge_pos _ _) (decay_pos _ _)) (denseEdge_nonneg _ _)

open scoped Classical in
theorem tariff_pos (B : BinaryDevice) (s : ℝ) (hδ : 0 < δ) (K J r ℓ : ℕ) :
    0 < tariff B s δ K J r ℓ := mul_pos (basicFee_pos B hδ _ _) (share_pos _ _ _ _)

open scoped Classical in
theorem tariff_parts (B : BinaryDevice) (s : ℝ) (hδ : 0 < δ) (K J r ℓ : ℕ) :
    scanVolume B δ J r * edge J ℓ ≤ tariff B s δ K J r ℓ ∧
    scanVolume B δ J r * denseEdge K ℓ ≤ tariff B s δ K J r ℓ ∧
    1/δ^2 * edge J ℓ ≤ tariff B s δ K J r ℓ ∧
    1/δ^2 * decay s ℓ ≤ tariff B s δ K J r ℓ := by
  have hh := scanVolume_pos B hδ J r
  have he := edge_pos J ℓ
  have hd := decay_pos s ℓ
  have hw := denseEdge_nonneg K ℓ
  have ht := basicFee_pos B hδ J r
  have hs₁ : edge J ℓ ≤ share s K J ℓ := by unfold share; linarith
  have hs₂ : denseEdge K ℓ ≤ share s K J ℓ := by unfold share; linarith
  have hs₃ : decay s ℓ ≤ share s K J ℓ := by unfold share; linarith
  have ha : scanVolume B δ J r ≤ basicFee B δ J r := le_add_of_nonneg_right (by positivity)
  have hb : 1/δ^2 ≤ basicFee B δ J r := le_add_of_nonneg_left hh.le
  exact ⟨mul_le_mul ha hs₁ he.le ht.le,mul_le_mul ha hs₂ hw ht.le,
    mul_le_mul hb hs₁ he.le ht.le,mul_le_mul hb hs₃ hd.le ht.le⟩

open scoped Classical in
theorem dense_sum (K J : ℕ) : ∑ ℓ ∈ range (J+1), denseEdge K ℓ ≤ geom 1 := by
  refine le_trans (b := ∑ ℓ ∈ range (max J K + 1), denseEdge K ℓ)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => denseEdge_nonneg _ _)) ?_
  rw [← sum_subset (s₁ := range (K+1)) (range_mono (by omega))]
  · refine le_trans (le_of_eq ?_) (geom_reverse K zero_lt_one)
    exact sum_congr rfl fun i hi => by
      rw [denseEdge,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),dyad_one,dyad_one]
  intro i _ hi
  rw [denseEdge,ite_eq_right (by simp at hi; omega : ¬ i ≤ K)]

open scoped Classical in
/-- `shareSum` is given by `geom (1/4) + geom (order s / 4) + geom 1`. -/
def shareSum (s : ℝ) := geom (1/4) + geom (order s / 4) + geom 1

open scoped Classical in
theorem tariff_sum (B : BinaryDevice) (hs : 0 < s) (hδ : 0 < δ) (K J r : ℕ) :
    ∑ ℓ ∈ range (J+1), tariff B s δ K J r ℓ ≤ basicFee B δ J r * shareSum s := by
  have := order_pos hs
  simp only [tariff,share,← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (edge_sum J) (geom_sum _ (by positivity))) (dense_sum _ _))
    (basicFee_pos B hδ _ _).le


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
