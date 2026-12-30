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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorPartition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One common finite partition for finitely many scores with different null sets
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
variable [MeasurableSpace Y] {ν : Measure Y} {q : Y → ℝ} {δ : ℝ}

open scoped Classical in
/-- `bucket` has type `Fin (n+2)` in one common finite partition for finitely many scores with
different null sets. -/
def bucket (n : ℕ) (k : ℕ) : Fin (n+2) := ⟨min n k + 1,by omega⟩

open scoped Classical in
theorem bucket_ne (n k : ℕ) : bucket n k ≠ 0 := by
  unfold bucket
  simp

open scoped Classical in
theorem bucket_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (h : bucket n ⌊n * a⌋₊ = bucket n ⌊n * b⌋₊) :
    (n:ℝ) * a ≤ n*b + 1 := by
  have hf (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : ⌊n*x⌋₊ ≤ n :=
    (Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2)).trans_eq
      (Nat.floor_natCast _)
  have hh := congrArg Fin.val h
  simp only [bucket,min_eq_right (hf a ha),min_eq_right (hf b hb),Nat.add_right_cancel_iff] at hh
  refine (Nat.lt_floor_add_one _).le.trans ?_
  rw [hh]
  exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hb.1)) le_rfl

open scoped Classical in
theorem bucket_ae (h : AEMeasurable q ν) (hu : ∀ y, q y ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (he : 1 / (n + 1 : ℝ) < δ) :
    ∃ f : Y → Fin (n+3), Measurable f ∧
      ∀ᵐ y ∂ν, ∀ z, f y = f z → q y ≤ q z + δ := by
  obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h.ae_eq_mk)
  let k := n+1
  let f (y : Y) := if y ∈ s then (0 : Fin (k+2)) else bucket k ⌊k * h.mk q y⌋₊
  have hf : Measurable f := by
    have hn : Measurable (Nat.floor : ℝ → ℕ) := (Nat.floor_mono).measurable
    exact Measurable.ite hm measurable_const ((measurable_of_countable (bucket k)).comp
      (hn.comp (measurable_const.mul h.measurable_mk)))
  refine ⟨f,hf,?_⟩
  have hy : ∀ᵐ y ∂ν, y ∉ s := by simp [ae_iff,hz]
  have eq (y : Y) (h : y ∉ s) : q y = _ := not_not.mp (fun he => h (hs he))
  filter_upwards [hy] with y hy
  intro z heq
  by_cases hz : z ∈ s
  · simp only [f,ite_eq_right hy,ite_eq_left hz,bucket_ne] at heq
  simp only [f,ite_eq_right hy,ite_eq_right hz,← eq y hy,← eq z hz] at heq
  have h₁ := bucket_le (hu y) (hu z) k heq
  have hk : (0:ℝ) < k := by unfold k; positivity
  have h₂ : 1/(k:ℝ) < δ := by simpa [k] using he
  have h₃ := (div_lt_iff₀ hk).mp h₂
  apply le_of_mul_le_mul_left _ hk
  linarith


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
