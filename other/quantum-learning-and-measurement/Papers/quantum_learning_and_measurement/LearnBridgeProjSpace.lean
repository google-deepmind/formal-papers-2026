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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTiling
public import Papers.quantum_learning_and_measurement.LearnBridgeBiasEuclidean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real parity spaces on the nonnegative dyadic bands
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

open scoped Classical in
/-- `band` is given by `(shell ℓ).filter fun n => 0 ≤ n`. -/
def band (ℓ : ℕ) := (shell ℓ).filter fun n => 0 ≤ n

open scoped Classical in
/-- Abbreviation for `↥(band ℓ)`. -/
abbrev Index (ℓ : ℕ) := ↥(band ℓ)
open scoped Classical in
/-- Abbreviation for `EuclideanSpace ℝ (Index ℓ)`. -/
abbrev E (ℓ : ℕ) := EuclideanSpace ℝ (Index ℓ)

open scoped Classical in
theorem card (ℓ : ℕ) : (Fintype.card (Index ℓ) : ℝ) ≤ 4 * size ℓ := by
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (shell_card ℓ)

open scoped Classical in
theorem freq (i : Index ℓ) (h : ℓ ≠ 0) : size ℓ ≤ |(i.val:ℝ)| :=
  shell_frequency h (mem_filter.mp i.property).1

open scoped Classical in
theorem subsum (ℓ : ℕ) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Index ℓ, f i.val ≤ ∑ n ∈ shell ℓ, f n := by
  refine sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_
    (fun _ _ => le_rfl) (fun i _ _ => hf i)
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp x.property).1

open scoped Classical in
/-- `term` is given by `Leak.inverse n ^ 2 * ∑ k ∈ range l, c n k * Leak.inverse n ^ k`. -/
def term (c : ℤ → ℕ → ℝ) (l : ℕ) (n : ℤ) :=
  Leak.inverse n ^ 2 * ∑ k ∈ range l, c n k * Leak.inverse n ^ k

open scoped Classical in
/-- `power` in real parity spaces on the nonnegative dyadic bands. -/
def power (l ℓ : ℕ) : Submodule ℝ (E ℓ) where
  carrier := {x | ∃ c : ℤ → ℕ → ℝ, (∀ m n, Even (m-n) → c m = c n) ∧
    ∀ i : Index ℓ, x i = term c l i.val}
  zero_mem' := by
    exact ⟨fun _ _ => 0,fun _ _ _ => rfl,fun i => by simp [term]⟩
  add_mem' := by
    rintro x y ⟨c,hc,ex⟩ ⟨a,ha,ey⟩
    exact ⟨c+a,fun m n h => by simp only [Pi.add_apply,hc m n h,ha m n h],
      fun i => by simp only [PiLp.add_apply,ex,ey,term,Pi.add_apply,add_mul,sum_add_distrib,
          mul_add]⟩
  smul_mem' := by
    rintro a x ⟨c,hc,ex⟩
    exact ⟨a • c,fun m n h => by simp only [Pi.smul_apply,hc m n h],
      fun i => by
        simp only [PiLp.smul_apply,ex,term,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
        rw [mul_left_comm]⟩

open scoped Classical in
/-- `Active` is given by `1 < s ∧ ℓ ≠ 0`. -/
def Active (s : ℝ) (ℓ : ℕ) := 1 < s ∧ ℓ ≠ 0

open scoped Classical in
/-- `space` is given by `if Active s ℓ then power ⌊s⌋₊ ℓ else ⊥`. -/
def space (s : ℝ) (ℓ : ℕ) : Submodule ℝ (E ℓ) :=
  if Active s ℓ then power ⌊s⌋₊ ℓ else ⊥

open scoped Classical in
/-- `entry` is given by `((space s ℓ).starProjection (EuclideanSpace.single j 1)) i`. -/
def entry (s : ℝ) (i j : Index ℓ) : ℝ :=
  ((space s ℓ).starProjection (EuclideanSpace.single j 1)) i

open scoped Classical in
theorem column (s : ℝ) (j : Index ℓ) :
    (space s ℓ).starProjection (EuclideanSpace.single j 1) ∈ space s ℓ := by
  rw [Submodule.starProjection_apply]
  exact Subtype.property _

open scoped Classical in
theorem inactive (h : ¬Active s ℓ) (i j : Index ℓ) : entry s i j = 0 := by
  simp [entry,space,h]

open scoped Classical in
theorem symm (s : ℝ) (i j : Index ℓ) : entry s i j = entry s j i := by
  have h := (space s ℓ).starProjection_isSymmetric
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  simpa [entry,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left] using h

open scoped Classical in
theorem apply (s : ℝ) (x : E ℓ) (i : Index ℓ) :
    (space s ℓ).starProjection x i = ∑ j, entry s i j * x j := by
  have h := (space s ℓ).starProjection_isSymmetric x (EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right,PiLp.inner_apply] at h
  simp_rw [symm s i]
  simpa [entry,Real.inner_apply] using h

open scoped Classical in
theorem fixed {x : Index ℓ → ℝ} (hx : (WithLp.toLp 2 x : E ℓ) ∈ space s ℓ) (i : Index ℓ) :
    ∑ j, entry s i j * x j = x i := by
  have h := apply s (WithLp.toLp 2 x) i
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
  exact h.symm


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
