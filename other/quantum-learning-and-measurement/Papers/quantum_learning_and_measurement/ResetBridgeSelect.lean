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

public import Papers.quantum_learning_and_measurement.ResetBridgeWhitening

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Randomly selecting one whitened response

The index is uniform and recorded.  Only one scalar lottery runs. Its
reported value is multiplied by the response rank before returning the
vector in the original coordinates.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open QuantumLearning.StopBridge

noncomputable section
namespace QuantumLearning.Reset.Precision

variable {p h r : ℕ} {Ω : Type} [Fintype Ω]
variable {P : Ω → (Fin p → ℝ) → ℝ} {Y : Fin h → Ω → ℝ}
variable {μ : Fin h → ℝ}
variable {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
variable {b : ℝ} {B : Procedures (Fin p → ℝ)}

variable {α : Fin r → Type} [∀ i, Fintype (α i)]
variable {Q : ∀ i, α i → (Fin p → ℝ) → ℝ} {Z : ∀ i, α i → ℝ}
variable {D : Matrix (Fin r) (Fin p) ℝ}


/-- `uniform` is given by `(r:ℝ)⁻¹`. -/
def uniform (r : ℕ) (_ : Fin r) := (r:ℝ)⁻¹

lemma uniform_total (hr : 0 < r) : ∑ i, uniform r i = 1 := by
  simp [uniform,mul_inv_cancel₀ (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne']

/-- `selected` is given by `if a.1 = i then r * Z a.1 a.2 else 0`. -/
def selected (Z : ∀ i, α i → ℝ) (i : Fin r) (a : Σ j, α j) : ℝ :=
  if a.1 = i then r * Z a.1 a.2 else 0

lemma selected_mean (hr : 0 < r) (Q : ∀ i, α i → (Fin p → ℝ) → ℝ)
    (Z : ∀ i, α i → ℝ) (i : Fin r) (x : Fin p → ℝ) :
    ∑ a, selected Z i a * StopBridge.mixed (uniform r) Q a x =
      ∑ y, Z i y * Q i y x := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro y _
    simp only [selected,StopBridge.mixed,uniform,↓reduceIte]
    have ht := (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'
    field_simp
  · intro j _ hj
    simp [selected,hj]
  · simp

lemma selected_covariance (hr : 0 < r) (Q : ∀ i, α i → (Fin p → ℝ) → ℝ)
    (Z : ∀ i, α i → ℝ) (i j : Fin r) :
    ∑ a, StopBridge.mixed (uniform r) Q a 0 * selected Z i a * selected Z j a =
      diagonal (fun k => r * StopBridge.second (Z k) (Q k)) i j := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · by_cases he : i = j
    · subst j
      rw [diagonal_apply_eq,StopBridge.second,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [selected,StopBridge.mixed,uniform,↓reduceIte]
      have ht := (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'
      field_simp
    · simp [selected,he]
  · intro k _ hk
    simp [selected,hk]
  · simp

theorem selected_centered (hr : 0 < r)
    (hz : ∀ i, Reports (Q i) (Z i) (coordinate D i) b) :
    Centered (StopBridge.mixed (uniform r) Q) (selected Z) D
      (diagonal (fun i => r * StopBridge.second (Z i) (Q i))) := by
  refine ⟨?_,?_,selected_covariance hr Q Z⟩
  · intro i
    rw [← (hz i).1,← selected_mean hr Q Z i 0]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  intro i v
  have he : StopBridge.mean (selected Z i) (observe v (StopBridge.mixed (uniform r) Q)) =
      StopBridge.mean (Z i) (observe v (Q i)) :=
    funext fun t => selected_mean hr Q Z i (t • v)
  rw [he]
  exact (hz i).2.1 v

theorem selected_bound (hz : ∀ i, Reports (Q i) (Z i) (coordinate D i) b) :
    diagonal (fun i => r * StopBridge.second (Z i) (Q i)) ≤ (b*r) • (1 : Matrix (Fin r) (Fin r) ℝ)
        := by
  rw [Matrix.le_iff,Matrix.smul_one_eq_diagonal,diagonal_sub,posSemidef_diagonal_iff]
  intro i
  rw [mul_comm b]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hz i).2.2 (Nat.cast_nonneg _))

end QuantumLearning.Reset.Precision

end

end Papers.quantum_learning_and_measurement
