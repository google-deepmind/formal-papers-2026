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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshParseval
public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One fixed positive mesh approximates every spectrum in the moment class
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum

variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

open scoped Classical in
/-- `spacing` is given by `δ / (4*(M+1))`. -/
def spacing (M δ : ℝ) := δ / (4*(M+1))

open scoped Classical in
/-- `cutoff` is given by `(spacing M δ)⁻¹ ^ (s⁻¹)`. -/
def cutoff (M s δ : ℝ) := (spacing M δ)⁻¹ ^ (s⁻¹)

open scoped Classical in
/-- `mesh` is given by `sites (cutoff M s δ) (spacing M δ)`. -/
def mesh (M s δ : ℝ) := sites (cutoff M s δ) (spacing M δ)

open scoped Classical in
theorem spacing_pos (hm : 0 ≤ M) (hd : 0 < δ) : 0 < spacing M δ := by
  unfold spacing
  positivity

open scoped Classical in
theorem cutoff_pos (hm : 0 ≤ M) (hd : 0 < δ) (s : ℝ) : 0 < cutoff M s δ :=
  Real.rpow_pos_of_pos (inv_pos.mpr (spacing_pos hm hd)) _

open scoped Classical in
theorem scale_bound (hm : 0 ≤ M) (hs : 0 < s) (hd : 0 < δ) :
    (spacing M δ + ((cutoff M s δ)^s)⁻¹) * M ≤ δ/2 := by
  have he := spacing_pos hm hd
  rw [cutoff,← Real.rpow_mul (by positivity),inv_mul_cancel₀ hs.ne',Real.rpow_one,inv_inv,
    spacing]
  field_simp
  linarith

open scoped Classical in
theorem raise (h : P.Close Q 2 δ) (hd : 0 ≤ δ) (hp : 2 ≤ p) : P.Close Q p δ := by
  intro i j S
  have he : ∀ n, ‖P.mode i j n - Q.mode i j n‖ ≤ δ := by
    intro n
    have ha := h i j {n}
    rw [sum_singleton] at ha
    exact le_of_sq_le_sq ha hd
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 2 r]
  simp only [pow_add]
  refine (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (he n) r) (sq_nonneg _))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i j S) (pow_nonneg hd _)

open scoped Classical in
theorem approximate (hp : Moment P s) (hs : 0 < s) (hd : 0 < δ) :
    ∃ (X : Grid (mesh M s δ) ι) (hx : X ∈ feasible _ ι M s),
      (∀ i j t, |t| ≤ 1 → ‖P.kernel i j t - (realization hx).val.kernel i j t‖ ≤ δ/2) ∧
      ∀ p, 2 ≤ p → P.Close (realization hx).val p δ := by
  have hh := spacing_pos P.nonneg hd
  have hr := cutoff_pos P.nonneg hd s
  obtain ⟨X,hx,he⟩ := round hp hs (cutoff M s δ) hh
  have hc (i j : ι) (t : ℝ) (ht : |t| ≤ 1) :
      ‖P.kernel i j t - (realization hx).val.kernel i j t‖ ≤ δ/2 := by
    rw [kernel_eq,he]
    exact (bound hp hs hr hh i j ht).trans (scale_bound P.nonneg hs hd)
  refine ⟨X,hx,hc,fun _ hk => raise ?_ hd.le hk⟩
  intro i j S
  exact (parse i j (hc i j) S).trans_eq (by ring)


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
