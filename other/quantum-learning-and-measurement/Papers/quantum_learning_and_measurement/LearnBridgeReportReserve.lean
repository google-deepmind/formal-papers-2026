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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportFixed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-batch concentration scale and a summable deterministic extra term
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Reporting
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}

open scoped Classical in
/-- `extra` is given by `8*M / size ℓ + reserve P s n`. -/
def extra (P : Spectrum ι M) (s : ℝ) (ℓ : ℕ) (n : ℤ) :=
  8*M / size ℓ + reserve P s n

open scoped Classical in
theorem extra_nn (P : Spectrum ι M) (s : ℝ) (ℓ : ℕ) (n : ℤ) :
    0 ≤ extra P s ℓ n := by
  have := P.nonneg
  have := size_pos ℓ
  exact add_nonneg (by positivity) (reserve_nonneg _ _ _)

open scoped Classical in
theorem split_intensity (B : BinaryDevice) (hp : Moment P s) (hs : 0 < s)
    (hn : n ∈ shell ℓ) :
    B.ρ + P.both n ≤ reserveCost M * (B.ρ + Project.height s ℓ) +
      (1/dyad ℓ s) * extra P s ℓ n := by
  have hm := P.nonneg
  have ht := Project.height_nn s ℓ
  have hρ := B.rho_nonneg
  refine (add_le_add le_rfl (local_bound hp hs hn)).trans ?_
  refine (add_le_add le_rfl (add_le_add (fixed_haze hm s ℓ) le_rfl)).trans ?_
  unfold reserveCost extra
  have hx := mul_nonneg hm hρ
  simp only [div_eq_mul_inv]
  linarith

open scoped Classical in
theorem planned_variance (B : BinaryDevice) (hp : Moment P s) (hs : 0 < s)
    (hn : n ∈ shell ℓ) (ht : 0 < t) (hδ : 0 < δ) :
    (B.ρ + P.both n) / planned B s t δ ℓ ≤
      reserveCost M * t^2 + δ^2 * extra P s ℓ n := by
  obtain ⟨he,hv⟩ := planned_enough B s ht δ ℓ
  refine (div_le_div_of_nonneg_right (split_intensity B hp hs hn) he.pos.le).trans ?_
  rw [add_div,mul_div_assoc,mul_div_right_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left (he.intensity ht) (reserveCost_nn P.nonneg))
    (mul_le_mul_of_nonneg_right ?_ (extra_nn _ _ _ _))
  exact (div_le_iff₀ he.pos).mpr ((div_le_iff₀' (by positivity : 0 < δ^2)).mp hv)

open scoped Classical in
theorem extra_sum (hp : Moment P s) (hj : 2 ≤ j) (J : ℕ) :
    ∑ ℓ ∈ range (J+1), ∑ i : Project.Index ℓ, extra P s ℓ i.val ^ j ≤
      2^j * (4 * (8*M)^j * geom 1 + (4*M)^j) := by
  have hm := P.nonneg
  have he (ℓ : ℕ) (n : ℤ) :
      extra P s ℓ n ^ j ≤ 2^j * ((8*M/size ℓ)^j + reserve P s n ^ j) := by
    have := size_pos ℓ
    exact power_pair (extra_nn _ _ _ _) (by positivity) (reserve_nonneg _ _ _) le_rfl _
  have h (ℓ : ℕ) :
      ∑ n ∈ shell ℓ, (8*M / size ℓ)^j ≤ 4 * (8*M)^j * (1/dyad ℓ 1) := by
    have hb := size_pos ℓ
    rw [sum_const,nsmul_eq_mul,div_pow,dyad_one]
    refine (mul_le_mul (shell_card ℓ)
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (8*M)^j) (by positivity)
        (pow_le_pow_right₀ (size_one ℓ) hj)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
  refine (sum_le_sum (g := fun ℓ =>
    ∑ n ∈ shell ℓ, 2^j * ((8*M/size ℓ)^j + reserve P s n ^ j)) fun ℓ _ =>
      (Project.subsum ℓ (fun n => extra P s ℓ n ^ j)
        (fun i => pow_nonneg (extra_nn _ _ _ _) _)).trans (sum_le_sum fun n _ => he ℓ n)).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  rw [← frame_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_
    (reserve_total hp _ j (by omega))) (by positivity)
  refine (sum_le_sum fun ℓ _ => h ℓ).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_sum _ zero_lt_one) (by positivity)


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
