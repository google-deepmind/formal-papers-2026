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

public import Papers.quantum_learning_and_measurement.LearnBridgeScalars
public import Papers.quantum_learning_and_measurement.LearnBridgeScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# State-sensitive exponential bound for the sum over all layers

The first term is paid by the exponential tail of the private column
count. Summing out the projections in the second term reduces it to a
single-copy probability raised to the block length.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {ρ Q : Mat D} {t : ℕ} {s : ℝ}

/-- `shellMoment` is given by `offset s i * Real.exp (-s * t * mass Q ρ) * mass (shell D t i *
copies t (turn Q (Complex.ofReal ((1 - s)⁻¹)))) (copies t ρ)`. -/
def shellMoment (Q ρ : Mat D) (t i : ℕ) (s : ℝ) : ℝ :=
  offset s i * Real.exp (-s * t * mass Q ρ) *
    mass (shell D t i * copies t (turn Q (Complex.ofReal ((1 - s)⁻¹)))) (copies t ρ)

theorem shell_weights (ht : 0 < t) (hρ : Mixed ρ) :
    ∑ i ∈ range t, mass (shell D t i) (copies t ρ) = 1 := by
  rw [← mass_sum, shell_sum D ht, mass_one (copies_mixed hρ _)]

theorem weighted_shells (ht : 0 < t) (hρ : Mixed ρ) (hs : |s| ≤ 1 / 4) :
    ∑ i ∈ range t, offset s i ^ 2 * mass (shell D t i) (copies t ρ) ≤
      Real.exp (16 * s ^ 2 * Real.sqrt t) := by
  apply offset_exp _ (shell_weights ht hρ) _ hs
  · exact fun i _ => mass_nonneg (shell_proj D t i).nonneg (copies_mixed hρ _).1
  · exact fun i _ => (levels_cover D t i).row_bound (levels_cover D t (i+1)) hρ

theorem count_shells (ht : 0 < t) (hρ : Mixed ρ) (hq : IsStarProjection Q)
    (hs : |s| ≤ 1 / 4) :
    let W := copies t (turn Q (Complex.ofReal ((1 - s)⁻¹)))
    ∑ i ∈ range t, Real.exp (-s * t * mass Q ρ) ^ 2 *
      mass (shell D t i * (W * W)) (copies t ρ) ≤
        Real.exp (16 * s ^ 2 * (t * mass Q ρ)) := by
  dsimp only
  rw [← Finset.mul_sum, ← mass_sum, ← Finset.sum_mul, shell_sum D ht, one_mul,
    squared_mass hq hρ t ((1 - s)⁻¹)]
  exact count_exp (event_bounds hq hρ).1 (event_bounds hq hρ).2 hs t

theorem combined_moment (ht : 0 < t) (hρ : Mixed ρ) (hq : IsStarProjection Q)
    (hs : |s| ≤ 1 / 4) :
    ∑ i ∈ range t, shellMoment Q ρ t i s ≤
      Real.exp (16 * s ^ 2 * (Real.sqrt t + t * mass Q ρ)) := by
  let W := copies t (turn Q (Complex.ofReal ((1 - s)⁻¹)))
  let p := mass Q ρ
  let M := copies t ρ
  have hw : IsSelfAdjoint W := copies_turn_self hq t
  have hp : 0 ≤ p := (event_bounds hq hρ).1
  have hh (i : ℕ) : 2 * shellMoment Q ρ t i s ≤
      offset s i ^ 2 * mass (shell D t i) M +
      Real.exp (-s * t * p) ^ 2 * mass (shell D t i * (W * W)) M :=
    comparison _ _ (shell_proj D t i).nonneg hw (copies_mixed hρ _).1
      (shell_comm _ _ _)
  have hsum := sum_le_sum (s := range t) (fun i _ => hh i)
  rw [← Finset.mul_sum, sum_add_distrib] at hsum
  have hboth := hsum.trans (add_le_add (weighted_shells ht hρ hs) (count_shells ht hρ hq hs))
  let K := Real.exp (16 * s ^ 2 * (Real.sqrt t + t * p))
  have h₁ : Real.exp (16 * s ^ 2 * Real.sqrt t) ≤ K := by
    unfold K
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : Real.exp (16 * s ^ 2 * (t * p)) ≤ K := by
    unfold K
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 from by norm_num)
  rw [two_mul (Real.exp _)]
  exact hboth.trans (add_le_add h₁ h₂)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
