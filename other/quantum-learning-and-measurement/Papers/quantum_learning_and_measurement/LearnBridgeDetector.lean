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

public import Papers.quantum_learning_and_measurement.LearnBridgeFilter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A collective positive measurement on t copies

Each outcome specifies the support increment and one rectangular matrix.
The measurement is fixed before the unknown state is chosen. Its total
on each increment is exactly the projection onto that increment.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory
variable {D : Type*} [Fintype D] [DecidableEq D] {t i : ℕ}

/-- `shell` is given by `levels D t (i+1) - levels D t i`. -/
def shell (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :=
  levels D t (i+1) - levels D t i

theorem shell_proj (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :
    IsStarProjection (shell D t i) :=
  (levels_cover D t i).layer (levels_cover D t (i+1))

theorem shell_comm (t i : ℕ) (X : Mat D) : Commute (shell D t i) (copies t X) :=
  ((levels_cover D t (i+1)).comm X).sub_left ((levels_cover D t i).comm X)

theorem shell_sum (D : Type*) [Fintype D] [DecidableEq D] {t : ℕ} (ht : 0 < t) :
    ∑ i ∈ range t, shell D t i = 1 := by
  unfold shell
  rw [sum_range_sub (levels D t), (levels_cover D t t).terminal,
    (levels_cover D t 0).initial ht, sub_zero]

/-- `normalize` is given by `shell D t i * whiten (gramMean D t (i+1))`. -/
def normalize (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :=
  shell D t i * whiten (gramMean D t (i+1))

theorem normalized_shell (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :
    normalize D t i * gramMean D t (i+1) * star (normalize D t i) = shell D t i := by
  have h := (levels_cover D t i).absorbs (levels_cover D t (i+1))
  rw [normalize, star_mul, (shell_proj D t i).isSelfAdjoint.star_eq, (whiten_self _).star_eq,
    ← mul_assoc, mul_assoc (shell D t i), mul_assoc (shell D t i)]
  change shell D t i * levels D t (i+1) * shell D t i = _
  rw [mul_assoc, show levels D t (i+1) * shell D t i = shell D t i from h]
  exact (shell_proj D t i).isIdempotentElem

/-- `density` is given by `normalize D t i * raw t x * star (normalize D t i)`. -/
def density (t i : ℕ) (x : Grid D (i + 1)) :=
  normalize D t i * raw t x * star (normalize D t i)

theorem density_nonneg (t i : ℕ) (x : Grid D (i + 1)) : 0 ≤ density t i x :=
  star_right_conjugate_nonneg (raw_pos t x) _

theorem density_int (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :
    Integrable (density t i) (ginibre D (i+1)) :=
  ((raw_integrable (D := D) (l := i+1) t).const_mul (normalize D t i)).mul_const _

theorem density_total (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) :
    ∫ x, density t i x ∂ginibre D (i+1) = shell D t i :=
  (integral_sandwich (raw_integrable (D := D) (l := i+1) t)
    (normalize D t i) (star (normalize D t i))).trans (normalized_shell D t i)

theorem density_complete (D : Type*) [Fintype D] [DecidableEq D] {t : ℕ} (ht : 0 < t) :
    ∑ i ∈ range t, ∫ x, density t i x ∂ginibre D (i+1) = 1 := by
  simp_rw [density_total]
  exact shell_sum _ ht

theorem tilted_density (t i : ℕ) (Q : Mat D) (s : ℝ) (x : Grid D (i + 1)) :
    Real.exp (s * mass Q (gram x)) • density t i x =
      normalize D t i * raised t Q s x * star (normalize D t i) := by
  rw [raised, density, mul_smul_comm, smul_mul_assoc]

theorem density_moment_int (t i : ℕ) {Q : Mat D} (hq : IsStarProjection Q)
    {s : ℝ} (hs : s ≤ 1 / 4) :
    Integrable (fun x => Real.exp (s * mass Q (gram x)) • density t i x)
      (ginibre D (i+1)) := by
  simp_rw [tilted_density]
  exact ((raised_integrable (l := i+1) t hq.nonneg hq.le_one hs).const_mul _).mul_const _


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
