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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeanConvergence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise convergence at every fixed moment order
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {N : Bath F a}
variable {K : Letters q} {J : Letters p}

omit [CompleteSpace E] [CompleteSpace F] in
theorem gap_overTime (T : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    gap T M N K J =
      overTime T (branchOrder q p) (fun x => M.amplitude (matrixOrder K J) x -
        N.amplitude (matrixOrder K J) x) :=
  gap_eq _ _ _ _ _

theorem overTime_le {H : Times n → ℂ} (hi : IntegrableOn H (timeCube T n)) (R : Relations n) :
    overTime T R H ≤ ∫ x in timeCube T n, ‖H x‖ := by
  rw [overTime_eq]
  exact setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => h.1)

theorem average_single (ha : 0 < a) (hT : 0 < T) (M : Bath E a)
    (K : Letters q) (J : Letters p) (he : 0 < ε) :
    ∀ᶠ m in atTop, gap T M (M.averaged hT m) K J ≤ ε := by
  let I := matrixOrder K J
  let A := fun m => (M.averaged hT m).amplitude I
  have hi (m) := (M.averaged hT m).amplitude_integrable ha T I
  have hh := M.amplitude_integrable ha T I
  have hl := mean_convergence hT hh A hi
    (fun _ hm _ _ hx => M.averaged_amplitude hT hm I hx) he
  filter_upwards [hl] with m hm
  rw [gap_overTime]
  exact (overTime_le (Integrable.sub hh (hi m)) _).trans hm

omit [CompleteSpace E] [CompleteSpace F] in
theorem gap_symm (T : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    gap T M N K J = gap T N M K J := by
  unfold gap
  exact integral_congr_ae (Eventually.of_forall fun _ => norm_sub_rev _ _)

omit [CompleteSpace E] [CompleteSpace F] in
theorem gap_triangle {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (ha : 0 < a) (T : ℝ) (M : Bath E a) (N : Bath F a) (P : Bath G a) (K : Letters q)
    (J : Letters p) :
    gap T M P K J ≤ gap T M N K J + gap T N P K J := by
  have hm := Weight.moment_integrable ha M K J T
  have hn := Weight.moment_integrable ha N K J T
  have hp := Weight.moment_integrable ha P K J T
  refine le_trans ?_ (integral_add' (Integrable.sub hm hn).norm (Integrable.sub hn hp).norm).le
  exact integral_mono (Integrable.sub hm hp).norm
    (Integrable.add (Integrable.sub hm hn).norm (Integrable.sub hn hp).norm)
    (fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
