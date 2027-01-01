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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockFlux

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integral Schrödinger equation on the finite-particle core
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}

namespace Tower
variable (T : Tower H a)

theorem current_as_piece (q n : ℕ) (s : ℝ) :
    T.current q n s = T.drive (q+n+1) s * T.piece (q+n+1) q n s := by
  rw [current,T.term_late (Nat.le_succ _)]

theorem current_integrable (q n : ℕ) (t : ℝ) :
    IntegrableOn (T.current q n) (Set.Ico 0 t) := by
  simp_rw [funext (T.current_as_piece q n)]
  exact T.piece_int _ _ _ _

theorem current_primitive (q n : ℕ) (t : ℝ) :
    (∫ s in Set.Ico 0 t, T.current q n s) = T.term q (n+1) t := by
  simp_rw [T.current_as_piece]
  rw [← T.piece_next]
  exact T.term_late (by omega) _

theorem current_bound (q n : ℕ) {s : ℝ} (hs : s ∈ Set.Ico 0 t) :
    ‖T.current q n s‖ ≤ a * weighted (a*t) q n := by
  refine (T.accelerated q (q+n+1) n hs.1).trans ?_
  have ha := T.rate
  unfold weighted Boson.size levelSize bound
  have hs₀ := hs.1
  have hs₁ := hs.2.le
  gcongr

theorem flux_strong (q : ℕ) (t : ℝ) :
    AEStronglyMeasurable (T.flux q) (volume.restrict (Set.Ico 0 t)) :=
  AEStronglyMeasurable.tsum (fun n => (T.current_integrable q n t).aestronglyMeasurable)

theorem flux_integrable (q : ℕ) (ht : 0 ≤ t) :
    IntegrableOn (T.flux q) (Set.Ico 0 t) := by
  refine Integrable.of_bound (T.flux_strong q t) (∑' n, a * weighted (a*t) q n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  exact ((T.current_sum q hs.1).hasSum.norm_le_of_bounded
    ((weighted_summable (mul_nonneg T.rate ht) q).mul_left a).hasSum
    (fun n => T.current_bound q n hs))

theorem equation (q : ℕ) (ht : 0 ≤ t) :
    (∫ s in Set.Ico 0 t, T.flux q s) = T.propagator t * T.clip q - T.clip q := by
  have hh := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ico 0 t))
    (F := T.current q) (f := T.flux q) (fun n _ => a * weighted (a*t) q n)
    (fun n => (T.current_integrable q n t).aestronglyMeasurable)
    (fun n => (ae_restrict_mem measurableSet_Ico).mono fun s hs => T.current_bound q n hs)
    (Eventually.of_forall fun _ => (weighted_summable (mul_nonneg T.rate ht) q).mul_left a)
    (integrableOn_const (s := Set.Ico 0 t) (C := ∑' n, a * weighted (a*t) q n)
      (by simp [Real.volume_Ico]))
    ((ae_restrict_mem measurableSet_Ico).mono fun s hs => (T.current_sum q hs.1).hasSum)
  simp_rw [T.current_primitive] at hh
  have hk := (hasSum_nat_add_iff' (f := fun n => T.term q n t) 1).mpr (T.series q ht)
  rw [sum_range_one,term,T.piece_zero] at hk
  exact hh.unique hk


end Tower
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
