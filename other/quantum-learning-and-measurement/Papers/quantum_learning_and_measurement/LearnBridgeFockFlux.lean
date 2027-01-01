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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockUnitary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The limiting generator acts on every propagated finite-particle input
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

theorem series (q : ℕ) (ht : 0 ≤ t) :
    HasSum (fun n => T.term q n t) (T.propagator t * T.clip q) := by
  have he : T.limited q t = T.propagator t * T.clip q := by
    apply ContinuousLinearMap.ext
    intro v
    exact tendsto_nhds_unique
      ((ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.tendsto.comp (T.finite_limit q ht))
      (T.converges ht (T.clip q v))
  rw [← he]
  exact (T.term_sum q ht).hasSum

/-- `current` is given by `T.drive (q+n+1) t * T.term q n t`. -/
def current (q n : ℕ) (t : ℝ) := T.drive (q+n+1) t * T.term q n t

/-- `flux` is given by `∑' n, T.current q n t`. -/
def flux (q : ℕ) (t : ℝ) := ∑' n, T.current q n t

theorem current_late (h : q + n < k) (t : ℝ) :
    T.drive k t * T.term q n t = T.current q n t := by
  have he := congrArg (fun A => A * T.piece (q+n) q n t) (T.stable (q+n) k t h)
  simp only [mul_assoc,T.piece_support] at he
  exact he

theorem accelerated (q k n : ℕ) (ht : 0 ≤ t) :
    ‖T.drive k t * T.term q n t‖ ≤ a * weighted (a*t) q n := by
  have hv : T.drive k t * T.term q n t =
      (T.drive k t * T.clip (q+n)) * T.term q n t := by
    rw [mul_assoc,term,T.piece_support]
  rw [hv,weighted,← mul_assoc]
  have hb : ‖T.drive k t * T.clip (q+n)‖ ≤ a*√((q:ℝ)+n+1) := by simpa using T.size (q+n) k t
  exact (norm_mul_le _ _).trans (mul_le_mul hb (T.piece_bound _ _ _ ht) (norm_nonneg _)
    (mul_nonneg T.rate (Real.sqrt_nonneg _)))

theorem current_sum (q : ℕ) (ht : 0 ≤ t) : Summable (fun n => T.current q n t) :=
  .of_norm_bounded ((weighted_summable (mul_nonneg T.rate ht) q).mul_left a)
    (fun _ => T.accelerated _ _ _ ht)

theorem drive_limit (q : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun k => T.drive k t * (T.propagator t * T.clip q)) atTop (𝓝 (T.flux q t)) := by
  have h (n : ℕ) : Tendsto (fun k => T.drive k t * T.term q n t) atTop
      (𝓝 (T.current q n t)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (q+n)).mono fun _ hk =>
      (T.current_late hk t).symm)
  have hh := tendsto_tsum_of_dominated_convergence
    (f := fun k n => T.drive k t * T.term q n t)
    ((weighted_summable (mul_nonneg T.rate ht) q).mul_left a) h
    (Eventually.of_forall fun k n => T.accelerated q k n ht)
  exact hh.congr' (Eventually.of_forall fun k => ((T.series q ht).mul_left (T.drive k t)).tsum_eq)


end Tower
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
