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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockDyson
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Convergence in norm on every sector cutoff, and strongly everywhere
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

/-- `approx` is given by `evolve (T.drive k) 0 t`. -/
def approx (k : ℕ) (t : ℝ) := evolve (T.drive k) 0 t

/-- `limited` is given by `∑' n, T.term q n t`. -/
def limited (q : ℕ) (t : ℝ) := ∑' n, T.term q n t

theorem finite_limit (q : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun k => T.approx k t * T.clip q) atTop (𝓝 (T.limited q t)) := by
  have h (n : ℕ) : Tendsto (fun k => T.piece k q n t) atTop (𝓝 (T.term q n t)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (q+n)).mono fun _ hk =>
      (T.term_late hk t).symm)
  have hh := tendsto_tsum_of_dominated_convergence (f := fun k n => T.piece k q n t)
    (size_summable (mul_nonneg T.rate ht) q) h
    (Eventually.of_forall fun k n => T.piece_bound k q n ht)
  exact hh.congr' (Eventually.of_forall fun k => (T.clip_sum k q ht).tsum_eq)

theorem approx_iso (k : ℕ) (ht : 0 ≤ t) (v : H) : ‖T.approx k t v‖ = ‖v‖ :=
  (T.bounded k).isometry (T.skew k) ht v

theorem approx_dist (k : ℕ) (ht : 0 ≤ t) (u v : H) :
    dist (T.approx k t u) (T.approx k t v) = dist u v := by
  rw [dist_eq_norm,← map_sub,T.approx_iso _ ht,dist_eq_norm]

theorem cauchy (ht : 0 ≤ t) (v : H) :
    CauchySeq (fun k => T.approx k t v) := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨q,hq⟩ := ((T.dense v).eventually
    (Metric.ball_mem_nhds v (show 0 < ε/3 by positivity))).exists
  change dist (T.clip q v) v < ε/3 at hq
  have hf : Tendsto (fun k => T.approx k t (T.clip q v)) atTop (𝓝 (T.limited q t v)) :=
    (ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.tendsto.comp (T.finite_limit q ht)
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (ε/3) (by positivity)
  refine ⟨K,fun m hm n hn => (dist_triangle4 _
    (T.approx m t (T.clip q v)) (T.approx n t (T.clip q v)) _).trans_lt ?_⟩
  rw [T.approx_dist _ ht,T.approx_dist n ht,dist_comm v]
  linarith [hK m hm n hn]

/-- `limit` is given by `limUnder atTop (fun k => T.approx k t v)`. -/
def limit (t : ℝ) (v : H) := limUnder atTop (fun k => T.approx k t v)

theorem strong (ht : 0 ≤ t) (v : H) :
    Tendsto (fun k => T.approx k t v) atTop (𝓝 (T.limit t v)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (T.cauchy ht v))


end Tower
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
