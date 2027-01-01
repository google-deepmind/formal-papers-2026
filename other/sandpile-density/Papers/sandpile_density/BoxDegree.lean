module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.Foundations.PercolationLocal
public import Papers.sandpile_density.Foundations.PercolationRiemannSum
public import Papers.sandpile_density.Foundations.PercolationErgodicMaximal
public import Papers.sandpile_density.Foundations.PercolationBasic

/-!
# Mean open degree on the infinite cluster

An open edge has either both endpoints on the infinite cluster or neither.
Its contribution to the degree at the positive endpoint is therefore a
translate of its contribution at the negative endpoint. Stationarity gives
the same expectation at both ends.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Filter Topology MeasureTheory

namespace SandpileIntegration

variable {d : ℕ}

private noncomputable def forwardBond (i : Fin d) : Config d → ℝ :=
  {ω : Config d | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true}.indicator
    (fun _ => (1 : ℝ))

private theorem measurable_forward_event (i : Fin d) :
    MeasurableSet {ω : Config d | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true} := by
  have hb : MeasurableSet {ω : Config d | ω (0, i) = true} :=
    measurableSet_eq_fun (measurable_pi_apply (0, i)) measurable_const
  exact (measurableSet_mem_infiniteCluster 0).inter hb

private theorem forward_bond_shift (ω : Config d) (i : Fin d) (x : Site d) :
    forwardBond i (shiftConfig x ω) =
      {η : Config d | x ∈ infiniteCluster η}.indicator
        (fun η => (bondIndicator η (x, i) : ℝ)) ω := by
  by_cases hx : x ∈ infiniteCluster ω <;> cases hb : ω (x, i) <;>
    simp [forwardBond, mem_infiniteCluster_shiftConfig, shiftConfig,
      bondIndicator, hx, hb]

private theorem cluster_degree_eq_sum (d : ℕ) :
    {η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator (fun η => (degree η 0 : ℝ)) =
    fun ω => ∑ i : Fin d, (forwardBond i ω + forwardBond i (shiftConfig (0 - unitVec i) ω)) := by
  classical
  funext ω
  have hzero : shiftConfig (0 : Site d) ω = ω := by
    funext b
    simp [shiftConfig]
  have hplus (i : Fin d) := forward_bond_shift ω i 0
  simp only [hzero] at hplus
  have hminus (i : Fin d) :
      forwardBond i (shiftConfig (0 - unitVec i) ω) =
      {η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator
        (fun η => (bondIndicator η (0 - unitVec i, i) : ℝ)) ω := by
    rw [forward_bond_shift]
    by_cases hb : ω (0 - unitVec i, i) = true
    · have ha : OpenAdj ω (0 - unitVec i) 0 :=
        ⟨i, Or.inl ⟨(sub_add_cancel _ _).symm, hb⟩⟩
      have he : 0 - unitVec i ∈ infiniteCluster ω ↔ 0 ∈ infiniteCluster ω :=
        ⟨fun h => mem_infiniteCluster_of_openAdj h ha,
          fun h => mem_infiniteCluster_of_openAdj h ha.symm⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, he]
    · simp only [Set.indicator_apply, bondIndicator, ite_eq_right hb, Nat.cast_zero, ite_self]
  simp_rw [hminus, hplus]
  by_cases h : (0 : Site d) ∈ infiniteCluster ω <;> simp [h, degree]

/-- The open degree, set to zero off the infinite cluster, is measurable. -/
theorem measurable_cluster_degree (d : ℕ) :
    Measurable ({η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator
      (fun η => (degree η 0 : ℝ))) := by
  have hm (i : Fin d) : Measurable (forwardBond i) :=
    measurable_const.indicator (measurable_forward_event i)
  rw [cluster_degree_eq_sum]
  exact Finset.measurable_sum _ fun i _ =>
    (hm i).add ((hm i).comp (measurable_shiftConfig _))

/-- The unconditional mean degree carried by the infinite cluster equals
twice the sum of the probabilities of its forward edges. -/
theorem mean_open_degree (d : ℕ) (p : unitInterval) :
    (∫ ω, ({η : Config d | (0 : Site d) ∈ infiniteCluster η}.indicator
      (fun η => (degree η 0 : ℝ)) ω) ∂percolation d p) =
      2 * ∑ i : Fin d, (percolation d p).real
        {ω | (0 : Site d) ∈ infiniteCluster ω ∧ ω (0, i) = true} := by
  have hi (i : Fin d) : Integrable (forwardBond i) (percolation d p) :=
    (integrable_const _).indicator (measurable_forward_event i)
  have hsum (i : Fin d) : Integrable (fun ω => forwardBond i ω +
      forwardBond i (shiftConfig (0 - unitVec i) ω)) (percolation d p) :=
    (hi i).add (integrable_comp_shiftConfig p (hi i) _)
  rw [cluster_degree_eq_sum]
  dsimp only
  rw [integral_finsetSum _ (fun i _ => hsum i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (hi i) (integrable_comp_shiftConfig p (hi i) _),
    integral_comp_shiftConfig, ← two_mul]
  exact congrArg (fun r : ℝ => 2 * r) (integral_indicator_one (measurable_forward_event i))

end SandpileIntegration

end

end Papers.sandpile_density
