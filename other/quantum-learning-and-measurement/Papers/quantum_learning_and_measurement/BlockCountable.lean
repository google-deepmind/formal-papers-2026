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

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.quantum_learning_and_measurement.BlockDynamics

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Countable additivity of the laboratory semantics

At a branch the partial sums of disjoint-event probabilities are
dominated by the probability density of their union. Its integrability is
part of the operational semantics.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {ρ : Mat (B × P) → Mat M} {p : Source B P → Set Ω → ℝ}

open Filter

private theorem integrate_series {I : Type v} [MeasurableSpace I] {μ : Measure I}
    {q : I → ℕ → ℝ} {u : I → ℝ} (hi : ∀ j, Integrable (fun i => q i j) μ)
    (hu : Integrable u μ) (hp : ∀ i j, 0 ≤ q i j) (hh : ∀ i, HasSum (q i) (u i)) :
    HasSum (fun j => ∫ i, q i j ∂μ) (∫ i, u i ∂μ) := by
  let F := fun m i => ∑ j ∈ range m, q i j
  have hi' (m) : Integrable (F m) μ :=
    integrable_finsetSum _ fun j _ => hi j
  have hb (m) : ∀ᵐ i ∂μ, ‖F m i‖ ≤ u i := by
    apply Eventually.of_forall
    intro i
    rw [Real.norm_of_nonneg (show 0 ≤ F m i from sum_nonneg (fun j _ => hp i j))]
    exact ((hh i).summable.sum_le_tsum _ (fun j _ => hp i j)).trans_eq (hh i).tsum_eq
  have ht := tendsto_integral_of_dominated_convergence (F := F) (f := u) u
    (fun m => (hi' m).aestronglyMeasurable) hu hb
    (Eventually.of_forall fun i => (hh i).tendsto_sum_nat)
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (f := fun j => ∫ i, q i j ∂μ) (fun j => integral_nonneg fun i => hp i j) _).mpr
  have he (m) : ∫ i, F m i ∂μ = ∑ j ∈ range m, ∫ i, q i j ∂μ :=
    integral_finsetSum _ fun j _ => hi j
  simp_rw [he] at ht
  exact ht

theorem Dynamics.empty (h : Dynamics r k n ρ p) (X : Source B P) : p X ∅ = 0 := by
  induction h with
  | emit => simp
  | final room next ih => exact ih
  | reset σ hp ht next ih => simp [ih]
  | branch μ K hi ht hq next ih => simp [ih]

theorem Dynamics.countable (h : Dynamics r k n ρ p) (X : Source B P) (hp : 0 ≤ ρ X.val)
    {s : ℕ → Set Ω} (hs : ∀ j, MeasurableSet (s j))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    HasSum (fun j => p X (s j)) (p X (⋃ j, s j)) := by
  classical
  induction h with
  | @emit M _ _ k n ρ y =>
    by_cases hy : y ∈ ⋃ j, s j
    · simp only [Set.indicator_of_mem hy]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      have he (i) : y ∈ s i ↔ i = j :=
        ⟨fun h => Classical.byContradiction fun hne => Set.disjoint_left.mp (hd hne) h hj,
         by rintro rfl; exact hj⟩
      simpa only [Set.indicator, he] using hasSum_ite_eq j (Matrix.trace (ρ X.val)).re
    · have hn (i) : y ∉ s i := fun hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
      simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem (hn _)]
      exact hasSum_zero
  | final room next ih => exact ih (channel_positive X.property.1 hp)
  | reset σ hh ht next ih => exact (ih hh).mul_left _
  | @branch M N G _ _ _ _ _ k n ρ I _ μ _ K hi ht q hq next ih =>
    exact integrate_series (q := fun i j => q i X (s j)) (fun j => hq X _ (hs j))
      (hq X _ (MeasurableSet.iUnion hs))
      (fun i j => (next i).nonneg X (instrument_positive _ hp) _)
      (fun i => ih i (instrument_positive _ hp))

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
