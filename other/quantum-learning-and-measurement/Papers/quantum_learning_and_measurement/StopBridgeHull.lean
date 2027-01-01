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

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset

noncomputable section
namespace QuantumLearning.StopBridge


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- At most one more point than the dimension is needed. All selected points have
strictly positive mass, including when the combination lies on a proper face. -/
theorem positive_mixture {x : V} (hx : x ∈ convexHull ℝ K) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → V) (w : ι → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ V + 1 ∧ (∀ i, z i ∈ K) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι, f, z, w, hz, ha, hw, ht, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  exact ⟨ι, f, z, w, ha.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1), fun i => hz ⟨i, rfl⟩, hw, ht, he⟩

/-- Nonnegative weights on a finite index set with total mass one. -/
def lottery (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem lottery_compact (ι : Type) [Fintype ι] : IsCompact (lottery ι) := by
  have hx : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have ht : IsClosed {w : ι → ℝ | ∑ i, w i = 1} := isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed (lottery ι) := hx.inter ht
  apply (isCompact_pi_infinite (s := fun _ : ι => Set.Icc (0 : ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset hc
  intro w hw i
  exact ⟨hw.1 i, (single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩

theorem compact_hull (hc : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let mixtures (n : ℕ) := (fun y : (Fin n → ℝ) × (Fin n → V) => ∑ i, y.1 i • y.2 i) ''
    (lottery (Fin n) ×ˢ {z | ∀ i, z i ∈ K})
  have hmix : ∀ n, IsCompact (mixtures n) := by
    intro n
    exact ((lottery_compact (Fin n)).prod
      (isCompact_pi_infinite (s := fun _ : Fin n => K) fun _ => hc)).image (by fun_prop)
  have he : convexHull ℝ K = ⋃ n ∈ range (Module.finrank ℝ V + 2), mixtures n := by
    ext x
    simp only [Set.mem_iUnion, mem_range]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hcard, hz, hw, ht, hx'⟩ := positive_mixture hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, Nat.lt_succ_of_le hcard, ⟨w ∘ e, z ∘ e⟩, ⟨⟨fun i => (hw (e i)).le,
        (e.sum_comp w).trans ht⟩, fun i => hz (e i)⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans hx'
    · rintro ⟨n, _, ⟨w, z⟩, ⟨⟨hw, ht⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw i) ht
        (fun i _ => subset_convexHull ℝ K (hz i))
  rw [he]
  exact Finset.isCompact_biUnion _ fun n _ => hmix n

theorem dual_dimension (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap, Module.finrank_self, mul_one]

theorem eval_exists (l : (V →L[ℝ] ℝ) →L[ℝ] ℝ) : ∃ v : V, ∀ z, l z = z v := by
  let T : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let L : Module.Dual ℝ (Module.Dual ℝ V) := l.toLinearMap.comp T.toLinearMap
  refine ⟨(Module.evalEquiv ℝ V).symm L, fun z => ?_⟩
  exact (Module.apply_evalEquiv_symm_apply ℝ V z.toLinearMap L).symm

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
