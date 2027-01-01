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

public import Papers.quantum_learning_and_measurement.BlockAlgebra
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite quadrature without compactness

In finite dimensions the mean of an integrable vector belongs to the
convex hull of its actual values. Center first, then pass to a smallest
subspace containing the function almost everywhere. In this subspace a
separating functional would have one sign and mean zero, contradicting
minimality. This will allow exact replacement of continuous instruments
by finite ones on any prescribed finite set of devices.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

open MeasureTheory Filter
namespace Cubature

variable {α : Type u} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem minimal_support (f : α → V) :
    ∃ W : Submodule ℝ V, (∀ᵐ x ∂μ, f x ∈ W) ∧
      ∀ U : Submodule ℝ W, (∀ᵐ x ∂μ, f x ∈ U.map W.subtype) → U = ⊤ := by
  let S := {W : Submodule ℝ V | ∀ᵐ x ∂μ, f x ∈ W}
  obtain ⟨W, hw, hmin⟩ := wellFounded_lt.has_min S
    ⟨⊤, by change ∀ᵐ x ∂μ, f x ∈ (⊤ : Submodule ℝ V); simp⟩
  refine ⟨W, hw, fun U hu => Submodule.map_injective_of_injective W.subtype_injective ?_⟩
  rw [Submodule.map_subtype_top]
  exact (W.map_subtype_le U).eq_of_not_lt (hmin _ hu)

private theorem full_support {f : α → V} (hf : Integrable f μ)
    (hzero : ∫ x, f x ∂μ = 0) {s : Set V} (hmem : ∀ᵐ x ∂μ, f x ∈ s)
    (hmin : ∀ U : Submodule ℝ V, (∀ᵐ x ∂μ, f x ∈ U) → U = ⊤) :
    (0 : V) ∈ convexHull ℝ s := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let a := affineSpan ℝ s
  have hm : ∀ᵐ x ∂μ, f x ∈ a := hmem.mono (fun x hx => subset_affineSpan ℝ s hx)
  have hz : (0 : V) ∈ a := by
    rw [← hzero]
    exact a.convex.integral_mem a.isClosed_of_finiteDimensional hm hf
  have ha : a = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, hz⟩).mp
    apply hmin
    exact hm.mono fun x hx => by simpa using AffineSubspace.vsub_mem_direction hx hz
  have hint := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr ha
  by_contra h
  obtain ⟨L, hn, hl⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ s) (x := 0) (fun h₀ => h (interior_subset h₀)) hint
  have hp : 0 ≤ᵐ[μ] fun x => -L (f x) := by
    filter_upwards [hmem] with x hx
    simp only [Pi.zero_apply, neg_nonneg]
    simpa using hl (f x) (subset_convexHull ℝ s hx)
  have hL := (integral_eq_zero_iff_of_nonneg_ae hp (L.integrable_comp hf).neg).mp
    (by rw [integral_neg, L.integral_comp_comm hf, hzero, map_zero, neg_zero])
  have hk : LinearMap.ker L.toLinearMap = ⊤ := by
    apply hmin
    filter_upwards [hL] with x hx
    exact neg_eq_zero.mp hx
  apply hn
  ext x
  exact (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker L.toLinearMap by rw [hk]; trivial))

/-- Relative-interior argument for a centered vector. -/
theorem centered {f : α → V} (hf : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0) :
    (0 : V) ∈ convexHull ℝ (Set.range f) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨W, hw, hmin⟩ := minimal_support (μ := μ) f
  obtain ⟨T, ht⟩ := W.exists_isCompl
  let π := (W.projectionOnto T ht).toContinuousLinearMap
  have hπ : ∀ᵐ x ∂μ, W.subtype (π (f x)) = f x := by
    filter_upwards [hw] with x hx
    exact congrArg W.subtype (Submodule.projectionOnto_apply_left ht ⟨f x, hx⟩)
  let s : Set W := W.subtype ⁻¹' Set.range f
  have hm : ∀ᵐ x ∂μ, π (f x) ∈ s := hπ.mono fun x hx => ⟨x, hx.symm⟩
  have hz := full_support (π.integrable_comp hf)
    (by rw [π.integral_comp_comm hf, hzero, map_zero]) hm (by
      intro U hu
      apply hmin
      filter_upwards [hπ, hu] with x hx hy
      exact ⟨_, hy, hx⟩)
  apply convexHull_mono (Set.image_preimage_subset W.subtype (Set.range f))
  rw [← W.subtype.image_convexHull]
  exact ⟨0, hz, map_zero _⟩

end Cubature


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
