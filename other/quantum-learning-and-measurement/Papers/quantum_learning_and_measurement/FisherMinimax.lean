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

public import Mathlib.Topology.Sion
public import Papers.quantum_learning_and_measurement.PhaseDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An attained threshold form of minimax

One side is compact and the other may be unbounded. This specialization
uses the finite-cover form of Sion and avoids conventions about the
infimum of a real function unbounded below.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


theorem common_threshold {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ} {b : ℝ}
    (neX : X.Nonempty) (cx : Convex ℝ X) (kx : IsCompact X) (cy : Convex ℝ Y)
    (cont : ∀ y ∈ Y, Continuous fun x => f x y)
    (conc : ∀ y ∈ Y, ConcaveOn ℝ X fun x => f x y)
    (lsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (cvx : ∀ x ∈ X, ConvexOn ℝ Y (f x))
    (ht : ∀ y ∈ Y, ∃ x ∈ X, b ≤ f x y) :
    ∃ x ∈ X, ∀ y ∈ Y, b ≤ f x y := by
  by_contra! hn
  have ho : ∀ y ∈ Y, IsOpen {x | f x y < b} :=
    fun y hy => isOpen_lt (cont y hy) continuous_const
  have hu : X ⊆ ⋃ y ∈ Y, {x | f x y < b} := by
    intro x hx
    obtain ⟨y,hy,h⟩ := hn x hx
    exact Set.mem_iUnion₂.mpr ⟨y,hy,h⟩
  obtain ⟨s,hs,hfin,hsub⟩ := kx.elim_finite_subcover_image ho hu
  have hneg : ∀ x ∈ X, ∃ y ∈ s, -b < -f x y := by
    intro x hx
    obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (hsub hx)
    exact ⟨y,hy,neg_lt_neg h⟩
  obtain ⟨y,hy,h⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f := fun x y => -f x y) neX kx
    (fun y hy => (cont y hy).neg.continuousOn.lowerSemicontinuousOn)
    (fun y hy => (conc y hy).neg.quasiconvexOn) cy
    (fun x hx => (lsc x hx).neg)
    (fun x hx => (cvx x hx).neg.quasiconcaveOn) cx hfin hs hneg
  obtain ⟨x,hx,h1⟩ := ht y hy
  exact (not_lt_of_ge (neg_le_neg h1)) (h x hx)

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
