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

public import Papers.quantum_learning_and_measurement.BlockBarycenter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous quadrature for a matrix and a finite family of real functions

There is a common list of actual sample points and nonnegative weights
integrating all entries exactly. No regularity beyond integrability is
needed. In the application the matrix encodes instrument completeness.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory Filter
namespace Cubature

variable {α : Type u} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem quadrature {f : α → V} (hf : Integrable f μ) :
    ∃ (n : ℕ) (b : Fin n → α) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f (b i) = ∫ x, f x ∂μ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let y := ∫ x, f x ∂μ
  have hc := centered (f := fun x => f x - y) (hf.sub (integrable_const y)) (by
    rw [integral_sub hf (integrable_const y), integral_const]
    simp [y])
  obtain ⟨ι, _, w, z, hp, hs, he, hz⟩ := mem_convexHull_iff_exists_fintype.mp hc
  choose b hb using he
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, b ∘ e, w ∘ e, fun i => hp _, (e.sum_comp w).trans hs, ?_⟩
  have he' : ∑ i, w i • (f (b i) - y) = 0 := by
    rw [sum_congr (s₁ := univ) rfl (fun i _ => congrArg (w i • ·) (hb i)), hz]
  simp_rw [smul_sub] at he'
  rw [sum_sub_distrib, ← sum_smul, hs, one_smul, sub_eq_zero] at he'
  exact (e.sum_comp fun i => w i • f (b i)).trans he'

omit [IsProbabilityMeasure μ] in
theorem integrable_family {ι : Type w} [Fintype ι] {q : α → ι → ℝ}
    (hq : ∀ j, Integrable (fun x => q x j) μ) : Integrable q μ := by
  classical
  have he : q = fun x => ∑ j, q x j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
    funext x i
    simp [Pi.single_apply]
  rw [he]
  exact integrable_finsetSum univ fun j _ => (hq j).smul_const _

theorem simultaneous {f : α → V} (hf : Integrable f μ)
    {ι : Type w} [Finite ι] {q : α → ι → ℝ}
    (hq : ∀ j, Integrable (fun x => q x j) μ) :
    ∃ (n : ℕ) (b : Fin n → α) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i • f (b i) = (∫ x, f x ∂μ) ∧
      ∀ j, ∑ i, w i * q (b i) j = ∫ x, q x j ∂μ := by
  let _ := Fintype.ofFinite ι
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hi := hf.prodMk (integrable_family hq)
  obtain ⟨n, b, w, hp, _, he⟩ := quadrature hi
  refine ⟨n, b, w, hp, ?_, ?_⟩
  · let L := ContinuousLinearMap.fst ℝ V (ι → ℝ)
    have h := congrArg L he
    rw [map_sum, ← L.integral_comp_comm hi] at h
    simp only [map_smul] at h
    exact h
  · intro j
    let L : V × (ι → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ V (ι → ℝ))
    have h := congrArg L he
    rw [map_sum, ← L.integral_comp_comm hi] at h
    simp only [map_smul] at h
    exact h

end Cubature


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
