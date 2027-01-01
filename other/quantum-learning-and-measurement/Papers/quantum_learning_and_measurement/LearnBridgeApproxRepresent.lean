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

public import Papers.quantum_learning_and_measurement.LearnBridgeApproxCells

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite representatives and their exact weights
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
variable [MeasurableSpace Y] {ν : Measure Y} {q : Y → ℝ} {δ : ℝ}

open scoped Classical in
omit [Fintype J] in
theorem representative [Finite J] {μ : J → Measure Y} {g : J → Y → ℝ}
    (h : ∀ j, AEMeasurable (g j) (μ j)) (hu : ∀ j y, g j y ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (f : Y → V) (e : V → Y),
      (∀ k, MeasurableSet (f ⁻¹' {k})) ∧ ∀ j,
        ∀ᵐ y ∂μ j, g j y ≤ g j (e (f y)) + δ := by
  let _ := Fintype.ofFinite J
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  choose b hb he using fun j => bucket_ae (h j) (hu j) n hn
  let a (y : Y) (j : J) := b j y
  have ha : Measurable a := Measurable.of_eval hb
  let f := Set.rangeFactorization a
  have hf : Measurable f := ha.codRestrict (fun y => Set.mem_range_self y)
  obtain ⟨e,hd⟩ := Function.surjective_iff_hasRightInverse.mp
    (Set.rangeFactorization_surjective (f := a))
  refine ⟨Set.range a,inferInstance,f,e,fun k => (measurableSet_singleton k).preimage hf,
    fun j => ?_⟩
  filter_upwards [he j] with y hy
  exact hy _ (congrArg (fun t : Set.range a => t.val j) (hd (f y)).symm)

omit [MeasurableSpace Y] in
open scoped Classical in
theorem cell_sum (f : Y → U) (g : U → ℝ) (y : Y) :
    g (f y) = ∑ k, (f ⁻¹' {k}).indicator (fun _ => g k) y := by
  rw [sum_eq_single (f y)]
  · simp
  · intro k _ hk
    exact Set.indicator_of_notMem (Ne.symm hk) _
  simp

open scoped Classical in
theorem cell_integral [IsFiniteMeasure ν] (f : Y → U)
    (hf : ∀ k, MeasurableSet (f ⁻¹' {k})) (g : U → ℝ) :
    Integrable (fun y => g (f y)) ν ∧
      (∫ y, g (f y) ∂ν) = ∑ k, ν.real (f ⁻¹' {k}) * g k := by
  have h (k : U) : Integrable ((f ⁻¹' {k}).indicator (fun _ => g k)) ν :=
    (integrable_const _).indicator (hf k)
  simp_rw [cell_sum f g]
  refine ⟨integrable_finsetSum _ (fun k _ => h k),?_⟩
  rw [integral_finsetSum _ (fun k _ => h k)]
  exact sum_congr rfl fun k _ => by rw [integral_indicator (hf _),setIntegral_const,smul_eq_mul]


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
