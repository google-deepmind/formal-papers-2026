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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewAssignments

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Dyadic Reuse.Records MeasureTheory

variable {A Ω α ι J : Type} [Fintype A] [DecidableEq A] [Fintype Ω] [Fintype ι]
  [Fintype α] [DecidableEq α] [Fintype J]
  {V : Submodule ℝ (Mat A)} {m : ℕ} {L : Set (List ℕ)}
  {U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ} {P : Ω → Mat A → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {β : Y → Type} [∀ y, Fintype (β y)] [∀ y, DecidableEq (β y)]
  {depth : Y → ℕ} {C : ∀ y, Operation (Fin (depth y) → A) (β y)}

omit [MeasurableSpace Y] in
omit [∀ y, DecidableEq (β y)] in
lemma selected_total (b : ι → Y) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ X : ℕ → Mat A, (∀ i, proc V (X i)) →
      ∑ j, w j * checked depth C X (b j) = 1) :
    Valid V (fun i => depth (b i)) (β := fun i => β (b i)) (fun i => rescale (w i) (C (b i))) := by
  classical
  intro X hx
  have he (y : Y) : (checked depth C X y : ℂ) = ((C y).push (tape (depth y) X)).trace := by
    rw [checked,Operation.trace_push]
    exact (trace_real ((C y).pull_psd (PosSemidef.one)).isHermitian
        (Phase.tensor_psd _ (fun i => (hx _).1)).isHermitian)
  have ht := congrArg Complex.ofReal (h X hx)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,he,Complex.ofReal_one] at ht
  simpa only [rescale_push (hw _),trace_smul,Complex.real_smul] using ht

omit [∀ y, DecidableEq (β y)] [Fintype J] in
theorem Normalized.selected [Finite J] (h : Normalized V μ depth C) (hd : ∀ y, depth y ≤ m)
    {q : Y → J → ℝ} (hq : ∀ j, Integrable (fun y => q y j) μ) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ),
      (∀ i, 0 ≤ w i) ∧ Valid V (fun i => depth (b i)) (β := by
  classical
  let _ := Fintype.ofFinite J
  exact fun i => β (b i)) (fun i =>
          rescale (w i) (C (b i))) ∧
      ∀ j, ∑ i, w i * q (b i) j = ∫ y, q y j ∂μ := by
  classical
  obtain ⟨ι,_,x,hx,he⟩ := spanning m V
  let g := fun y => Sum.elim (fun i => checked depth C (x i) y) (q y)
  have hg (i) : Integrable (fun y => g y i) μ := by
    cases i with
    | inl i => exact (h _ (hx i)).1
    | inr j => exact hq j
  obtain ⟨k,b,w,hw,_,ht⟩ := Block.Cubature.simultaneous (integrable_const (0:ℝ)) (q := g) hg
  refine ⟨k,b,w,hw,selected_total b w hw ?_,fun j => ht (.inr j)⟩
  let T := ∑ i, w i • checkMap C hd (b i)
  have hr (X) : T (pages m X) = ∑ i, w i * checked depth C X (b i) := by
    simp only [T,LinearMap.sum_apply,LinearMap.smul_apply,checkMap_eq,smul_eq_mul]
  have hg' (i : ι) : T (pages m (x i)) = 1 :=
    (hr _).trans ((ht (.inl i)).trans (h _ (hx i)).2)
  exact fun X hX => (hr _).symm.trans (he T hg' X hX)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
