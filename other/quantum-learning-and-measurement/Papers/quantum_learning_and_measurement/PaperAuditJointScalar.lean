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

public import Papers.quantum_learning_and_measurement.PaperAuditJointPrepared

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A scalar report with every nuisance response fixed
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}
variable {Ω : Type} [Fintype Ω] {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}
variable [Nonempty Ω] [∀ i, Nonempty (n i)] [FiniteDimensional ℝ E]
theorem support (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) (v : E) :
    ∃ z ∈ attainable (Prepared slots S f D), √(envelope slots S f D v) ≤ z v := by
  let p := fun t : ℝ => f (t • v)
  obtain ⟨w,hw⟩ := winning_word slots S (f 0) (fun i => D i v)
  obtain ⟨d⟩ := design (f := p) (D := fun i => D i v) hv
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    (fun t _ => hp (t • v)) (hf v) (slots w)
  obtain ⟨z,hz,hv⟩ := earned_response hp hf v w d
  refine ⟨z,hz,le_trans (Real.sqrt_le_sqrt ?_) hv⟩
  unfold envelope
  rw [hw]
  have ht : p 0 = f 0 := by simp [p]
  exact le_trans (le_of_eq (congrArg (fun X => WordFamily.score S X (fun i => D i v)
      (slots w)) ht.symm)) d.score_le

/-- One pre-experiment lottery suffices for each requested linear
response. There is no choice of design after the unknown input changes. -/
theorem simultaneous (h : Test slots S H)
    (hv : ∀ i, traceless (S i)) (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    Simulation (transcript slots H f) (Prepared slots S f D) 9 :=
  simulate (support slots hv hp hf) (fun v => benchmark_nonneg slots S (f 0)
    (fun i => D i v)) (bounded h hv hp hf)

theorem scalar (h : Test slots S H)
    (hv : ∀ i, traceless (S i)) (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : (Σ w, A w) → ℝ} {g : E →L[ℝ] ℝ}
    (hy : Calibrated (transcript slots H f) Y g) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → E → ℝ) (Z : R → ℝ),
      Draw (Prepared slots S f D) R Q ∧ StopBridge.Law Q ∧
      nominal Q Z = nominal (transcript slots H f) Y ∧ Calibrated Q Z g ∧
      risk Q Z ≤ 9 * risk (transcript slots H f) Y :=
  (simultaneous h hv hp hf).scalar hy

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
