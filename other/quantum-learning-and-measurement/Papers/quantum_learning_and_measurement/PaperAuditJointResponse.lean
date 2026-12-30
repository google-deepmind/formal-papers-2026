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

public import Papers.quantum_learning_and_measurement.StreamLaw
public import Papers.quantum_learning_and_measurement.StreamSlots
public import Papers.quantum_learning_and_measurement.PaperAuditJointStrict
public import Papers.quantum_learning_and_measurement.StopBridgeReferenceSet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The complete linear response of a fixed measurement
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

variable [Fintype ι] [DecidableEq ι] {Y : Type} [Fintype Y]
  {H : Y → Mat (∀ i, n i)}

/-- `fixedLaw` is given by `rp (H y) (Stream.tensor (f x))`. -/
def fixedLaw (H : Y → Mat (∀ i, n i)) (f : E → ∀ i, Mat (n i))
    (y : Y) (x : E) := rp (H y) (Stream.tensor (f x))

variable [FiniteDimensional ℝ E]

/-- `response` has type `E →L[ℝ] ℝ` in the complete linear response of a fixed measurement. -/
def response (X : ∀ i, Mat (n i)) (D : ∀ i, E →L[ℝ] Mat (n i))
    (T : Mat (∀ i, n i)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun v => rp T (Stream.tangent X (fun i => D i v))
    map_add' := by
      intro x y
      simp only [Stream.tangent,map_add,Stream.slot_add,Finset.sum_add_distrib,rp_add]
    map_smul' := by
      intro a x
      simp only [Stream.tangent,map_smul,Stream.slot_smul_real,← Finset.smul_sum,rp_smul,
        RingHom.id_apply,smul_eq_mul] } : E →ₗ[ℝ] ℝ)

omit [Fintype Y] in
omit [∀ i, DecidableEq (n i)] in
theorem differentiated (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (H : Y → Mat (∀ i, n i)) (y : Y) (v : E) :
    HasDerivAt (StopBridge.line v (fixedLaw H f y)) (response (f 0) D (H y) v) 0 := by
  classical
  have h := Stream.law_derivative (f := fun t : ℝ => f (t • v)) (hf v) H y
  rw [zero_smul] at h
  exact h

/-- `sample` has type `StopBridge.Reference E Y` in the complete linear response of a fixed
measurement. -/
def sample (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hh : ∀ y, (H y).PosSemidef) (ht : Stream.normalized S (∑ y, H y)) :
    StopBridge.Reference E Y where
  Q := fixedLaw H f
  D := fun y => response (f 0) D (H y)
  law := {
    smooth := fun v => ⟨fun y t => rp_nonneg (hh y)
      (Stream.tensor_psd (fun i => (hp (t • v) i).1)),
      fun y => (differentiated hf H y v).differentiableAt⟩
    total := fun x => Stream.law_normalized (f := fun _ => f x) (t := 0) ht (hp x) }
  slope := differentiated hf H

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
