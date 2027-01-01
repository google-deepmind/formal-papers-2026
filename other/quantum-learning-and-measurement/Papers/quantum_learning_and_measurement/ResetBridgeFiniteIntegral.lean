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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteTruncation

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}

open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

namespace JointMeasure

open scoped Classical in
/-- `traced` in the companion construction. -/
def traced (J : JointMeasure p n I) :
    Reuse.Records.PositiveLaw I (Fin n → history p) where
  op := J.op
  positive := J.positive
  nonzero := by rw [J.total.trace,Complex.one_re]; exact zero_lt_one

open scoped Classical in
theorem reference (J : JointMeasure p n I) (hs : MeasurableSet s) :
    J.traced.reference.real s = (J.op s).trace.re := by
  rw [J.traced.reference_real hs]
  change (J.op s).trace.re / (J.op Set.univ).trace.re = _
  rw [J.total.trace,Complex.one_re,div_one]

open scoped Classical in
theorem density_read (J : JointMeasure p n I) (hz : Physical p Z) (hs : MeasurableSet s) :
    (∫ y in s, rp (J.traced.density y) (_root_.Papers.quantum_learning_and_measurement.Phase.copies
        n Z) ∂J.traced.reference) =
      (J.law Z hz).real s := by
  rw [J.traced.read _ hs,J.result hz hs]
  rfl

open scoped Classical in
theorem integral_bound (J : JointMeasure p n I)
    {f : Mat (Fin n → history p) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hm : Measurable f) (hp : ∀ E, E.PosSemidef → 0 ≤ f E)
    (hs : ∀ w : ℝ, 0 ≤ w → ∀ E, f (w • E) = w * f E)
    (ht : ∀ (k : ℕ) (F : Fin k → Mat (Fin n → history p)), Joint p F → ∑ y, f (F y) ≤ c) :
    Integrable (fun y => f (J.traced.density y)) J.traced.reference ∧
      (∫ y, f (J.traced.density y) ∂J.traced.reference) ≤ c := by
  have he := hm.comp J.traced.strong.measurable
  have hn y := hp _ (J.traced.psd y)
  apply bounded_truncations hc he hn
  intro k
  let u := fun y (_ : Unit) => min (f (J.traced.density y)) (k:ℝ)
  have hi (i) : Integrable (fun y => u y i) J.traced.reference := by
    apply Integrable.of_bound (he.min measurable_const).aestronglyMeasurable (k:ℝ)
    refine Filter.Eventually.of_forall fun y => ?_
    change ‖u y i‖ ≤ k
    rw [Real.norm_of_nonneg (show 0 ≤ u y i from le_min (hn _) (by positivity))]
    exact min_le_right _ _
  obtain ⟨l,b,w,hw,hE,hU⟩ := Block.Cubature.simultaneous (q := u) J.traced.integrable hi
  let F := fun y => w y • J.traced.density (b y)
  have hf : Joint p F := by
    refine ⟨fun y => (J.traced.psd _).smul (hw y),?_⟩
    unfold F
    rw [hE,J.traced.total]
    exact J.total
  change (∫ y, u y () ∂J.traced.reference) ≤ _
  rw [← hU ()]
  refine (Finset.sum_le_sum ?_).trans (ht l F hf)
  intro i _
  unfold F
  rw [hs _ (hw i)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i)

end JointMeasure

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
