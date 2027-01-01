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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteIntegral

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
variable {κ : Type} [Fintype κ]
  {X : Mat (Fin n → history p)} {G : κ → Mat (Fin n → history p)}

open scoped Classical in
/-- `scoreTerm` is given by `∑ i, (rp E (G i))^2 / rp E X`. -/
def scoreTerm (X : Mat T) (G : κ → Mat T) (E : Mat T) : ℝ :=
  ∑ i, (rp E (G i))^2 / rp E X

omit [DecidableEq T] [Nonempty T] in
open scoped Classical in
lemma measurable_score (X : Mat T) (G : κ → Mat T) :
    Measurable (scoreTerm X G) := by
  have h (Z : Mat T) : Measurable (fun E => rp E Z) := by
    simp_rw [rp_comm _ Z]
    exact (pairMap Z).toContinuousLinearMap.continuous.measurable
  exact Finset.measurable_sum Finset.univ fun i _ => ((h _).pow_const 2).div (h _)

omit [DecidableEq T] [Nonempty T] in
open scoped Classical in
lemma scale_score (X : Mat T) (G : κ → Mat T) (w : ℝ) (E : Mat T) :
    scoreTerm X G (w • E) = w * scoreTerm X G E := by
  unfold scoreTerm
  rw [Finset.mul_sum]
  have hh (Z : Mat T) : rp (w • E) Z = w * rp E Z := by
    rw [rp_comm,rp_smul,rp_comm E]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hh,hh,mul_pow]
  by_cases h : w = 0
  · simp [h]
  rw [sq w,mul_assoc w w,mul_div_mul_left _ _ h,mul_div_assoc]

open scoped Classical in
theorem JointMeasure.fisher_trace (J : JointMeasure p n I)
    (hx : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ (k : ℕ) (F : Fin k → Mat (Fin n → history p)), Joint p F →
      ∑ y, scoreTerm X G (F y) ≤ c) :
    Integrable (fun y => scoreTerm X G (J.traced.density y)) J.traced.reference ∧
      (∫ y, scoreTerm X G (J.traced.density y) ∂J.traced.reference) ≤ c :=
  J.integral_bound hc (measurable_score _ _)
    (fun _ he => Finset.sum_nonneg (fun _ _ =>
      div_nonneg (sq_nonneg _) (rp_nonneg he hx)))
    (fun w _ => scale_score X G w) ht

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
