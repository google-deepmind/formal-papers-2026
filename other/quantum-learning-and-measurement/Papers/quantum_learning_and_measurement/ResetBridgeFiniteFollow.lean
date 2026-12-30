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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteStore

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
open MeasureTheory Block.Learn
variable {I M D T' P G : Type} [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype T'] [DecidableEq T'] [Nonempty T']
  [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] [Nonempty G]
  [MeasurableSpace I] {root : Stage P PUnit} {pending : Pending P M}
  {ρ : Mat (B × P) → Mat (M × D)}
  {q : Source B P → Set I → ℝ} {t : ℕ}
open Finset

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]

theorem uniform_law : ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
    ∀ y, μ.real {y} = (Fintype.card Ω : ℝ)⁻¹ := by
  let μ := (Fintype.card Ω : ENNReal)⁻¹ • (Measure.count : Measure Ω)
  refine ⟨μ, ⟨?_⟩, ?_⟩
  · rw [show (Set.univ : Set Ω) = ↑(univ : Finset Ω) by simp, show μ = _ from rfl,
      _root_.smul_apply, smul_eq_mul, Measure.count_apply_finset, card_univ]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  · intro y
    simp [Measure.real_def, μ]

omit [Nonempty B] in
theorem measureNext (F : Ω → Mat D) (hp : ∀ y, 0 ≤ F y) (ht : ∑ y, F y = 1)
    (u : Ω → Source B P → Set I → ℝ) (hu : ∀ y, Interactive root R n (u y)) :
    Interaction root R pending k n ρ
      (fun X s => ∑ y, (Matrix.trace (onRight M (F y) * ρ X.val)).re * u y X s) := by
  obtain ⟨μ, hμ, hm⟩ := uniform_law (Ω := Ω)
  let d : ℝ := Fintype.card Ω
  have hd : 0 < d := by dsimp [d]; positivity
  let K := fun y => CFC.sqrt (d • F y)
  have he (y) : (K y)ᴴ * K y = d • F y := by
    rw [← Matrix.star_eq_conjTranspose, show K y = _ from rfl, (CFC.sqrt_nonneg _).star_eq,
      CFC.sqrt_mul_sqrt_self _ (smul_nonneg hd.le (hp y))]
  let q := fun (y : Ω) (X : Source B P) (s : Set I) =>
    d * (Matrix.trace (onRight M (F y) * ρ X.val)).re * u y X s
  have hq (X s) : (∫ y, q y X s ∂μ) =
      ∑ y, (Matrix.trace (onRight M (F y) * ρ X.val)).re * u y X s := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun y _ => by
      rw [hm]
      change d⁻¹ * (d * _ * _) = _
      rw [mul_assoc d,inv_mul_cancel_left₀ hd.ne']
  simp_rw [← hq]
  apply Interaction.branch (q := q) (G := PUnit) μ (fun y _ => K y)
  · exact Integrable.of_finite
  · rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_unique, he, hm, smul_smul]
    convert ht using 1
    exact sum_congr rfl fun y _ => by change (d⁻¹ * d) • F y = _; rw [inv_mul_cancel₀ hd.ne',
        one_smul]
  · exact fun _ _ _ => Integrable.of_finite
  intro y
  have hb (X : Mat (B × P)) :
      (Matrix.trace (instrument (fun _ : PUnit => onRight M (K y)) (ρ X))).re =
      d * (Matrix.trace (onRight M (F y) * ρ X)).re := by
    rw [instrument, Fintype.sum_unique, trace_mul_cycle,
      onRight, conjTranspose_kronecker, ← mul_kronecker_mul,
      conjTranspose_one, one_mul, he]
    have hsub : (1 : Mat M) ⊗ₖ (d • F y) = d • onRight M (F y) := by
      ext
      simp [onRight, mul_left_comm]
    rw [hsub, smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  obtain ⟨N, _, _, σ, hs, hσ, h⟩ := hu y
  unfold q
  simp_rw [← hb]
  exact .reset _ hs hσ h

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
