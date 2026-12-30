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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteJointInfo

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

open Filter

open scoped Classical in
theorem bounded_truncations {μ : Measure I} [IsFiniteMeasure μ] {f : I → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hm : Measurable f) (hp : ∀ y, 0 ≤ f y)
    (h : ∀ k : ℕ, (∫ y, min (f y) (k:ℝ) ∂μ) ≤ c) :
    Integrable f μ ∧ (∫ y, f y ∂μ) ≤ c := by
  let g (k : ℕ) (y : I) := min (f y) (k:ℝ)
  let z (k : ℕ) (y : I) := ENNReal.ofReal (g k y)
  have hg (k) : Measurable (g k) := hm.min measurable_const
  have hn (k y) : 0 ≤ g k y := le_min (hp _) (by positivity)
  have hi (k) : Integrable (g k) μ := by
    apply Integrable.of_bound (hg k).aestronglyMeasurable (k:ℝ)
    exact Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hn k y)]; exact min_le_right _ _
  have hz : Monotone z := fun i j hij _ =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  have he (y : I) : ENNReal.ofReal (f y) = ⨆ k, z k y := by
    obtain ⟨k,hk⟩ := exists_nat_gt (f y)
    apply le_antisymm
    · exact (by simp only [z,g,min_eq_left hk.le,le_refl] : ENNReal.ofReal (f y) ≤ z k y).trans
        (le_iSup (fun i => z i y) k)
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hu : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal c := by
    simp_rw [he]
    rw [lintegral_iSup (fun k => (hg k).ennreal_ofReal) hz]
    refine iSup_le fun k => ?_
    change (∫⁻ y, ENNReal.ofReal (g k y) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hn k))]
    exact ENNReal.ofReal_le_ofReal (h k)
  have hp' : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  have hI : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp').mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hp',ENNReal.ofReal_le_ofReal_iff hc] at hu
  exact ⟨hI,hu⟩

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
