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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTrajectory
public import Papers.quantum_learning_and_measurement.ReceiverSkyTags

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering the phase requires the sign that the null test discards
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

theorem dark_symmetry {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u ^ 2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (φ : ℝ) :
    (blind hu).law (x+circular (φ+π)) = (blind hu).law (x+circular φ) := by
  have h : (blind hu).law (x+circular (φ+π)) true = (blind hu).law (x+circular φ) true := by
    simp only [blind,lottery,combine,major_power hx,minor_power hu he hx,
      power,Real.cos_add_pi,Real.sin_add_pi,mul_neg,Real.sin_neg,neg_sq]
  have a := ((blind hu).normalized (x+circular (φ+π))).2
  have b := ((blind hu).normalized (x+circular φ)).2
  rw [Fintype.sum_bool,h] at a
  rw [Fintype.sum_bool] at b
  funext i
  cases i
  · exact add_left_cancel (a.trans b.symm)
  exact h

theorem signed_distinct (φ : ℝ) : record (φ+π) ≠ record φ := by
  intro h
  have hs := (recover (φ+π)).1
  have hc := (recover (φ+π)).2
  rw [h,(recover φ).1,Real.sin_add_pi] at hs
  rw [h,(recover φ).2,Real.cos_add_pi] at hc
  have h0 := Real.sin_sq_add_cos_sq φ
  rw [show Real.sin φ = 0 by linarith only [hs],
    show Real.cos φ = 0 by linarith only [hc]] at h0
  norm_num at h0

theorem record_eq_iff (φ ψ : ℝ) : observed φ = observed ψ ↔ record φ = record ψ := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (i,true)
    cases i
    · exact mul_left_cancel₀ (by norm_num [fraction] : 1-fraction ≠ 0) hi
    exact mul_left_cancel₀ (by norm_num [fraction] : fraction ≠ 0) hi
  intro h
  have h1 : first φ = first ψ := by rw [first,first,← (recover φ).1,h,(recover ψ).1]
  have h2 : second φ = second ψ := by rw [second,second,← (recover φ).2,h,(recover ψ).2]
  rw [observed,observed,h1,h2]

theorem implement_signed (φ : ℝ) :
    measured (implement balanced) (implement balanced) φ = observed φ := by
  rw [measured,implemented,implemented]; rfl

theorem readout_from_receiver {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u ^ 2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (last p : ℝ) :
    tagged ((signedReading (norm_one (α:=ℂ)).le).law (x+received last p))
      ((signedReading hu).law (x+received last p)) =
    observed (middle (last-finish) p) := by
  rw [received_eq]
  obtain ⟨h,g⟩ := physical_pair hu he hx (middle (last-100000) p)
  rw [h,g]
  rfl

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
