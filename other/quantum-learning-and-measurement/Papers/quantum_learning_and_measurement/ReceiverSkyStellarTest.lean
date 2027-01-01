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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTwelveInputs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single qubit readout distinguishes each specified pair after a quadratic fit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- The amplitude and screen orientation of the rival need not be known.
Only the five chosen input slots are restricted. -/
def interferes (j : Fin 12) (v : Tape Times) :=
  ∃ a b c z : ℂ, ∀ i : Fin 5,
    v (slots i) = a + b*i.val + c*(i.val:ℂ)^2 + z*nominal j i

/-- `matchesStar` is given by `∃ q : ℂ, q ≠ 0 ∧ ∀ k, e (slots k) = q * nominal i k`. -/
def matchesStar (i : Fin 12) (e : Tape Times) :=
  ∃ q : ℂ, q ≠ 0 ∧ ∀ k, e (slots k) = q * nominal i k

theorem sampled_star {i : Fin 12} {F : Times → ℂ}
    (h : ∀ k, F (slots k) = (1 / 10 ^ 70 : ℂ) * nominal i k) :
    matchesStar i (historyAction F) := by
  have hp := unit_pos
  refine ⟨((unitAction * 10^70 : ℝ) : ℂ)*(1/10^70 : ℂ),?_,?_⟩
  · apply mul_ne_zero
    · exact_mod_cast (show unitAction * 10^70 ≠ 0 by positivity)
    · norm_num
  · intro k
    rw [real_series,h k,mul_assoc]

theorem rejected {j : Fin 12} {v : Tape Times} (h : interferes j v) :
    v ∈ rejectedBy (nominal j) := by
  obtain ⟨a,b,c,z,h⟩ := h
  exact removes _ a b c z _ h

/-- Quantifiers matter. For each pair and each specified nonzero target
template choose a receiver *before* the unknown coefficients. Even the
coefficients under the null and alternative can differ. -/
theorem stellar_decision (i j : Fin 12) (h : i ≠ j)
    (e : Tape Times) (he : matchesStar i e) :
    ∃ p : ℝ, 1/2 < p ∧ ∃ (u : Times → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) (M : Readout Bool),
    ∀ x y : Tape Times, interferes j x → interferes j y →
      (tideReading hu M).law x false = p ∧
      (tideReading hu M).law (y + e) true = p := by
  obtain ⟨q,hq,hf⟩ := he
  let N := rejectedBy (nominal j)
  have hn : e ∉ N := signal_five (nominal i) (nominal j) (independent_pair i j h) hq e hf
  have hd : 0 < Metric.infDist e (N : Set _) :=
    (N.isClosed_of_finiteDimensional.notMem_iff_infDist_pos N.nonempty).mp hn
  have ha : 0 < separation e N := lt_min hd (by positivity)
  have hb : separation e N < π :=
    (angle_range e N).2.trans_lt (by linarith only [Real.pi_pos])
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hb
  obtain ⟨u,hu,M,hm⟩ := tidal_success e N
  exact ⟨odds e N,by unfold odds; linarith only [hs],u,hu,M,
    fun x y hx hy => ⟨(hm x (rejected hx)).1,(hm y (rejected hy)).2⟩⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
