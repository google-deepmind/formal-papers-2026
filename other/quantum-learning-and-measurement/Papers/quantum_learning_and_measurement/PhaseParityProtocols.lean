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

public import Papers.quantum_learning_and_measurement.PhaseParityBlock
public import Papers.quantum_learning_and_measurement.PhaseProtocols

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The maximizing block as one qubit and as parallel GHZ parity

The arms and measurement axes are fixed before choosing circuit
representatives of either process. Both implementations have the same
nonnegative signed gap, even when the two hypotheses coincide.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

open QuantumLearning.CombFactor

variable {P : List Port} {L : ℕ} {X₀ X₁ W : Sq P ℂ}

/-- A single pair of arms implements an arbitrary feasible block. Align
the same readout axis for both protocols. -/
theorem cross.protocol_gap (hw : cross (portSpace P) W)
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hL : 1 ≤ L) (X₀ X₁ : Sq P ℂ) :
    ∃ (a d : Arm P) (u : ℂ), a.wiresᴴ * d.wires = (outputDim P : ℂ) • W ∧
      u * conj u = 1 ∧ (∀ t, axes hL u t * conj (axes hL u t) = 1) ∧
      ∀ (c₀ c₁ : Circuit P) (z₀ z₁ : ℂ), c₀.ValidAt z₀ → c₁.ValidAt z₁ →
        c₀.scaled z₀ = X₀ → c₁.scaled z₁ = X₁ →
        circuitAccept a d u L c₁ z₁ - circuitAccept a d u L c₀ z₀ = phaseGap L X₀ X₁ W ∧
        parallelAccept a d u hL c₁ z₁ - parallelAccept a d u hL c₀ z₀ = phaseGap L X₀ X₁ W := by
  obtain ⟨a,d,he⟩ := arms_realized ha ho hw
  obtain ⟨u,hu,haxis⟩ := align ((X₁*W).trace^L - (X₀*W).trace^L)
  refine ⟨a,d,u,he,hu,axes_unit hL hu,fun c₀ c₁ z₀ z₁ hc₀ hc₁ hx₀ hx₁ => ?_⟩
  rw [protocols_equal _ _ _ hL hc₁, protocols_equal _ _ _ hL hc₀, and_self,
    circuitAccept_eq he hc₁, circuitAccept_eq he hc₀, hx₀, hx₁, ← sub_div, add_sub_add_left_eq_sub,
    ← Complex.sub_re, ← mul_sub, haxis, Complex.ofReal_re]
  rfl

/-- Choose an actual maximizing block and implement its specified dilution
for all purifications of both candidates. -/
theorem R_uniform_parity (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hL : 1 ≤ L)
    (h₀ : proc (portSpace P) X₀) (h₁ : proc (portSpace P) X₁) :
    let r := R (portSpace P) L (mid X₀ X₁) (X₁-X₀)
    ∃ (Z F W : Sq P ℂ) (a d : Arm P) (u : ℂ),
      cross (portSpace P) Z ∧ scaledLoss L (mid X₀ X₁) Z ≤ 1/2 ∧
      rScore L (mid X₀ X₁) (X₁-X₀) Z = r ∧ tester (portSpace P) F ∧
      W = parityBlock L X₀ X₁ Z F ∧ cross (portSpace P) W ∧
      a.wiresᴴ * d.wires = (outputDim P : ℂ) • W ∧ u * conj u = 1 ∧
      (∀ t, axes hL u t * conj (axes hL u t) = 1) ∧
      2/5 * min 1 r ≤ phaseGap L X₀ X₁ W ∧
      (phaseGap L X₀ X₁ W ≤ 1/32 → W = Z ∧ 499/1000 * r ≤ phaseGap L X₀ X₁ W) ∧
      ∀ (c₀ c₁ : Circuit P) (z₀ z₁ : ℂ), c₀.ValidAt z₀ → c₁.ValidAt z₁ →
        c₀.scaled z₀ = X₀ → c₁.scaled z₁ = X₁ →
        circuitAccept a d u L c₁ z₁ - circuitAccept a d u L c₀ z₀ = phaseGap L X₀ X₁ W ∧
        parallelAccept a d u hL c₁ z₁ - parallelAccept a d u hL c₀ z₀ = phaseGap L X₀ X₁ W := by
  let _ := history_nonempty P ha ho
  obtain ⟨Z,F,W,_,_,hz,hy,he,hf,hwdef,hw,_,_,hl,hs⟩ :=
    R_parity_exists (portSpace_traceless P) h₀ h₁ hL
  obtain ⟨a,d,u,hwire,hu,haxes,hprob⟩ := hw.protocol_gap ha ho hL X₀ X₁
  exact ⟨Z,F,W,a,d,u,hz,hy,he,hf,hwdef,hw,hwire,hu,haxes,hl,hs,hprob⟩

/-- In circuit variables the same bit gap satisfies both lower bounds. -/
theorem R_physical_parity {c₀ c₁ : Circuit P} {z₀ z₁ : ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hL : 1 ≤ L)
    (h₀ : c₀.ValidAt z₀) (h₁ : c₁.ValidAt z₁) :
    let r := R (portSpace P) L (mid (c₀.scaled z₀) (c₁.scaled z₁)) (c₁.scaled z₁ - c₀.scaled z₀)
    ∃ (a d : Arm P) (u : ℂ) (b : ℝ), u * conj u = 1 ∧
      (∀ t, axes hL u t * conj (axes hL u t) = 1) ∧
      |circuitAccept a d u L c₁ z₁ - circuitAccept a d u L c₀ z₀| = b ∧
      |parallelAccept a d u hL c₁ z₁ - parallelAccept a d u hL c₀ z₀| = b ∧
      2/5 * min 1 r ≤ b ∧ (b ≤ 1/32 → 499/1000 * r ≤ b) := by
  obtain ⟨_,_,W,a,d,u,_,_,_,_,_,_,_,hu,haxes,hl,hs,hprob⟩ :=
    R_uniform_parity ha ho hL (c₀.physical z₀ h₀) (c₁.physical z₁ h₁)
  obtain ⟨hqubit,hghz⟩ := hprob c₀ c₁ z₀ z₁ h₀ h₁ rfl rfl
  have hnonneg : 0 ≤ phaseGap L (c₀.scaled z₀) (c₁.scaled z₁) W := by unfold phaseGap; positivity
  refine ⟨a,d,u,_,hu,haxes,?_,?_,hl,fun hb => (hs hb).2⟩
  · rw [hqubit, abs_of_nonneg hnonneg]
  · rw [hghz, abs_of_nonneg hnonneg]


end Phase
end

end Papers.quantum_learning_and_measurement
