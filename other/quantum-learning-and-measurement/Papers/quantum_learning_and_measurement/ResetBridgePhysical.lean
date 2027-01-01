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

public import Papers.quantum_learning_and_measurement.ResetBridgeReceiver
public import Papers.quantum_learning_and_measurement.PhaseReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical reset comparison for arbitrary causal ports

A declared schedule has either one fresh ordinary measurement per call,
or one control qubit per block with a terminal equatorial readout.
Only the outcome record reaches the final randomized decision.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Archive Records QuantumLearning.CombFactor

variable {P : List Port} {M : ℕ} {L : Set (List ℕ)}


/-- Physical in physical reset comparison for arbitrary causal ports. -/
inductive Physical (P : List Port) (M : ℕ) (L : Set (List ℕ)) :
    (Circuit P → ℂ → ℝ) → Prop
  | reports {l : List ℕ} (h : l ∈ L) {T : Tester P (history P)} {E : history P → Sq P ℂ}
      (hE : ∀ j, (E j).PosSemidef) (hT : (∑ j, E j) = 1)
      {d : (Fin M → history P) → ℝ} (hd : Decision d) :
      Physical P M L (fun c z =>
        avg (independentLaw (fun _ : Fin M => fun j => observed T (E j) c z)) d)
  | qubits {l : List ℕ} (h : l ∈ L) {a b : Fin l.length → Arm P}
      {u : Fin l.length → ℂ} (hu : ∀ i, u i * conj (u i) = 1)
      {d : (Fin l.length → Bool) → ℝ} (hd : Decision d) :
      Physical P M L (fun c z =>
        avg (bitRecord (fun i => circuitAccept (a i) (b i) (u i) (l.get i) c z)) d)

theorem Small.realized {p : Sq P ℂ → ℝ} (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hp : Small (portSpace P) M L p) :
    ∃ q, Physical P M L q ∧ ∀ (c : Circuit P) (z : ℂ), c.ValidAt z → q c z = p (c.scaled z) := by
  let _ := history_nonempty P ha ho
  cases hp with
  | fresh h hH hT hd =>
    obtain ⟨T,E,hE,hs,he⟩ := causal_receiver ha ho hH hT
    refine ⟨_,Physical.reports (T := T) h hE hs hd,?_⟩
    intro c z _
    simp only [he]
    rfl
  | @phase l h W hw u hu d hd =>
    have hi (i : Fin l.length) : l.get i ∈ l := List.mem_iff_get.mpr ⟨i,rfl⟩
    choose a b he using fun i => arms_realized ha ho (hw _ (hi i))
    refine ⟨_,Physical.qubits (a := a) (b := b) h hu hd,?_⟩
    intro c z hc
    simp only [fun i => circuitAccept_eq (he i) hc (l.get i) (u i)]
    rfl

theorem physical_principle {X Y : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hx : proc (portSpace P) X)
    (hy : proc (portSpace P) Y) (hm : 0 < M) (hl : Schedules M L) :
    ∃ p q, Small (portSpace P) M L p ∧ Physical P M L q ∧
      (∀ (c : Circuit P) (z : ℂ), c.ValidAt z → q c z = p (c.scaled z)) ∧
      lowerGuarantees (portSpace P) M L X Y (p Y-p X) ∧
      dominates (portSpace P) L X Y (p Y-p X) := by
  let _ := history_nonempty P ha ho
  obtain ⟨p,hp,h,hdom⟩ := reset_comparison (portSpace_traceless P) hx hy hm hl
  obtain ⟨q,hq,he⟩ := hp.realized ha ho
  exact ⟨p,q,hp,hq,he,h,hdom⟩

theorem physical_reset {c₀ c₁ : Circuit P} {z₀ z₁ : ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h₀ : c₀.ValidAt z₀) (h₁ : c₁.ValidAt z₁) (hm : 0 < M) (hl : Schedules M L) :
    ∃ q, Physical P M L q ∧
      lowerGuarantees (portSpace P) M L (c₀.scaled z₀) (c₁.scaled z₁) (q c₁ z₁-q c₀ z₀) ∧
      dominates (portSpace P) L (c₀.scaled z₀) (c₁.scaled z₁) (q c₁ z₁-q c₀ z₀) := by
  obtain ⟨p,q,_,hq,he,h,hd⟩ := physical_principle ha ho (c₀.physical _ h₀)
    (c₁.physical _ h₁) hm hl
  exact ⟨q,hq,by rwa [he _ _ h₁,he _ _ h₀],by rwa [he _ _ h₁,he _ _ h₀]⟩

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
