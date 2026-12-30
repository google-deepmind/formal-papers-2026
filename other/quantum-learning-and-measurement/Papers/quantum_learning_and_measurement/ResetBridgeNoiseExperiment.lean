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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Readout laws for arbitrary deadlines and basis-state probes
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


/-- `Basis` is given by `∃ E : Bool → Mat Q, POVM E ∧ P = run v (fun _ : Fin m => basis) E`. -/
def Basis (v : ℝ) (m : ℕ) (P : Bool → ℝ → ℝ) : Prop :=
  ∃ E : Bool → Mat Q, POVM E ∧ P = run v (fun _ : Fin m => basis) E

theorem Basis.experiment {P : Bool → ℝ → ℝ} (h : Basis v m P) : Experiment v m P := by
  obtain ⟨E,he,rfl⟩ := h
  exact ⟨_,_,fun _ => (basis_arm v).valid,he,rfl⟩

theorem Arm.experiment (hv : Visible v) {Z : Mat Wire} {c d : ℝ} (h : Arm v Z c d)
    (m : ℕ) :
    ∃ E : Bool → Mat Q, POVM E ∧
      StopFilter.information (run v (fun _ : Fin m => Z) E) = reward m c d ∧
      ∀ b, run v (fun _ : Fin m => Z) E b 0 = 1/2 := by
  obtain ⟨E,he,ht,hb,hi⟩ := h.sign m
  refine ⟨E,⟨he,ht⟩,?_,?_⟩
  · exact (raw_information hv (fun _ => h.valid) ⟨he,ht⟩).trans hi
  · intro b
    rw [run,finalLaw_zero,hb]

theorem Visible.bit (hv : Visible v) (m : ℕ) :
    ∃ P : Bool → ℝ → ℝ, Experiment v m P ∧ StopFilter.information P = I m v ∧
      ∀ b, P b 0 = 1/2 := by
  obtain ⟨Z,c,d,hz,he⟩ := hv.plan m
  obtain ⟨E,hE,hq,hh⟩ := hz.experiment hv m
  exact ⟨_,⟨_,E,fun _ => hz.valid,hE,rfl⟩,hq.trans he,hh⟩

theorem Visible.ordinary (hv : Visible v) (m : ℕ) :
    ∃ P : Bool → ℝ → ℝ, Basis v m P ∧ StopFilter.information P = reward m v v ∧
      ∀ b, P b 0 = 1/2 := by
  obtain ⟨E,hE,hq,hh⟩ := (basis_arm v).experiment hv m
  exact ⟨_,⟨E,hE,rfl⟩,hq,hh⟩

theorem Visible.experimental_maximum (hv : Visible v) (m : ℕ) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Experiment v m P ∧ StopFilter.information P = a} (I m v) := by
  constructor
  · obtain ⟨P,hp,hi,_⟩ := hv.bit m
    exact ⟨Bool,inferInstance,P,hp,hi⟩
  · rintro _ ⟨_,_,_,hp,rfl⟩
    exact hp.upper hv

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
