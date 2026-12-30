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

public import Papers.quantum_learning_and_measurement.PaperAuditPathRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information from the choice of a device

A diagonal first state is followed by one of two fixed states. The
reported outcome in either branch is a constant. The Fisher information
of the complete record is exactly the Bernoulli Fisher information.
-/

noncomputable section
namespace QuantumLearning.PathRead

open Topology _root_.Papers.quantum_learning_and_measurement.Phase WordFamily Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- `flag` in information from the choice of a device. -/
def flag (t : ℝ) : Option Bool → Mat Bool
  | none => diagonal fun b => if b then (2*t : ℝ) else ((2*(1-t) : ℝ) : ℂ)
  | some _ => 1

lemma legal (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Option Bool) :
    proc (family i) (flag t i) := by
  cases i with
  | some b => exact proc_one _
  | none =>
    constructor
    · apply PosSemidef.diagonal
      intro b
      rcases ht with ⟨h₀,h₁⟩
      cases b <;> simp [Complex.nonneg_iff] <;> linarith
    · change (flag t none - 1).trace = 0
      simp [flag, trace_sub, trace_diagonal]
      ring

lemma choice (b : Bool) : law paths reader flag b () =
    fun t => if b then t else 1-t := by
  funext t
  unfold law rp
  rw [read_bit (flag t) b (proc_one _)]
  cases b <;> simp [flag]

theorem information_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    information paths reader flag t = 1/(t*(1-t)) := by
  obtain ⟨h₀,h₁⟩ := ht
  have hn := sub_pos.mpr h₁
  have choiceUnit (b : Bool) := show law paths reader flag b default =
      fun x => if b then x else 1-x from choice b
  unfold information
  simp only [Fintype.sum_bool, Fintype.sum_unique, choiceUnit, Bool.false_eq_true,
    ↓reduceIte, h₀, hn]
  rw [show deriv (fun x : ℝ => x) t = 1 from deriv_id t,
    show deriv (fun x : ℝ => 1 - x) t = -1 from by
      simp]
  field_simp
  ring

/-- Normalize using the actual branch mass. A constant conditional law has zero score. -/
def conditional (b : Bool) (x : ℝ) : ℝ :=
  law paths reader flag b () x / ∑ u : Unit, law paths reader flag b u x

theorem terminal_information (b : Bool) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    conditional b t = 1 ∧ deriv (conditional b) t = 0 := by
  have h : conditional b =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hp : 0 < law paths reader flag b () x := by
      rw [choice]
      split
      · exact hx.1
      · exact sub_pos.mpr hx.2
    unfold conditional
    rw [Fintype.sum_unique]
    exact div_self hp.ne'
  exact ⟨h.eq_of_nhds, h.deriv_eq.trans (deriv_const t 1)⟩

end QuantumLearning.PathRead
end

end Papers.quantum_learning_and_measurement
