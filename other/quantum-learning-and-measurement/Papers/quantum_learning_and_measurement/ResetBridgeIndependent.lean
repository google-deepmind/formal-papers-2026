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

public import Papers.quantum_learning_and_measurement.ResetBridgeConditional
public import Papers.quantum_learning_and_measurement.StopBridgeMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Preset lists of independent block experiments
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


/-- Run in preset lists of independent block experiments. -/
inductive Run (B : ℕ → Procedures E) :
    List ℕ → ∀ {Ω : Type} [Fintype Ω], (Ω → E → ℝ) → Prop
  | empty : Run B [] (fun _ : Unit => fun _ => 1)
  | cons {m : ℕ} {l : List ℕ} {ι Ω : Type} [Fintype ι] [Fintype Ω]
      {Q : ι → E → ℝ} {P : Ω → E → ℝ} (hq : B m ι Q) (hp : Run B l P) :
      Run B (m::l) (StopBridge.independent Q P)

/-- `tests` is given by `fun Ω _ P => ∃ H : Ω → Mat (Fin m → n), (∀ i, (H i).PosSemidef) ∧
normalized V (∑ i, H i) ∧ P = outcomes H f`. -/
def tests (V : Submodule ℝ (Mat n)) (f : E → Mat n) (m : ℕ) : Procedures E :=
  fun Ω _ P => ∃ H : Ω → Mat (Fin m → n), (∀ i, (H i).PosSemidef) ∧
    normalized V (∑ i, H i) ∧ P = outcomes H f

/-- `preset` is given by `fun _ _ P => ∃ l ∈ L, Run B l P`. -/
def preset (B : ℕ → Procedures E) (L : Set (List ℕ)) : Procedures E :=
  fun _ _ P => ∃ l ∈ L, Run B l P

variable {B C : ℕ → Procedures E} {Q : ι → E → ℝ}

theorem independent_info (hq : Law Q) (hp : Law P) (v : E) :
    earned (StopBridge.independent Q P) v = earned Q v + earned P v := by
  rw [earned,StopBridge.independent,hq.info_chain (fun _ => hp),← Finset.sum_mul,hq.total,one_mul]
  rfl

lemma empty_law : Law (fun _ : Unit => fun _ : E => (1:ℝ)) := by
  exact ⟨fun _ => ⟨fun _ _ => zero_le_one,fun _ => differentiableAt_const _⟩,by simp⟩

lemma empty_earned (v : E) : earned (fun _ : Unit => fun _ : E => 1) v = 0 := by
  have hd : deriv (StopBridge.line v (fun _ : E => (1:ℝ))) 0 = 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).deriv
  simp [earned, StopFilter.information, StopFilter.contribution, observe, hd]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Run.transfer (h : Run B l P)
    (hb : ∀ (m : ℕ) (_ : m ∈ l) {ι : Type} [Fintype ι] {Q : ι → E → ℝ}, B m ι Q → C m ι Q) :
    Run C l P := by
  induction h with
  | empty => exact .empty
  | cons hq _ ih =>
    exact .cons (hb _ List.mem_cons_self hq)
      (ih fun m hm => hb m (List.mem_cons_of_mem _ hm))

theorem Run.law (h : Run B l P)
    (hb : ∀ (m : ℕ) {ι : Type} [Fintype ι] {Q : ι → E → ℝ}, B m ι Q → Law Q) :
    Law P := by
  induction h with
  | empty => exact empty_law
  | cons hq _ ih => exact (hb _ hq).independent ih

omit [Nonempty n] in
theorem Surface.test (h : Surface V f A) (hp : tests V f M Ω P) : Law P := by
  obtain ⟨_,hh,ht,rfl⟩ := hp
  exact h.outcome_law hh ht

omit [Nonempty n] in
theorem Surface.fixed (h : Surface V f A) (hp : Run (tests V f) l P) : Law P :=
  hp.law (fun _ => h.test)

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
