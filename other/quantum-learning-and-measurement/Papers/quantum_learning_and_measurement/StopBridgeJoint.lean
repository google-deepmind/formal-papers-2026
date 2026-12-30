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

public import Papers.quantum_learning_and_measurement.StopBridgePaths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Declared
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (σ : I → Segment E)

/-- `terminal` is given by `⟨0,(s.fixed a).positive⟩`. -/
def terminal (s : Segment E) (a : ℕ → Gate E) : Fin (s.fixed a).count :=
  ⟨0,(s.fixed a).positive⟩

theorem sum_at (s : Segment E) (a : ℕ → Gate E) (f : Fin (s.fixed a).count → ℝ) :
    ∑ i, f i = f (terminal s a) := Fin.sum_univ_one f

/-- A joint test on independently assigned slots for one specified menu
selection. The unique declared endpoint has index zero. -/
inductive Joint (i : I) : (α : Type) → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → Prop
  | run {a : ℕ → Gate E} (ha : (σ i).Permitted a)
      {A : Fin ((σ i).fixed a).count → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
      {C : ∀ j, Operation (((σ i).fixed a).rows j) (A j)}
      (hc : Prefix ((σ i).fixed a).grid ((σ i).fixed a).slice C) :
      Joint i (A (terminal (σ i) a)) (((σ i).fixed a).output C (terminal (σ i) a))

theorem joint_bound (v : E) : Bounded (Joint σ) v (price σ v) := by
  intro i α _ _ Y h
  cases h with
  | @run a ha A _ _ C hc =>
    let b := (σ i).fixed a
    let j : Fin b.count := (0 : Fin 1)
    refine ⟨b.output_regular C v j,fun t => ?_,?_⟩
    · have ht := b.output_normalized hc v t
      rw [sum_at] at ht
      exact ht
    · have hh := b.quantum_step hc v (fun _ => .done)
      rw [sum_at, sum_at] at hh
      have hu := (σ i).value_le ha .done v
      have hr := hh.trans hu
      simp only [Layout.value,mul_zero,add_zero] at hr
      exact hr

/-- `Includes` is given by `∀ (i : I) {α : Type} [Fintype α] [DecidableEq α] {Y : E → Mat α},
Joint σ i α Y → B i α Y`. -/
def Includes (B : Blocks I E) :=
  ∀ (i : I) {α : Type} [Fintype α] [DecidableEq α] {Y : E → Mat α},
    Joint σ i α Y → B i α Y

variable {σ} {B : Blocks I E}
  {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {X : E → Mat α} {P : Ω → E → ℝ} {S : Set (List I)} {T : Layout E} {l : List I}

theorem from_archive (hb : Includes σ B) (h : Archive Ω T X P) (ht : Fits σ l T) (hl : l ∈ S) :
    Protocol B Ω S X P := by
  induction h generalizing l S with
  | measure X hh =>
    cases ht
    exact .measure X hl hh
  | process hc _ ih =>
    exact .process hc fun i => ih i ht hl
  | @step α _ _ b A f d C child X P hc _ ih =>
    cases ht with
    | @cons l T i a ha ht =>
      have he : marginal P = P (0 : Fin 1) := by
        ext y x
        change (∑ k : Fin 1, P k y x) = _
        erw [Fin.sum_univ_one]
      rw [he]
      let : ∀ j : Fin ((σ i).fixed a).count, Fintype (A j) := f
      let : ∀ j : Fin ((σ i).fixed a).count, DecidableEq (A j) := d
      exact .step i (hb i (.run ha hc)) (ih (terminal (σ i) a) ht hl)

end Declared
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
