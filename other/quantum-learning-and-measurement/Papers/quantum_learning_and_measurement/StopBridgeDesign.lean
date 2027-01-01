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

public import Papers.quantum_learning_and_measurement.StopBridgeWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attainable gradient sets for finite stopping trees

The recursive set retains one conditional report per block and uses a
unit Euclidean budget for the coefficients. All child choices are made
by observed duration. An experiment in this class has a concrete law
and needs no retained archive other than those classical records.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open StopTail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Layout E} {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}

/-- Qubit Tree in attainable gradient sets for finite stopping trees. -/
inductive QubitTree :
    Layout E → {Ω : Type} → [Fintype Ω] → (Ω → E → ℝ) → Prop
  | done : QubitTree (.done : Layout E) (fun _ : Unit => fun _ => 1)
  | next {b : Block E} (u : b.Controls) {q : ℕ → ℝ} {t : ℕ}
      (ht : StopFilter.Last b.count q t) {child : Fin b.count → Layout E}
      {Ω : Fin b.count → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → E → ℝ}
      (hn : ∀ i, QubitTree (child i) (P i)) :
      QubitTree (.node b child) (b.combine u q t P)

theorem QubitTree.starts (h : QubitTree T P) : Starts T P := by
  induction h with
  | done => exact Starts.initial
  | next u ht _ ih => exact Block.continue_physical _ u ht ih

theorem QubitTree.physical (h : QubitTree T P) : Physical T P := h.starts.physical

variable [FiniteDimensional ℝ E] {G : E →L[ℝ] ℝ}

/-- Design in attainable gradient sets for finite stopping trees. -/
inductive Design : Layout E → (E →L[ℝ] ℝ) → Prop
  | done : Design (.done : Layout E) 0
  | node {b : Block E} {child : Fin b.count → Layout E}
      (u : b.Controls) {q : ℕ → ℝ} (hq : IsLaw b.count q)
      (r : ℝ) (c : Fin b.count → ℝ) (hw : r^2 + ∑ i, c i ^ 2 ≤ 1)
      {G : Fin b.count → E →L[ℝ] ℝ} (hn : ∀ i, Design (child i) (G i)) :
      Design (.node b child) (b.combineGain u q r c G)

theorem Design.realized (h : Design T G) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
      QubitTree T P ∧ Moments P Y G := by
  induction h with
  | done =>
    refine ⟨Unit,inferInstance,_,fun _ => 0,.done,?_⟩
    constructor
    · simp
    · simp [second]
    · intro v; simp
  | @node b child u q hq r c hw G _ ih =>
    choose Ω f P Y ht hm using ih
    obtain ⟨t,hl⟩ := StopFilter.exists_last hq
    exact ⟨Block.Labels Ω,inferInstance,_,_,.next u hl ht,
      Block.weighted u hl (fun i => (ht i).starts) hm r c hw⟩

theorem Design.bound (h : Design T G) (v : E) : (G v) ^ 2 ≤ T.value v := by
  obtain ⟨_,_,_,_,hp,hm⟩ := h.realized
  exact (hm.score hp.starts v).trans (hp.physical.upper v).2.2

theorem Design.upper (h : Design T G) (v : E) : |G v| ≤ √(T.value v) := by
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h.bound v)

theorem Design.zero (T : Layout E) : Design T 0 := by
  induction T with
  | done => exact .done
  | node b child ih =>
    obtain ⟨u,_⟩ := b.extreme_controls 0
    have h := Design.node (b := b) (child := child) u (Layout.chosen b child 0) 0
      (fun _ => 0) (by simp) ih
    simpa [Block.combineGain] using h

theorem Design.negate (h : Design T G) : Design T (-G) := by
  cases h with
  | done => rw [neg_zero]; exact .done
  | @node b child u q hq r c hw G hn =>
    have hh := Design.node (b := b) (child := child) u hq (-r) (fun i => -c i)
      (by simpa only [neg_sq] using hw) hn
    have he : b.combineGain u q (-r) (fun i => -c i) G = -(b.combineGain u q r c G) := by
      ext v
      simp [Block.combineGain_apply]
      ring
    rw [he] at hh
    exact hh


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
