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

public import Papers.quantum_learning_and_measurement.StopBridgeRunChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Adaptive

variable (h : Adaptive D cap S L)
include h

theorem entropy [Nonempty D] (hv : TwoDesign q v) (ha : 0 < α) :
    L.entropy q v α ≤ ENNReal.ofReal (rate D S α * L.cost) := by
  induction h with
  | start hf _ => exact hf.finite_block hv ha _
  | join hl hg ih ig =>
    exact Run.entropy_add hl.valid (fun y => (hg y).valid) hv.unit
      (rate_nonneg _ hl.nonneg _) ih ig

theorem fullKL [Nonempty D] (hv : TwoDesign q v) (ha : 0 < α) :
    (∑ x, ENNReal.ofReal (q x) * ∫⁻ t in Set.Icc (3:ℝ) 4,
      divergence L.target (L.output (choiOp (turn (v x) (circle (α*t)))))) ≤
      ENNReal.ofReal (5400 * exp 1 * α^2 * (L.cost / dim D) * (1 + S/dim D)) :=
  (h.entropy hv ha).trans_eq (congrArg ENNReal.ofReal (by rw [rate_eq];ring))

omit h in
theorem lower (hv : TwoDesign q v) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1 / 2)
    {m : ℝ≥0∞} (hl : ∀ V, qualifies ε V → m ≤ divergence L.target (L.output (choiOp V))) :
    m ≤ L.entropy q v ε := by
  apply averaged.lower ⟨hv.nonneg,hv.total⟩
  intro x t ht
  exact hl _ (turn_qualifies hd (hv.unit x) (circle_norm _) (Average.phase_arc he he' ht))

theorem entropy_price (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1 / 2)
    (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ divergence L.target (L.output (choiOp V))) :
    k ≤ rate D S ε * L.cost := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m,q,v,hv⟩ := Finite.design_exists hd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rate_nonneg D h.nonneg _)
      h.valid.cost_nonneg)).mp
    ((lower hv hd he he' hl).trans (h.entropy hv he))

theorem decision (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1 / 2)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) (hr : η ∈ Set.Ioo (0 : ℝ) 1)
    (ha : η ≤ accept L.target T)
    (hf : ∀ V, qualifies ε V → accept (L.output (choiOp V)) T ≤ η) :
    binary (accept L.target T) η ≤ rate D S ε * L.cost := by
  apply h.entropy_price hd he he'
  intro V hv
  exact decision_lower h.valid.target (h.valid.law _ (unitary_channel V hv.1)) ht hr (hf V hv) ha

end Adaptive
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
