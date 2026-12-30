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

public import Papers.quantum_learning_and_measurement.StopBridgeRunWedge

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

theorem directed {P Q : Y → ℝ} (hp : Law P) (hq : Law Q)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) (h : 1 / 3 ≤ accept P T - accept Q T) :
    1/36 ≤ defect P Q := by
  have hd : 0 ≤ defect P Q := sum_nonneg fun _ _ => sq_nonneg _
  have hh := h.trans (advantage hp hq ht)
  nlinarith [sq_sqrt hd]

namespace Adaptive

variable (h : Adaptive D cap S L)
include h

theorem controlled [Nonempty D] (hv : TwoDesign q v) (hz : ‖z‖ = 1) :
    L.Controlled q v z S := by
  induction h with
  | start hf ha => exact fun _ _ ha' hb => Run.defect_start hf ha hv hz ha' hb
  | join hl hg ih ig =>
    exact ih.thenDo ig hl.valid (fun y => (hg y).valid) hv.unit hz

theorem fixed_average [Nonempty D] (hv : TwoDesign q v) (hz : ‖z‖ = 1)
    (hs : ‖z - 1‖ = 2 * ε) :
    ∑ x, q x * defect L.target (L.alternative v z x) ≤
      12 * exp 1 * (ε^2 * L.cost / dim D) * (1+S/dim D) := by
  refine (h.controlled hv hz).bound.trans_eq ?_
  rw [blockRate,hs]
  ring

theorem fixed_price (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ V, qualifies ε V → 1 / 3 ≤ accept L.target T - accept (L.output (choiOp V)) T) :
    1/36 ≤ 12 * exp 1 * (ε^2 * L.cost / dim D) * (1+S/dim D) := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m,q,v,hv⟩ := Finite.design_exists hd
  obtain ⟨z,hz,hs⟩ := Short.boundary he he'
  refine le_trans ?_ (h.fixed_average hv hz hs)
  calc
    (1:ℝ)/36 = ∑ x, q x * (1/36) := by rw [← Finset.sum_mul,hv.total,one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (directed h.valid.target (h.valid.alternative hv.unit hz x) ht
        (ha _ (turn_qualifies hd (hv.unit x) hz hs.ge))) (hv.nonneg x)

end Adaptive
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
