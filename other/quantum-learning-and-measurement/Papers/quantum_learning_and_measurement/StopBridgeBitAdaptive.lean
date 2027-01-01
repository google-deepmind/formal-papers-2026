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

public import Papers.quantum_learning_and_measurement.StopBridgeBitTree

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
variable {A' : Mat (D × D) → Prop} {p : ℝ}
namespace Bits
variable {b d L j : ℕ} {Q : ℝ}

/-- Policy in the companion construction. -/
inductive Policy (D : Type) [Fintype D] [DecidableEq D] (cap L : ℕ) (Q : ℝ) :
    {Y : Type} → [Fintype Y] → Run D Y → Prop
  | start {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {F : Flow D B Y} {a : Col B} (hf : Paid D cap true Q F)
      (hl : ∀ y, F.length y ≤ L) (ha : weight a = 1) :
      Policy D cap L Q (Run.start F a)
  | join {Y : Type} [Fintype Y] {Z : Y → Type} [∀ y, Fintype (Z y)]
      {U : Run D Y} {G : ∀ y, Run D (Z y)} (h : Policy D cap L Q U)
      (hg : ∀ y, Policy D cap L Q (G y)) :
      Policy D cap L Q (U.thenDo G)

variable {U : Run D Y} (h : Policy D cap L Q U)
include h

theorem Policy.adaptive (hk : 0 < cap) : Adaptive D cap (total cap L Q) U := by
  induction h with
  | start hf hl ha => exact .start (hf.bounded hk hl) ha
  | join _ _ ih ig => exact .join ih ig

theorem Policy.charge (hk : 0 < cap) (hs : Standard A' ε)
    (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) (hr : reliable (accept U.target T) η)
    (hc : Responds U T A' η) :
    Resources.cost (dim D) (total cap L Q) ε * log (1/η) ≤ 6 * Resources.constant * U.cost :=
  (h.adaptive hk).confidence hs ht hr hc

theorem Policy.cost_bound (hk : 0 < cap) (hd : cap ≤ Fintype.card D) (hQ : 0 ≤ Q)
    (hs : Standard A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hr : reliable (accept U.target T) η) (hc : Responds U T A' η) :
    Resources.cost (dim D) (spent cap L Q) ε * log (1/η) ≤ 12 * Resources.constant * U.cost := by
  have hm := within_two (hk.trans_le hd) hs.range hd L hQ
  have h0 : 0 ≤ log (1/η) := log_nonneg ((one_le_div hr.interior.1).mpr hr.interior.2.le)
  have hh := h.charge hk hs ht hr hc
  refine (mul_le_mul_of_nonneg_right hm h0).trans ?_
  unfold dim at *
  linarith only [hh]

end Bits
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
