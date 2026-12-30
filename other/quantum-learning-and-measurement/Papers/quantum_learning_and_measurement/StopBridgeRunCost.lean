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

public import Papers.quantum_learning_and_measurement.StopBridgeRun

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
namespace Run
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

theorem Valid.target (h : Valid L) : Law L.target :=
  h.law _ (unitary_channel _ (by simp))

theorem Valid.nonempty (h : Valid L) : Nonempty Y := by
  by_contra! he
  have ht := h.target.total
  simp at ht

theorem Valid.cost_nonneg (h : Valid L) : 0 ≤ L.cost :=
  sum_nonneg fun y _ => mul_nonneg (h.target.pos y) (Nat.cast_nonneg _)

theorem Valid.cost_eq (h : Valid L) : L.cost = calls (L.amplitude 1) L.length := by
  rw [cost,toll,h.pure]
  rfl

theorem Valid.cost_le (h : Valid L) (hn : ∀ y, L.length y ≤ n) : L.cost ≤ n := by
  calc
    _ ≤ ∑ y, L.target y * n := sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hn y)) (h.target.pos y))
    _ = _ := by rw [← Finset.sum_mul,h.target.total,one_mul]

theorem cost_add (L : Run D Y) (hg : ∀ y, Valid (G y)) :
    (thenDo L G).cost = L.cost + ∑ y, L.target y * (G y).cost := by
  change (∑ u, (thenDo L G).target u * ((thenDo L G).length u:ℝ)) = _
  rw [Fintype.sum_sigma]
  unfold cost toll
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  change (∑ i, L.target y * (G y).target i * (↑(L.length y + (G y).length i) : ℝ)) = _
  simp only [Nat.cast_add,mul_add,sum_add_distrib,mul_assoc,← Finset.mul_sum,
    ← Finset.sum_mul,(hg y).target.total,one_mul]
  rfl

omit [Fintype Y] in
theorem length_first (hg : ∀ y, Valid (G y)) (hn : ∀ u, (thenDo L G).length u ≤ n) :
    ∀ y, L.length y ≤ n := by
  intro y
  obtain ⟨i⟩ := (hg y).nonempty
  exact (Nat.le_add_right _ _).trans (hn ⟨y,i⟩)

omit [Fintype Y] [∀ y, Fintype (Z y)] [Fintype D] [DecidableEq D] in
theorem length_next (hn : ∀ u, (thenDo L G).length u ≤ n) (y : Y) :
    ∀ i, (G y).length i ≤ n :=
  fun i => (Nat.le_add_left _ _).trans (hn ⟨y,i⟩)

end Run
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
