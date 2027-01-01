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

public import Papers.quantum_learning_and_measurement.StopBridgeBits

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

theorem budget_nonneg (cap : ℕ) (hQ : 0 ≤ Q) : 0 ≤ budget cap Q :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg hQ (bits_nonneg _))

theorem total_eq (cap L : ℕ) (Q : ℝ) :
    total cap L Q = min (budget cap Q) (((L-1:ℕ):ℝ)*cap) := by
  rw [total,budget,mul_min_of_nonneg _ _ (Nat.cast_nonneg _),min_comm,
    mul_comm _ (cap:ℝ)]

theorem total_nonneg (cap L : ℕ) (hQ : 0 ≤ Q) : 0 ≤ total cap L Q := by
  rw [total_eq]
  exact le_min (budget_nonneg _ hQ) (by positivity)

theorem one (hk : 0 < cap) (hb : levels d b ≤ cap) :
    (levels d b:ℝ) ≤ budget cap (bits b) := by
  rw [budget,← mul_div_assoc,le_div_iff₀ (bits_pos (by omega))]
  exact estimate hb

theorem charge {m : X → ℕ} (hk : 0 < cap) (hb : ∀ x, levels d (m x) ≤ cap)
    (hm : ∑ x, bits (m x) ≤ Q) :
    ∑ x, (levels d (m x):ℝ) ≤ budget cap Q := by
  refine (sum_le_sum (s:=univ) fun x _ => one hk (hb x)).trans ?_
  simp only [budget,← Finset.mul_sum,← Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (bits_nonneg _))
    (Nat.cast_nonneg _)

theorem cap_sum {m : X → ℕ} (hk : 0 < cap) (hb : ∀ x, levels d (m x) ≤ cap)
    (hm : ∑ x, bits (m x) ≤ Q) (hl : Fintype.card X ≤ L - 1) :
    ∑ x, (levels d (m x):ℝ) ≤ total cap L Q := by
  rw [total_eq]
  refine le_min (charge hk hb hm) ?_
  refine (sum_le_sum (s:=univ) fun x _ => Nat.cast_le (α:=ℝ) |>.mpr (hb x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)

theorem memory {m : X → ℕ} (hk : 0 < levels d b) (hb : ∀ x, m x ≤ b)
    (hm : ∑ x, bits (m x) ≤ Q) (hl : Fintype.card X ≤ L - 1) :
    ∑ x, (levels d (m x):ℝ) ≤ total (levels d b) L Q :=
  cap_sum hk (fun x => min_le_min (Nat.sub_le_sub_right (hb x) _) le_rfl) hm hl

end Bits
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
