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

public import Papers.quantum_learning_and_measurement.StopBridgeBitSum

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

/-- `cuts` is given by `⌊min (((L-1:ℕ):ℝ)) (Q / bits (cap+1))⌋₊`. -/
def cuts (cap L : ℕ) (Q : ℝ) := ⌊min (((L-1:ℕ):ℝ)) (Q / bits (cap+1))⌋₊

/-- `spent` is given by `(cap:ℝ) * cuts cap L Q`. -/
def spent (cap L : ℕ) (Q : ℝ) := (cap:ℝ) * cuts cap L Q

theorem cuts_le (cap L : ℕ) (hQ : 0 ≤ Q) :
    (cuts cap L Q:ℝ) ≤ min (((L-1:ℕ):ℝ)) (Q / bits (cap+1)) :=
  Nat.floor_le (le_min (Nat.cast_nonneg _) (div_nonneg hQ (bits_nonneg _)))

theorem count (cap L : ℕ) (hQ : 0 ≤ Q) : cuts cap L Q ≤ L-1 :=
  Nat.cast_le (α:=ℝ) |>.mp ((cuts_le cap L hQ).trans (min_le_left _ _))

theorem affordable (hk : 0 < cap) (L : ℕ) (hQ : 0 ≤ Q) :
    (cuts cap L Q:ℝ) * bits (cap+1) ≤ Q :=
  (le_div_iff₀ (bits_pos (by omega))).mp ((cuts_le cap L hQ).trans (min_le_right _ _))

theorem rounded (cap L : ℕ) (hQ : 0 ≤ Q) :
    spent cap L Q ≤ total cap L Q ∧ total cap L Q ≤ spent cap L Q + cap := by
  refine ⟨mul_le_mul_of_nonneg_left (cuts_le cap L hQ) (Nat.cast_nonneg _),?_⟩
  unfold spent total cuts
  have hh := Nat.lt_floor_add_one (min (((L-1:ℕ):ℝ)) (Q / bits (cap+1)))
  have he := mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α:=ℝ) cap)
  rwa [mul_add,mul_one] at he

theorem fixed_register (hk : 0 < cap) (hd : cap ≤ d) (hb : cap + 1 ≤ b) (L : ℕ) (hQ : 0 ≤ Q) :
    ∃ B : Fin (cuts cap L Q) → ℕ, (∀ j, B j = cap+1 ∧ B j ≤ b) ∧
      (∑ j, bits (B j) ≤ Q) ∧ cuts cap L Q ≤ L-1 ∧
      total cap L Q ≤ (∑ j, (levels d (B j):ℝ)) + d := by
  refine ⟨fun _ => cap+1,fun _ => ⟨rfl,hb⟩,?_,count _ _ hQ,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using affordable hk L hQ
  · simp only [levels,Nat.add_sub_cancel,min_eq_left hd,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_comm]
    exact (rounded cap L hQ).2.trans (add_le_add le_rfl (Nat.cast_le.mpr hd))

end Bits
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
