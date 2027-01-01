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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabMatch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-bit distance using finite physical schedules only
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
open Mesh
variable {T δ : ℝ} {n m : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {q p : ℕ}

/-- Fields of `Bit` for one-bit distance using finite physical schedules only: `setting`,
`quadrature`. -/
structure Bit (T : ℝ) where
  /-- `Bit.setting` has type `Lab 0 T`. -/
  setting : Lab 0 T
  /-- `Bit.quadrature` has type `Bool`. -/
  quadrature : Bool

/-- `Bit.read` is given by `S.setting.bit S.quadrature M`. -/
def Bit.read (S : Bit T) (M : Bath E a) := S.setting.bit S.quadrature M

theorem Bit.bounds (S : Bit T) (M : Bath E a) : S.read M ∈ Set.Icc (0:ℝ) 1 :=
  S.setting.bit_bounds _ M

/-- `readings` is given by `insert (0 : ℝ) (Set.range fun S : Bit T => |S.read M - S.read N|)`. -/
def readings (T : ℝ) (M : Bath E a) (N : Bath F a) :=
  insert (0 : ℝ) (Set.range fun S : Bit T => |S.read M - S.read N|)

/-- `oneBit` is given by `sSup (readings T M N)`. -/
def oneBit (T : ℝ) (M : Bath E a) (N : Bath F a) := sSup (readings T M N)

theorem reading_le {y : ℝ} (hy : y ∈ readings T M N) : y ≤ 1 := by
  rcases hy with rfl | ⟨S,rfl⟩
  · exact zero_le_one
  obtain ⟨hm,hm'⟩ := S.bounds M
  obtain ⟨hn,hn'⟩ := S.bounds N
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem oneBit_nonneg (T : ℝ) (M : Bath E a) (N : Bath F a) : 0 ≤ oneBit T M N :=
  le_csSup ⟨1, fun _ h => reading_le h⟩ (Set.mem_insert _ _)

theorem oneBit_le (hδ : 0 ≤ δ) (h : ∀ S : Bit T, |S.read M - S.read N| ≤ δ) :
    oneBit T M N ≤ δ := by
  refine csSup_le ⟨_, Set.mem_insert _ _⟩ ?_
  rintro y (rfl | ⟨S,rfl⟩)
  · exact hδ
  exact h S

theorem oneBit_le_one (T : ℝ) (M : Bath E a) (N : Bath F a) : oneBit T M N ≤ 1 :=
  csSup_le ⟨_, Set.mem_insert _ _⟩ fun _ h => reading_le h

theorem Bit.advantage (S : Bit T) (M : Bath E a) (N : Bath F a) :
    |S.read M - S.read N| ≤ oneBit T M N :=
  le_csSup ⟨1, fun _ h => reading_le h⟩ (Or.inr ⟨S,rfl⟩)

theorem finite_dominates (ha : 0 ≤ a) (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    Probe.distance hT M N ≤ oneBit T M N := by
  refine distance_le hT (oneBit_nonneg _ _ _) ?_
  intro P
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,hL⟩ := finite_experiment P hT ha hε
  have ha := bit_approximation P hT hL M
  have hb := bit_approximation P hT hL N
  have hc : |L.bit P.imag M - L.bit P.imag N| ≤ oneBit T M N :=
    Bit.advantage ⟨L,P.imag⟩ _ _
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

theorem finite_tests (ha : 0 ≤ a) (hT : 0 < T) (hd : oneBit T M N ≤ δ) :
    AllTests T δ M N := all_tests ha hT ((finite_dominates ha hT M N).trans hd)


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
