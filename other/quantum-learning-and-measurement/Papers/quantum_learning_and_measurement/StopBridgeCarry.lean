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

public import Papers.quantum_learning_and_measurement.StopBridgeHeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

namespace Carry
variable {i j : ℕ}


/-- `u` is given by `Real.cos (s.grid.width i * x / 2)`. -/
def u (s : Schedule) (x : ℝ) (i : ℕ) := Real.cos (s.grid.width i * x / 2)
/-- `z` is given by `Real.sin (s.grid.width i * x / 2)`. -/
def z (s : Schedule) (x : ℝ) (i : ℕ) := Real.sin (s.grid.width i * x / 2)

/-- `pairAt` is given by `pairAt s x i (u s x i * v.1 - z s x i * v.2 * s.grid.height i, u s x i *
v.2 + z s x i * r s i * v.1)`. -/
def pairAt (s : Schedule) (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | i+1 =>
    let v := pairAt s x i
    (u s x i * v.1 - z s x i * v.2 * s.grid.height i,
      u s x i * v.2 + z s x i * r s i * v.1)

/-- `A` is given by `(pairAt s x i).1`. -/
def A (s : Schedule) (x : ℝ) (i : ℕ) := (pairAt s x i).1
/-- `Y` is given by `(pairAt s x i).2`. -/
def Y (s : Schedule) (x : ℝ) (i : ℕ) := (pairAt s x i).2

theorem A_start (s : Schedule) (x : ℝ) : A s x 0 = 1 := rfl
theorem Y_start (s : Schedule) (x : ℝ) : Y s x 0 = 0 := rfl

theorem A_succ (s : Schedule) (x : ℝ) (i : ℕ) :
    A s x (i+1) = u s x i * A s x i - z s x i * Y s x i * s.grid.height i := rfl

theorem Y_succ (s : Schedule) (x : ℝ) (i : ℕ) :
    Y s x (i+1) = u s x i * Y s x i + z s x i * r s i * A s x i := rfl

open Rotation

theorem horizontal (hi : i < s.R) (x : ℝ) :
    cx (s.grid.width i * x) (r s i * A s x i) (Y s x i) = r s i * A s x (i+1) := by
  have hp := s.grid.height_pos hi
  rw [cx,A_succ,r,u,z]
  field_simp

theorem vertical (s : Schedule) (x : ℝ) (i : ℕ) :
    cy (s.grid.width i * x) (r s i * A s x i) (Y s x i) = Y s x (i+1) := by
  rw [cy,Y_succ,u,z,mul_assoc _ (r s i)]

theorem stretch_eq (hi : i < s.R) :
    ((s.grid.b (i+1) - s.grid.b i : ℕ) : ℝ) = s.grid.width i :=
  Nat.cast_sub (s.grid.step _ hi).le

theorem rescale (hi : i < terminal s) :
    Block.transmit (tail s.R s.q) i * r s i = r s (i+1) := by
  have hk := hi.trans (t_lt s)
  rw [Block.transmit,Real.sqrt_div (s.law.tail_nonneg _),sqrt_tail hk,sqrt_tail
    (show i+1 < s.R from lt_of_le_of_lt hi (t_lt s))]
  exact div_mul_cancel₀ _ (r_pos hk).ne'

theorem exit_weight (hi : i < terminal s) :
    (Block.reflect (tail s.R s.q) i * r s i)^2 = s.q i := by
  have hk := hi.trans (t_lt s)
  obtain ⟨_,hu⟩ := StopFilter.ratio_mem (last s) hi.le
  rw [mul_pow,Block.reflect,Real.sq_sqrt (sub_nonneg.mpr hu),r_sq hk,sub_mul,one_mul,
    div_mul_cancel₀ _ ((last s).reached hi.le).ne',tail_diff _ hk]

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
