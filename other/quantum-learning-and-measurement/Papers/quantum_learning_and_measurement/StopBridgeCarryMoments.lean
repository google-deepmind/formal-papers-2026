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

public import Papers.quantum_learning_and_measurement.StopBridgeCarrySignal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory Matrix Phase
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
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

open Rotation


theorem only_last (s : Schedule) (a θ : ℝ) {g : ℝ → ℝ} (hg : g 0 = 0) :
    avg (distribution s a θ) (fun w => g (Z s w)) =
      ∑ b, g (StopFilter.sign b) * distribution s a θ (finalIndex s,b) := by
  rw [avg,Fintype.sum_prod_type,sum_eq_single (finalIndex s)]
  · simp only [Z,show (finalIndex s).val = terminal s from rfl,ite_true]
  · intro i _ hi
    have hh : i.val ≠ terminal s := fun he => hi (Fin.ext he)
    simp only [Z,ite_eq_right hh,hg,zero_mul,sum_const_zero]
  exact fun h => (h (mem_univ _)).elim

theorem first (s : Schedule) (a θ : ℝ) :
    avg (distribution s a θ) (Z s) =
      2 * tip s * A s (wrap (θ-a)) s.R * Y s (wrap (θ-a)) s.R := by
  rw [only_last s a θ (g := fun x => x) rfl]
  simp only [distribution,Pulse.signal,action,show (finalIndex s).val = terminal s from rfl,
    final,sign_ray,Fintype.sum_bool,StopFilter.sign,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem second (s : Schedule) (a θ : ℝ) :
    avg (distribution s a θ) (fun w => Z s w ^ 2) = endings s a θ (finalIndex s) := by
  rw [only_last s a θ (g := fun x => x^2) (by norm_num),endings]
  exact sum_congr rfl fun b _ => by cases b <;> simp [StopFilter.sign]

theorem second_formula (s : Schedule) (a θ : ℝ) :
    avg (distribution s a θ) (fun w => Z s w ^ 2) =
      s.q (terminal s) * A s (wrap (θ-a)) s.R ^ 2 + Y s (wrap (θ-a)) s.R ^ 2 := by
  rw [second,ending_last,mul_pow,tip_sq]

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
