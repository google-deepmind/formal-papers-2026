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

public import Papers.quantum_learning_and_measurement.StopBridgeCarry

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


/-- Abbreviation for `Repeat.block s.grid s.law.pos`. -/
abbrev block (s : Schedule) := Repeat.block s.grid s.law.pos
/-- Abbreviation for `controls s.grid s.law.pos`. -/
abbrev arms (s : Schedule) := controls s.grid s.law.pos
/-- Abbreviation for `inputs s.grid s.law.pos x`. -/
abbrev feed (s : Schedule) (x : ℝ) := inputs s.grid s.law.pos x

/-- `live` is given by `(block s).live (arms s) (tail s.R s.q) i`. -/
def live (s : Schedule) (i : ℕ) := (block s).live (arms s) (tail s.R s.q) i
/-- `sent` is given by `(block s).sent (arms s) (tail s.R s.q) i`. -/
def sent (s : Schedule) (i : ℕ) := (block s).sent (arms s) (tail s.R s.q) i

theorem pass (hi : i < s.R) (x : ℝ)
    (h : live s i (feed s x) = ray (r s i * A s x i) (Y s x i)) :
    sent s i (feed s x) = ray (r s i * A s x (i+1)) (Y s x (i+1)) := by
  have ht := stretch (F := live s i) (θ := x) h i
  rw [stretch_eq hi,horizontal hi,vertical] at ht
  exact ht

theorem arrival (hi : i < s.R) (x : ℝ) :
    live s i (feed s x) = ray (r s i * A s x i) (Y s x i) := by
  induction i with
  | zero =>
    rw [A_start,Y_start,r_start,one_mul,ray_seed]
    rfl
  | succ i ih =>
    have hk : i < s.R := Nat.lt_of_succ_lt hi
    have he := pass hk x (ih hk)
    have hh : i < terminal s := by rw [terminal]; omega
    change Qubit.filter (Qubit.keep (Block.transmit (tail s.R s.q) i))
      (sent s i (feed s x)) = _
    rw [he,continue_ray,← mul_assoc,rescale hh]

theorem before_exit (hi : i < s.R) (x : ℝ) :
    sent s i (feed s x) = ray (r s i * A s x (i+1)) (Y s x (i+1)) :=
  pass hi x (arrival hi x)

theorem early (hi : i < terminal s) (x : ℝ) :
    emitted s.grid s.law.pos s.q (terminal s) i x =
      ray (Block.reflect (tail s.R s.q) i * r s i * A s x (i+1)) 0 := by
  rw [emitted,Block.emit,ite_eq_left hi]
  change Qubit.filter _ (sent s i (feed s x)) = _
  rw [before_exit (hi.trans (t_lt s)),stop_ray,← mul_assoc]

theorem final (s : Schedule) (x : ℝ) :
    emitted s.grid s.law.pos s.q (terminal s) (terminal s) x =
      ray (tip s * A s x s.R) (Y s x s.R) := by
  rw [emitted,Block.emit,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  change sent s (terminal s) (feed s x) = _
  rw [before_exit (t_lt s),t_end]
  rfl

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
