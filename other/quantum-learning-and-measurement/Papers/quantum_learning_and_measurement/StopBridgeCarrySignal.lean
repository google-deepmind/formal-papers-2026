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

public import Papers.quantum_learning_and_measurement.StopBridgeCarryWire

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


theorem gate_wrap (x : ℝ) : Repeat.gate.U (wrap x) = Repeat.gate.U x := by
  rw [wrap,Real.Angle.toReal_coe,toIocMod]
  exact (gate_periodic.zsmul _).sub_eq x

/-- `pulse` is given by `Classical.choose (filters s.grid (last s) a)`. -/
def pulse (s : Schedule) (a : ℝ) := Classical.choose (filters s.grid (last s) a)

theorem emitted_wrap (s : Schedule) (x : ℝ) (i : ℕ) :
    emitted s.grid s.law.pos s.q (terminal s) i (wrap x) =
      emitted s.grid s.law.pos s.q (terminal s) i x := by
  unfold emitted inputs
  rw [gate_wrap]

theorem action (s : Schedule) (a θ : ℝ) (i : Fin s.R) :
    (pulse s a).out i θ = emitted s.grid s.law.pos s.q (terminal s) i (wrap (θ-a)) :=
  (Classical.choose_spec (filters s.grid (last s) a) i θ).trans (emitted_wrap _ _ _).symm

/-- Abbreviation for `Fin s.R × Bool`. -/
abbrev Record (s : Schedule) := Fin s.R × Bool

/-- `distribution` is given by `(pulse s a).signal z.1 z.2 θ`. -/
def distribution (s : Schedule) (a θ : ℝ) (z : Record s) := (pulse s a).signal z.1 z.2 θ

/-- `endings` is given by `∑ b, distribution s a θ (i,b)`. -/
def endings (s : Schedule) (a θ : ℝ) (i : Fin s.R) := ∑ b, distribution s a θ (i,b)

/-- `Z` is given by `if v.1.val = terminal s then StopFilter.sign v.2 else 0`. -/
def Z (s : Schedule) (v : Record s) :=
  if v.1.val = terminal s then StopFilter.sign v.2 else 0

theorem mass (s : Schedule) (a θ : ℝ) : Distribution (distribution s a θ) := by
  refine ⟨fun _ => Pulse.nonneg _ _ _ _,?_⟩
  rw [Fintype.sum_prod_type]
  exact Pulse.total _ _

theorem ending_mass (s : Schedule) (a θ : ℝ) : Mass (endings s a θ) :=
  ⟨fun _ => sum_nonneg fun _ _ => (mass s a θ).nonneg _,
    (Fintype.sum_prod_type _).symm.trans (mass s a θ).mass⟩

theorem ending_early (a θ : ℝ) (i : Fin s.R) (hi : i.val < terminal s) :
    endings s a θ i = s.q i * A s (wrap (θ-a)) (i.val+1) ^ 2 := by
  change ∑ b, (pulse s a).signal i b θ = _
  rw [Pulse.sum,action,early hi,ray_trace,mul_pow,exit_weight hi,zero_pow (by decide : 2 ≠ 0),
    add_zero]

/-- `finalIndex` is given by `⟨terminal s,t_lt s⟩`. -/
def finalIndex (s : Schedule) : Fin s.R := ⟨terminal s,t_lt s⟩

theorem ending_last (s : Schedule) (a θ : ℝ) :
    endings s a θ (finalIndex s) =
      (tip s * A s (wrap (θ-a)) s.R)^2 + Y s (wrap (θ-a)) s.R ^ 2 := by
  change ∑ b, (pulse s a).signal (finalIndex s) b θ = _
  rw [Pulse.sum,action,show (finalIndex s).val = terminal s from rfl,final,ray_trace]

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
