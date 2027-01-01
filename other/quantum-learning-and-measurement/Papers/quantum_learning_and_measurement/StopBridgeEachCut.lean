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

public import Papers.quantum_learning_and_measurement.StopBridgeWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

/-- `active` is given by `min p (Fintype.card n ^ 2 - 1)`. -/
def active (n : Type) [Fintype n] (p : ℕ) := min p (Fintype.card n ^ 2 - 1)
/-- `indices` is given by `Fin.castLEEmb (min_le_left _ _)`. -/
def indices (n : Type) [Fintype n] (p : ℕ) : Fin (active n p) ↪ Fin p :=
  Fin.castLEEmb (min_le_left _ _)

/-- `levels` is given by `Fintype.card a * min (p+1) (Fintype.card n ^ 2)`. -/
def levels (a n : Type) [Fintype a] [Fintype n] (p : ℕ) :=
  Fintype.card a * min (p+1) (Fintype.card n ^ 2)

/-- Exact memory obstruction, simultaneously over every classically
conditioned circuit and every surviving path, in all positive dimensions. -/
theorem witness (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    ∃ (C : Mat n) (H : Fin (active n p) → Mat n),
      Suitable C H ∧
      (∀ θ, (sensor (indices n p) H θ)ᴴ * sensor (indices n p) H θ = 1) ∧
      (∃ (ω : Type) (_ : Fintype ω) (K : Paths n a (a × n × n) ω m),
        Runs n (a × n × n) (Fintype.card (a × n × n)) K ∧
        ∀ θ, experiment K (indices n p) H θ = desired a m C (indices n p) H θ) ∧
      ∀ (ω : Type) [Fintype ω] (K : Paths n a (a × n × n) ω m) (budget : ℕ),
        Runs n (a × n × n) budget K → Matches K C (indices n p) H →
          Retains K H (levels a n p) ∧ levels a n p ≤ budget := by
  obtain ⟨C,H,hs⟩ := universal n (t:=active n p) (min_le_right _ _)
  refine ⟨C,H,hs,sensor_unitary _ hs.hermitian,?_,?_⟩
  · obtain ⟨ω,_,K,hk,hz⟩ := target_realized a C hs.state (m:=m) (by omega)
    exact ⟨ω,_,K,hk,fun θ => hz _⟩
  intro ω _ K budget hk he
  have h := hs.each_cut hk he
  have hl : Fintype.card (Fin (active n p)) + 1 = min (p + 1) (Fintype.card n ^ 2) := by
    have hp : 0 < Fintype.card n ^ 2 := pow_pos Fintype.card_pos _
    rw [Fintype.card_fin,active]
    omega
  rw [hl] at h
  exact ⟨h,h.required hk hm⟩

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
