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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite and unrestricted batch limits with one common price convention
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Lines.Visible (darkPrice freePrice free_attained free_finite)
variable {s p ε : ℝ} {B : BinaryDevice} {j k N : ℕ}

/-- Limit in finite and unrestricted batch limits with one common price convention. -/
inductive Limit
  | finite (extra : ℕ)
  | unlimited

/-- `Limit.allows` in finite and unrestricted batch limits with one common price convention. -/
def Limit.allows : Limit → ℕ → Prop
  | .finite n, r => r ≤ n+1
  | .unlimited, _ => True

/-- `Limit.price` in finite and unrestricted batch limits with one common price convention. -/
def Limit.price (s ε ρ : ℝ) : Limit → ℝ
  | .finite n => darkPrice s ε ρ (n+1)
  | .unlimited => freePrice s ε ρ

/-- `costs` is given by `{N | ∃ j, L.allows j ∧ Solves ι M s G ε p B j N}`. -/
def costs (ι : Type) [Fintype ι] (M s G ε p : ℝ) (B : BinaryDevice) (L : Limit) : Set ℕ :=
  {N | ∃ j, L.allows j ∧ Solves ι M s G ε p B j N}

/-- `idealCosts` is given by `{N | ∃ j, Ideal ι M s G ε p j N}`. -/
def idealCosts (ι : Type) [Fintype ι] (M s G ε p : ℝ) : Set ℕ :=
  {N | ∃ j, Ideal ι M s G ε p j N}

theorem Solves.extend (h : Solves ι M s G ε p B j N) (hj : j ≤ k) :
    Solves ι M s G ε p B k N := by
  obtain ⟨K,hK,hp⟩ := h
  exact ⟨K,.cap hj le_rfl hK,hp⟩

theorem Limit.attained (L : Limit) (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ r : ℕ, L.allows (r+1) ∧ ∀ ρ, darkPrice s ε ρ (r+1) = L.price s ε ρ := by
  cases L with
  | finite n => exact ⟨n,le_rfl,fun _ => rfl⟩
  | unlimited =>
    obtain ⟨j,hj,h⟩ := free_attained hs he he'
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact ⟨r,trivial,h⟩

theorem necessary {L : Limit} (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1)
    (h : N ∈ costs ι M s G ε p B L) :
    ∃ r, Solves ι M s G ε p B (r+1) N ∧ L.price s ε B.ρ ≤ darkPrice s ε B.ρ (r+1) := by
  obtain ⟨j,hj,h⟩ := h
  cases L with
  | finite n => exact ⟨n,h.extend hj,le_rfl⟩
  | unlimited =>
    exact ⟨j,h.extend (Nat.le_succ _),free_finite hs B.rho_nonneg he he' _⟩


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
