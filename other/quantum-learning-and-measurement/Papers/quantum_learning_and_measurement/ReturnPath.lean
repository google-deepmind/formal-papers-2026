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

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Routing earlier output qubits to later inputs

A turn is a pair (input qubits, output qubits). Sending an output back
consumes one available qubit and a unit of the total budget. The last
input can use *only* earlier outputs. Theorems lower and reaches give
the exact number of qubits still held after the last turn. No bound on
the length of the process or the individual port sizes is used.
-/

namespace QuantumLearning.ReturnPath
/-- Successive pairs of input and output counts. -/
abbrev Ports := List (ℕ × ℕ)

/-- Total output count over the remaining ports. -/
def total : Ports → ℕ
  | [] => 0
  | (_,b) :: p => b + total p

/-- Final unspent outputs when each stage uses as many earlier outputs as possible. -/
def width : Ports → ℕ → ℕ
  | [], n => n
  | (a,b) :: p, n => width p (n-a+b)

/-- A feasible routing starting with n unspent outputs, c available returns,
and ending with z unspent outputs. -/
def feasible : Ports → ℕ → ℕ → ℕ → Prop
  | [], n, _, z => n = z
  | (a,b)::p, n, c, z =>
    ∃ s, s ≤ a ∧ s ≤ n ∧ s ≤ c ∧ feasible p (n-s+b) (c-s) z

theorem mono (p : Ports) (x y : ℕ) (h : x ≤ y) : width p x ≤ width p y := by
  induction p generalizing x y with
  | nil => exact h
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    simp only [width]
    apply ih
    omega

theorem upper (p : Ports) (n : ℕ) : width p n ≤ n + total p := by
  induction p generalizing n with
  | nil => simp [width, total]
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    simp only [width, total]
    have hi := ih (n-a+b)
    omega

/-- Larger of the unrestricted width and the lower bound from the return budget. -/
def optimum (p : Ports) (n c : ℕ) := max (width p n) (n + total p - c)

theorem lower (p : Ports) (n c z : ℕ) (h : feasible p n c z) :
    optimum p n c ≤ z := by
  unfold optimum
  induction p generalizing n c with
  | nil =>
    simp only [feasible] at h
    simp only [width, total]
    omega
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    simp only [feasible] at h
    obtain ⟨s,ha,hn,hc,hf⟩ := h
    have hw := mono p (n-a+b) (n-s+b) (by omega)
    have hi := ih _ _ hf
    simp only [width, total]
    omega

theorem reaches (p : Ports) (n c : ℕ) :
    feasible p n c (optimum p n c) := by
  induction p generalizing n c with
  | nil =>
    simp only [feasible, optimum, width, total]
    omega
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    let s := min a (min n c)
    have hs : optimum ((a,b)::p) n c = optimum p (n-s+b) (c-s) := by
      have hu := upper p (n-s+b)
      simp only [optimum, width, total]
      by_cases eq : n-s+b = n-a+b
      · rw [eq] at hu
        rw [eq]
        dsimp [s] at *
        omega
      · have hm := mono p (n-a+b) (n-s+b) (by dsimp [s]; omega)
        dsimp [s] at *
        omega
    rw [hs]
    simp only [feasible]
    exact ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, by dsimp [s]; omega, ih _ _⟩

theorem sharp (p : Ports) (c : ℕ) :
    IsLeast {z | feasible p 0 c z} (max (width p 0) (total p - c)) := by
  have h : max (width p 0) (total p - c) = optimum p 0 c := by simp [optimum]
  rw [h]
  exact ⟨reaches p 0 c, fun z hz => lower p 0 c z hz⟩

end QuantumLearning.ReturnPath

end Papers.quantum_learning_and_measurement
