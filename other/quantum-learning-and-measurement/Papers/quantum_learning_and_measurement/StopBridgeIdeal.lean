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

public import Papers.quantum_learning_and_measurement.StopBridgeTiltedQuota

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

/-- Abbreviation for `Fin n → Record s`. -/
abbrev Trial (s : Schedule) (n : ℕ) := Fin n → Record s

/-- `ideal` is given by `iid n (distribution s a θ) ω`. -/
def ideal (s : Schedule) (n : ℕ) (a : ℝ) (ω : Trial s n) (θ : ℝ) :=
  iid n (distribution s a θ) ω

/-- `score` is given by `addUp (fun _ : Fin n => Z s)`. -/
def score (s : Schedule) (n : ℕ) := addUp (fun _ : Fin n => Z s)
/-- `scale` is given by `n * (tip s * s.H)`. -/
def scale (s : Schedule) (n : ℕ) := n * (tip s * s.H)

/-- `estimate` is given by `wrap (a + score s n ω / scale s n)`. -/
def estimate (s : Schedule) (n : ℕ) (a : ℝ) (ω : Trial s n) :=
  wrap (a + score s n ω / scale s n)

/-- `precision` is given by `(attempts m:ℝ) * s.H ^ 2`. -/
def precision (m : ℕ) (s : Schedule) := (attempts m:ℝ) * s.H ^ 2
/-- `budget` is given by `(1 + slack m) / precision m s + miss m`. -/
def budget (m : ℕ) (s : Schedule) := (1 + slack m) / precision m s + miss m

theorem ideal_mass (s : Schedule) (n : ℕ) (a θ : ℝ) :
    Distribution (fun ω => ideal s n a ω θ) := (mass s a θ).draws n

theorem total_first (s : Schedule) (n : ℕ) (a θ : ℝ) :
    avg (fun ω => ideal s n a ω θ) (score s n) =
      n * avg (distribution s a θ) (Z s) := by
  have hh := tuple_avg (r := fun _ : Fin n => distribution s a θ)
    (fun _ => mass s a θ) (fun _ => Z s)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

theorem total_variance (h : Stage m s) (hx : |wrap (θ - a)| ≤ radius m) (n : ℕ) :
    varianceOf (fun ω => ideal s n a ω θ) (score s n) ≤
      n * ((1 + slack m) * tip s ^ 2) := by
  have hh := tuple_variance_bound (r := fun _ : Fin n => distribution s a θ)
    (fun _ => mass s a θ) (fun _ => Z s)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith only [(le_abs_self _).trans (second_moment h hx)]

theorem precision_pos (h : Stage m s) : 0 < precision m s :=
  mul_pos (Nat.cast_pos.mpr h.n_pos) (pow_pos s.positive 2)

theorem budget_nonneg (m : ℕ) (s : Schedule) : 0 ≤ budget m s := by
  have hh := slack_nonneg m
  unfold budget precision
  exact add_nonneg (by positivity) (miss_nonneg m)

end Carry
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
