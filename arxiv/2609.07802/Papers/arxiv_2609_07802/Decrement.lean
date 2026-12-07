/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Lemma5
public import Papers.arxiv_2609_07802.Elementary
public import Papers.arxiv_2609_07802.QBounds

/-!
# The scaled decrement `E_n` (Section 4)

`E_n := 8π n^{3/2} (n+1)^{3/2} Δ_n − log n`. We prove the exact increment identity
(3.12), `E_{n+1} − E_n = 8π q_n Y_{n+1} − log((n+1)/n)`, and that `E_n` is strictly decreasing
(Lemmas 5 and 6), with increments bounded below by `log((n+1)/n) − 1/(n+1)` once
`α_ℂ > 8/(3π)` is known.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

/-- `P(x) = x^{3/2}` written as `x √x`. -/
private theorem rpow_three_halves {s : ℝ} (hs : 0 ≤ s) : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hs (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- The scaled decrement `T_n := n^{3/2}(n+1)^{3/2} Δ_n`. -/
def Tdec (n : ℕ) : ℝ := (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * Delta n

/-- `E_n := 8π n^{3/2}(n+1)^{3/2} Δ_n − log n`. -/
def Eseq (n : ℕ) : ℝ := 8 * π * Tdec n - Real.log n

theorem Tdec_def (n : ℕ) :
    Tdec n = (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * Delta n := (rfl)

theorem Eseq_def (n : ℕ) : Eseq n = 8 * π * Tdec n - Real.log n := (rfl)

theorem Tdec_eq (n : ℕ) :
    Tdec n = ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * Y n - (n : ℝ) ^ ((3 : ℝ) / 2) * Y (n + 1) := by
  rw [Tdec_def, Delta_def, Y_def, Y_def]
  push_cast
  ring

/-- Equation (3.12): `T_{n+1} − T_n = q_n Y_{n+1}`. -/
theorem Tdec_succ_sub (n : ℕ) : Tdec (n + 1) - Tdec n = qd n * Y (n + 1) := by
  have hrec := prop3.2.2 (n + 1) (by omega)
  rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by omega] at hrec
  rw [Tdec_eq, Tdec_eq, show n + 1 + 1 = n + 2 by ring, hrec, qd_def]
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hs
  have hP : ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) * (3 / (4 * ((n : ℝ) + 1) ^ 2)) =
      3 / (4 * Real.sqrt ((n : ℝ) + 1)) := by
    rw [rpow_three_halves hs.le]
    have := Real.sq_sqrt hs.le
    field_simp
    nlinarith [this]
  push_cast
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  linear_combination (-(Y (n + 1))) * hP

/-- The increment identity for `E_n`, `n ≥ 1`. -/
theorem Eseq_succ_sub (n : ℕ) (hn : 1 ≤ n) :
    Eseq (n + 1) - Eseq n = 8 * π * qd n * Y (n + 1) - Real.log (((n : ℝ) + 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Eseq_def, Eseq_def, Real.log_div (by positivity) hn'.ne']
  have := Tdec_succ_sub n
  push_cast
  linear_combination 8 * π * this

/-- The upper estimate for the increment (Lemmas 5 and 6): `8π q_n Y_{n+1} < log((n+1)/n)`. -/
theorem incr_lt (n : ℕ) (hn : 1 ≤ n) :
    8 * π * qd n * Y (n + 1) < Real.log (((n : ℝ) + 1) / n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hs
  have hq := qd_pos n hn
  have hq6 := qd_lt_of_one_le n hn
  obtain ⟨-, hB⟩ := lemma5 (n + 1) (by omega)
  obtain ⟨hα, -⟩ := lemma5 (n + 1) (by omega)
  have hpi := Real.pi_pos
  have hY : Y (n + 1) < 8 / (3 * π) * Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) := by
    rw [Y_def]
    push_cast
    rw [rpow_three_halves hs.le]
    have h := hα.trans hB
    push_cast at h
    calc ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) * alphaC (n + 1)
        < ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) *
            (8 / (3 * π) * (((n : ℝ) + 1 + 1 / 2) / ((n : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left h (by positivity)
      _ = 8 / (3 * π) * Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) := by
          field_simp; ring
  calc 8 * π * qd n * Y (n + 1)
      < 8 * π * qd n * (8 / (3 * π) * Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2)) :=
        mul_lt_mul_of_pos_left hY (by positivity)
    _ = 64 / 3 * Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) * qd n := by
        field_simp; ring
    _ < 64 / 3 * Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) *
          (3 / (64 * Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2)) *
            Real.log (((n : ℝ) + 1) / n)) :=
        mul_lt_mul_of_pos_left hq6 (by positivity)
    _ = Real.log (((n : ℝ) + 1) / n) := by field_simp

/-- `E_n` is strictly decreasing for `n ≥ 1`. -/
theorem Eseq_succ_lt (n : ℕ) (hn : 1 ≤ n) : Eseq (n + 1) < Eseq n := by
  have h1 := Eseq_succ_sub n hn
  have h2 := incr_lt n hn
  linarith

theorem Eseq_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : Eseq n ≤ Eseq m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact (Eseq_succ_lt n (hm.trans hmn)).le.trans ih

/-- `Δ_n = (log n + E_n) / (8π n^{3/2} (n+1)^{3/2})`. -/
theorem Delta_eq_Eseq (n : ℕ) (hn : 1 ≤ n) :
    Delta n = (Real.log n + Eseq n) /
      (8 * π * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  rw [Eseq_def, Tdec_def]
  have : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  field_simp
  ring

end Papers.arxiv_2609_07802
