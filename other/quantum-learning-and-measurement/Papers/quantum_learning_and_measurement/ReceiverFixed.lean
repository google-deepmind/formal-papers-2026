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

public import Papers.quantum_learning_and_measurement.ReceiverResiduals
public import Papers.quantum_learning_and_measurement.ReceiverTimed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixed readout lengths and their directional support
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem same_groups {α : Type} {a b : List (List α)}
    (hf : a.flatten = b.flatten) (hl : a.map List.length = b.map List.length) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at hl
      rw [List.flatten_cons,List.flatten_cons] at hf
      have he := congrArg (List.take x.length) hf
      rw [List.take_left,hl.1,List.take_left] at he
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left hf) hl.2)

theorem recover_partition {v : ℝ} {gs : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : TimedFixed v gs.flatten (gs.map List.length) f s) : Timed v gs f s := by
  obtain ⟨a,hf,hl,ha⟩ := h
  rwa [same_groups hf hl] at ha

theorem settings_cover {ps : List Panel} {y : Direction → ℝ} {fit : Point} {ds : List ℕ}
    (h : Settings ps y) (hd : Covers fit ps ds) : |y (residual fit)| ≤ ds.sum := by
  induction h generalizing ds with
  | nil => cases hd; simp
  | cons z _ ih =>
    cases hd with
    | cons ha ht =>
      rw [List.sum_cons,Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (ha z) (ih ht))

/-- Fields of `Estimate` for fixed readout lengths and their directional support: `distance`,
`radii`, `amount`. -/
structure Estimate where
  /-- `Estimate.distance` has type `List ℕ`. -/
  distance : List ℕ
  /-- `Estimate.radii` has type `List Radii`. -/
  radii : List Radii
  /-- `Estimate.amount` has type `ℕ`. -/
  amount : ℕ

/-- `Estimate.good` is given by `enclosed fit ps e.distance e.radii && decide ((e.distance.sum)^2
* D^(2*ps.length) ≤ e.amount * 100^(2*ps.length))`. -/
def Estimate.good (fit : Point) (D : ℕ) (e : Estimate) (ps : List Panel) : Bool :=
  enclosed fit ps e.distance e.radii &&
    decide ((e.distance.sum)^2 * D^(2*ps.length) ≤ e.amount * 100^(2*ps.length))

theorem Estimate.bound {e : Estimate} {D : ℕ} {ps : List Panel} {y : Direction → ℝ} {fit : Point}
    (h : Settings ps y) (hg : e.good fit D ps = true) :
    (((D:ℝ)/100)^ps.length * y (residual fit))^2 ≤ e.amount := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq] at hg
  have ha := settings_cover h (enclosed_sound hg.1)
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← pow_mul,mul_comm ps.length,div_pow,mul_comm,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  exact_mod_cast hg.2

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
