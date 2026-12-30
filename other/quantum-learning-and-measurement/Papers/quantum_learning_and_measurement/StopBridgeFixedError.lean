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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedTurns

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

namespace Fixed


/-- `pulseLaw` is given by `sine (len B i) a z θ`. -/
def pulseLaw (B : Multiset ℕ) (a θ : ℝ) (i : index B) (z : Bool) := sine (len B i) a z θ
/-- `term` is given by `len B i * StopFilter.sign z`. -/
def term (B : Multiset ℕ) (i : index B) (z : Bool) := len B i * StopFilter.sign z

theorem single (B : Multiset ℕ) (a θ : ℝ) (i : index B) :
    Distribution (pulseLaw B a θ i) := Distribution.flip (Real.abs_sin_le_one _)

theorem one (B : Multiset ℕ) (a θ : ℝ) (i : index B) :
    avg (pulseLaw B a θ i) (term B i) = len B i * Real.sin (len B i * wrap (θ-a)) := by
  rw [wrapped_sin]
  unfold term
  rw [avg_scale]
  exact congrArg ((len B i : ℝ) * ·) (flip_mean _)

theorem two (B : Multiset ℕ) (a θ : ℝ) (i : index B) :
    avg (pulseLaw B a θ i) (fun z => term B i z ^ 2) = (len B i : ℝ)^2 := by
  simp only [term,mul_pow,avg_scale]
  rw [show avg (pulseLaw B a θ i) (fun z => StopFilter.sign z ^ 2) = 1 from flip_second _,
    mul_one]

theorem first (B : Multiset ℕ) (a θ : ℝ) :
    avg (fun ω => law B a ω θ) (sum B) =
      ∑ i, len B i * Real.sin (len B i * wrap (θ-a)) :=
  (tuple_avg (single B a θ) (term B)).trans (sum_congr rfl fun i _ => one B a θ i)

theorem variance (B : Multiset ℕ) (a θ : ℝ) :
    varianceOf (fun ω => law B a ω θ) (sum B) ≤ energy B :=
  (tuple_variance_bound (single B a θ) (term B)).trans_eq
    ((sum_congr rfl fun i _ => two B a θ i).trans (squared B))

theorem bias (hp : 0 < energy B) (hc : Cap B L) (a θ : ℝ) :
    |avg (fun ω => law B a ω θ) (sum B) / energy B - wrap (θ-a)| ≤
      (L:ℝ)^2 * |wrap (θ-a)|^3/6 := by
  rw [first,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (energy B),
    ← squared,Finset.sum_mul,Finset.sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact coordinate_bias (Nat.cast_nonneg _) (Nat.cast_le.mpr (hc _ (present B i))) _

theorem conditional (hp : 0 < energy B) (hc : Cap B L) {d : ℝ → ℝ} (hd : Loss d)
    (a θ : ℝ) :
    risk d (law B a) (report B a) θ ≤ 1 / energy B + ((L:ℝ)^2 * |wrap (θ-a)|^3/6)^2 := by
  have hh : Distribution (fun ω => law B a ω θ) := Distribution.tuple (single B a θ)
  refine (hh.mono (fun ω => hd.correct (sum B ω / energy B) θ a)).trans ?_
  rw [mean_sq_error hh]
  refine add_le_add ?_ ?_
  · exact (div_le_div_of_nonneg_right (variance B a θ) (sq_nonneg _)).trans_eq
      (by field_simp)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bias hp hc a θ) 2

end Fixed
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
