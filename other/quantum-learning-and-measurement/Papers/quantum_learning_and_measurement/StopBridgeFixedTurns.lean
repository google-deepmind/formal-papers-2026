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

public import Papers.quantum_learning_and_measurement.StopBridgeAfterPilot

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


theorem wrapped_sin (n : ℕ) (x : ℝ) :
    Real.sin (n * wrap x) = Real.sin (n * x) := by
  rw [← nsmul_eq_mul,← nsmul_eq_mul,← Real.Angle.sin_coe,Real.Angle.coe_nsmul,wrap_coe,
    ← Real.Angle.coe_nsmul,Real.Angle.sin_coe]

theorem sin_cube (x : ℝ) : |Real.sin x - x| ≤ |x|^3/6 := by
  have h (z : ℝ) (hz : 0 ≤ z) : |Real.sin z - z| ≤ z^3/6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hz))]
    linarith only [Real.sin_ge_sub_cube hz]
  rcases le_total 0 x with he | he
  · rw [abs_of_nonneg he]
    exact h _ he
  have hh := h (-x) (neg_nonneg.mpr he)
  rw [Real.sin_neg,neg_sub_neg,abs_sub_comm] at hh
  rw [abs_of_nonpos he]
  exact hh

theorem coordinate_bias {w L : ℝ} (hw : 0 ≤ w) (hl : w ≤ L) (x : ℝ) :
    |w * Real.sin (w*x) - w^2*x| ≤ w^2 * (L^2*|x|^3/6) := by
  rw [sq w,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (sin_cube _) hw).trans ?_
  rw [abs_mul,abs_of_nonneg hw,mul_pow]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hl 2)
    (show 0 ≤ w^2 * |x|^3 by positivity)
  linarith only [he]

theorem collect (v : Fin n → ℕ) :
    (∑ i, ({v i} : Multiset ℕ)) = (List.ofFn v : Multiset ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,ih (fun i => v i.succ),Multiset.singleton_add,List.ofFn_succ]
    rfl

namespace Fixed

/-- Abbreviation for `Fin B.toList.length`. -/
abbrev index (B : Multiset ℕ) := Fin B.toList.length
/-- Abbreviation for `index B → Bool`. -/
abbrev words (B : Multiset ℕ) := index B → Bool

/-- `len` is given by `B.toList.get i`. -/
def len (B : Multiset ℕ) (i : index B) := B.toList.get i

theorem listed (B : Multiset ℕ) : (∑ i, ({len B i} : Multiset ℕ)) = B := by
  unfold len
  rw [collect,List.ofFn_get,Multiset.coe_toList]

theorem present (B : Multiset ℕ) (i : index B) : len B i ∈ B :=
  Multiset.mem_toList.mp (List.get_mem _ _)

theorem squared (B : Multiset ℕ) : ∑ i, (len B i:ℝ)^2 = energy B := by
  have he : (List.ofFn (len B) : Multiset ℕ) = B := by rw [← collect,listed]
  conv_rhs => rw [← he,Prices.energy,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
  rfl

/-- `law` is given by `batch (fun i => sine (len B i) a)`. -/
def law (B : Multiset ℕ) (a : ℝ) := batch (fun i => sine (len B i) a)

/-- `sum` is given by `addUp (fun i z => len B i * StopFilter.sign z)`. -/
def sum (B : Multiset ℕ) := addUp (fun i z => len B i * StopFilter.sign z)

/-- `report` is given by `wrap (a + sum B ω / energy B)`. -/
def report (B : Multiset ℕ) (a : ℝ) (ω : words B) := wrap (a + sum B ω / energy B)

theorem feasible (hp : Positive B) (flex : Bool) (a : ℝ) : Plan flex (words B) B (law B a) := by
  have he := Plan.batch (A := fun i => {len B i}) (Q := fun i => sine (len B i) a)
    (fun i => Plan.sine (flex := flex) (hp _ (present _ i)) a)
  rw [listed] at he
  exact he

end Fixed
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
