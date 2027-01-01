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

public import Papers.quantum_learning_and_measurement.StopBridgeAllowance

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


/-- `excess` is given by `(max 0 x)^2`. -/
def excess (x : ℝ) := (max 0 x)^2

lemma excess_zero (hx : x ≤ 0) : excess x = 0 := by simp [excess,max_eq_left hx]

lemma excess_nonneg (x : ℝ) : 0 ≤ excess x := sq_nonneg _

lemma excess_add (x y : ℝ) : excess (x+y) ≤ excess x + 2*max 0 x*y + y^2 := by
  unfold excess
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx]
    rcases le_total 0 (x+y) with hh|hh
    · rw [max_eq_right hh]
      exact le_of_eq (by ring)
    rw [max_eq_left hh]
    linarith [sq_nonneg (x+y)]
  rw [max_eq_left hx]
  rcases le_total 0 (x+y) with hh|hh
  · rw [max_eq_right hh]
    have he := pow_le_pow_left₀ hh (show x+y ≤ y by linarith) 2
    linarith
  rw [max_eq_left hh]
  linarith [sq_nonneg y]

/-- `monitor` is given by `(excess x + k*v) / r^2`. -/
def monitor (r v x : ℝ) (k : ℕ) := (excess x + k*v) / r^2

variable {r v : ℝ}

lemma monitor_nonneg (hv : 0 ≤ v) (r x : ℝ) (k : ℕ) :
    0 ≤ monitor r v x k :=
  div_nonneg (add_nonneg (excess_nonneg x) (mul_nonneg (Nat.cast_nonneg k) hv)) (sq_nonneg r)

lemma monitor_high (hr : 0 < r) (hv : 0 ≤ v) (hx : r ≤ x) (k : ℕ) :
    1 ≤ monitor r v x k := by
  rw [monitor,le_div_iff₀ (sq_pos_of_pos hr),one_mul,excess,max_eq_right (hr.le.trans hx)]
  exact (pow_le_pow_left₀ hr.le hx 2).trans (le_add_of_nonneg_right (by positivity))

lemma E_excess (hL : 0 < L) {g : ℕ → ℝ}
    (hg : E L g ≤ 0) (hs : E L (fun i => (g i) ^ 2) ≤ v) (x : ℝ) :
    E L (fun i => excess (x + g i)) ≤ excess x + v := by
  have hh := E_mono (L:=L) (fun i _ => excess_add x (g i))
  rw [E_add,E_add,E_const hL,E_mul] at hh
  have he := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * max 0 x from mul_nonneg (by norm_num) (le_max_left _ _)) hg
  linarith

lemma E_monitor (hL : 0 < L) (hk : 0 < k) {g : ℕ → ℝ}
    (hg : E L g ≤ 0) (hs : E L (fun i => (g i) ^ 2) ≤ v) (r x : ℝ) :
    E L (fun i => monitor r v (x + g i) (k-1)) ≤ monitor r v x k := by
  unfold monitor
  rw [E_div,E_add,E_const hL,Nat.cast_sub hk,Nat.cast_one]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  linarith [E_excess hL hg hs x]

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
