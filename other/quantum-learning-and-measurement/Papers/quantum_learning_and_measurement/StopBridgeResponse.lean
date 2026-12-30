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

public import Papers.quantum_learning_and_measurement.StopBridgeFilters

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First derivative at every allowed endpoint

Only the last positive duration carries a nonzero qubit tangent. The
survival factors telescope even across internal gaps. The response is
defined on the whole probability simplex with no choice of a terminal
index, so it is well behaved at a change in the last positive duration.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Block
open StopTail Qubit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (b : Block E) (u : b.Controls) {q : ℕ → ℝ} {t i : ℕ}

/-- `partialResponse` is given by `StopFilter.response (tail b.count q) (b.response u) i`. -/
def partialResponse (q : ℕ → ℝ) (i : ℕ) :=
  StopFilter.response (tail b.count q) (b.response u) i

/-- `gain` is given by `b.partialResponse u q b.count`. -/
def gain (q : ℕ → ℝ) := b.partialResponse u q b.count

theorem partial_succ (q : ℕ → ℝ) (v : E) (i : ℕ) :
    b.partialResponse u q (i+1) v =
      b.partialResponse u q i v + √(tail b.count q i) * b.response u i v := by
  simp [partialResponse,StopFilter.response,sum_range_succ]

theorem increment {p d c : ℝ} (hp : 0 ≤ p) :
    √p * d + p * c = √p * (d + √p * c) := by
  rw [mul_add,← mul_assoc,← pow_two,Real.sq_sqrt hp]

theorem attenuate {p q d : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    p * (√(q/p)) ^ 2 = q ∧ √p * d * √(q/p) = √q * d := by
  constructor
  · rw [Real.sq_sqrt (div_nonneg hq hp.le),mul_div_cancel₀ _ hp.ne']
  rw [Real.sqrt_div hq]
  have hh := (Real.sqrt_pos.mpr hp).ne'
  field_simp

theorem live_deriv (h : StopFilter.Last b.count q t) (hi : i ≤ t) (v : E) :
    Jet (fun x => b.live u (tail b.count q) i (b.input v x)) (tail b.count q i)
      (√(tail b.count q i) * b.partialResponse u q i v) := by
  induction i with
  | zero =>
    simpa [live,h.law.tail_zero,partialResponse,StopFilter.response] using Qubit.first
  | succ i ih =>
    have hc := Nat.le_of_succ_le hi
    have hd := b.interval_deriv u (ih hc) (show i < b.count from hc.trans_lt h.lt)
    rw [increment (h.law.tail_nonneg _),← b.partial_succ] at hd
    have hf := hd.keep (transmit (tail b.count q) i)
    obtain ⟨he,hf'⟩ := attenuate (d := b.partialResponse u q (i+1) v)
      (h.reached hc) (h.law.tail_nonneg (i+1))
    rw [transmit,he,hf'] at hf
    exact hf

theorem sent_deriv (h : StopFilter.Last b.count q t) (hi : i ≤ t) (v : E) :
    Jet (fun x => b.sent u (tail b.count q) i (b.input v x)) (tail b.count q i)
      (√(tail b.count q i) * b.partialResponse u q (i+1) v) := by
  rw [b.partial_succ,← increment (h.law.tail_nonneg _)]
  exact b.interval_deriv u (b.live_deriv u h hi v) (hi.trans_lt h.lt)

theorem emit_deriv (h : StopFilter.Last b.count q t) (hi : i < b.count) (v : E) :
    Jet (fun x => b.emit u (tail b.count q) t i (b.input v x)) (q i)
      (if i = t then √(q t) * b.gain u q v else 0) := by
  rcases lt_trichotomy i t with he | rfl | he
  · have hd := (b.sent_deriv u h he.le v).stop (reflect (tail b.count q) i)
    have hr := StopFilter.ratio_mem h he.le
    have hm : tail b.count q i * reflect (tail b.count q) i ^ 2 = q i := by
      rw [reflect,Real.sq_sqrt (sub_nonneg.mpr hr.2),mul_sub,mul_one,
        mul_div_cancel₀ _ (h.reached he.le).ne',tail_diff q hi]
    rw [hm] at hd
    simpa only [emit,ite_eq_left he,ite_eq_right he.ne] using hd
  · have hd := b.sent_deriv u h le_rfl v
    rw [partialResponse,StopFilter.full_response h] at hd
    simp only [emit,ite_eq_right (lt_irrefl _),h.final_mass]
    exact hd
  · simp only [emit,ite_eq_right he.not_gt,ite_eq_right he.ne',h.zero_mass he hi]
    exact ⟨(zero_smul ℝ _).symm,by rw [zero_smul]; exact hasDerivAt_const _ _⟩

theorem gain_bound (q : ℕ → ℝ) (v : E) :
    |b.gain u q v| ≤ StopHull.response b.count (b.total v) q := by
  rw [gain,partialResponse,StopFilter.response_at]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (b.response_bound u v (mem_range.mp hi))
      (Real.sqrt_nonneg _))

theorem extremes (q : ℕ → ℝ) (v : E) :
    ∃ u : b.Controls, b.gain u q v = StopHull.response b.count (b.total v) q := by
  obtain ⟨w,hw⟩ := b.extreme_controls v
  refine ⟨w,?_⟩
  rw [gain,partialResponse,StopFilter.response_at]
  exact sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]


end Block
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
