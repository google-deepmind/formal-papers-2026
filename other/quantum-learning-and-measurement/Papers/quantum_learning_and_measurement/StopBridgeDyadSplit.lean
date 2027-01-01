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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadSlices

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}


/-- `steps` is given by `1 + m.log2`. -/
def steps (m : ℕ) := 1 + m.log2
/-- `factor` is given by `2 * (steps m:ℝ)`. -/
def factor (m : ℕ) : ℝ := 2 * (steps m:ℝ)
/-- `start` is given by `2^i-1`. -/
def start (i : ℕ) := 2^i-1

lemma coverage (m : ℕ) : m ≤ start (steps m) := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [steps,Nat.log2_eq_log_two,Nat.add_comm,start]
  omega

lemma start_next (i : ℕ) : start (i+1) = start i + 2^i := by
  rw [start,start,pow_succ]
  have := Nat.two_pow_pos i
  omega

lemma start_lt (i n : ℕ) : start i < n ↔ 2^i ≤ n := by
  rw [start]
  have := Nat.two_pow_pos i
  omega

/-- `record` is given by `prob H z (fun _ => f x)`. -/
def record {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A)) (f : E → Mat A)
    (z : Ω) (x : E) := prob H z (fun _ => f x)

omit [Fintype Ω] [DecidableEq A] [Nonempty A] in
lemma record_eq (v : E) {z : Ω} (hz : depth z ≤ n) :
    observe v (record H f) z = variation H f v 0 n z := by
  have he (x : ℝ) : (fun i : Fin (depth z) =>
      feed (f 0) 0 (fun _ : Fin n => line v f x) i) =
      (fun _ : Fin (depth z) => line v f x) := by
    funext i
    exact dite_eq_left ⟨Nat.zero_le _,by omega⟩
  funext x
  rw [variation,prob,tape,he]
  rfl

omit [Fintype Ω] [Nonempty A] in
lemma dyadic_derivative (s : Surface V f D) (v : E) {z : Ω} (hz : depth z ≤ m) :
    deriv (observe v (record H f) z) 0 =
      ∑ i ∈ range (steps m), shift H f v (start i) (2^i) z := by
  have he (i : ℕ) : shift H f v (start i) (2^i) z =
      shift H f v 0 (start (i+1)) z - shift H f v 0 (start i) z := by
    rw [start_next,shift_add s]
    ring
  simp_rw [he]
  rw [sum_range_sub (fun i => shift H f v 0 (start i) z),
    show start 0 = 0 by rfl,shift_zero s,sub_zero,record_eq v (hz.trans (coverage m)),shift]

lemma sq_sum (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ range n, x i) ^ 2 ≤ n * ∑ i ∈ range n, (x i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) x

omit [Nonempty A] in
lemma Readout.nonneg (h : Readout V depth H) (s : Surface V f D) (z : Ω) :
    0 ≤ base H (f 0) z := rp_nonneg (h.positive z) (copies_psd _ (s.valid 0).1)

omit [Nonempty A] in
theorem Readout.single_bound (h : Readout V depth H) (s : Surface V f D) (v : E)
    {z : Ω} (hz : depth z ≤ m) :
    StopFilter.contribution (observe v (record H f) z) ≤ steps m *
      ∑ i ∈ range (steps m), shift H f v (start i) (2^i) z ^ 2 / base H (f 0) z := by
  have hp := h.nonneg s z
  have he : observe v (record H f) z 0 = base H (f 0) z := by
    rw [observe,line,zero_smul]
    rfl
  rw [StopFilter.contribution,he,dyadic_derivative s v hz]
  split
  · rw [← Finset.sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sq_sum _ _) hp
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) hp)

theorem Readout.total_bound (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hl : ∀ z, depth z ≤ m) :
    earned (record H f) v ≤ steps m *
      ∑ i ∈ range (steps m), reach H (f 0) (start i) * allInfo V f D v (2^i) := by
  refine (sum_le_sum (s:=univ) (fun z _ => h.single_bound s v (hl z))).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h.group_bound s v _ _))
    (Nat.cast_nonneg _)

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
