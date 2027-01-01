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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Accuracy of the preliminary fit on the anchor shell
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]

open scoped Classical in
theorem early_moment (hp : Moment P s) (n : d₀.lo) (j : ℕ) :
    (d₀.survey P).avg (fun x => near (d₀.earlyTable x n) (target P n)^(2*j)) ≤
      outputFactor d₀.tune ι (2*j) *
        (fine s d₀.δ (Bands.level n) ^ (2*j) + d₀.δ^(2*j)*reserve P s n^j) := by
  have hδ := d₀.layout.frame.accuracy
  have h := order_moment d₀.device d₀.tune d₀.r j hp d₀.power.positive hδ
    (resolution_pos s hδ d₀.K d₀.J (Bands.level n)) (at_shell n)
  change ((d₀.slot n).law d₀.device d₀.tune P n).avg
    (fun y => near ((d₀.slot n).guess d₀.device d₀.tune y) (target P n) ^ (2*j)) ≤
    outputFactor d₀.tune ι (2*j) * (resolution s d₀.δ d₀.K d₀.J (Bands.level n) ^ (2*j) +
    d₀.δ^(2*j)*reserve P s n^j) at h
  rw [resolution,ite_eq_right (d₀.lo_mem n).2] at h
  simp_rw [earlyTable_lo]
  exact (independent_one (Y := fun i : d₀.lo => (d₀.slot i).Record ι)
    (fun i => (d₀.slot i).law d₀.device d₀.tune P i) n
    (fun y => near ((d₀.slot n).guess d₀.device d₀.tune y) (target P n) ^ (2*j))).le.trans h

omit [Nonempty ι] in
open scoped Classical in
theorem fine_sq (hs : 0 < s) (δ : ℝ) (K : ℕ) :
    δ^2 ≤ size K * fine s δ K ^ 2 := by
  have h₀ := dyad_pos K (slope s)
  have h : dyad K (slope s)^2 ≤ size K := by
    rw [dyad_pow,← dyad_one K]
    exact dyad_exp K (by norm_num; linarith [slope_le hs])
  rw [fine,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg δ)).trans_eq (mul_comm _ _)

open scoped Classical in
/-- `firstRisk` is given by `outputFactor T ι 2 * (4+4*M) + 4`. -/
def firstRisk (T : Tuning M G) (ι : Type) [Fintype ι] :=
  outputFactor T ι 2 * (4+4*M) + 4

open scoped Classical in
theorem firstRisk_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M) :
    0 < firstRisk T ι := by
  have := output_pos T ι 2
  unfold firstRisk
  positivity

open scoped Classical in
theorem shell_square (hp : Moment P s) (hs : 1 < s) :
    (d₀.survey P).avg (fun x => ∑ n ∈ shell d₀.K, near (d₀.earlyTable x n) (target P n)^2) ≤
      outputFactor d₀.tune ι 2 * ((4+4*M) * (size d₀.K * fine s d₀.δ d₀.K ^ 2)) := by
  rw [Law.sum_avg]
  have hm := d₀.mass
  have he (n : ℤ) (hn : n ∈ shell d₀.K) :
      (d₀.survey P).avg (fun x => near (d₀.earlyTable x n) (target P n)^2) ≤
        outputFactor d₀.tune ι 2 * (fine s d₀.δ d₀.K^2 + d₀.δ^2*reserve P s n) := by
    simpa only [shell_level hn,mul_one,pow_one] using d₀.early_moment hp
      ⟨n,d₀.anchor_mem hs hn⟩ 1
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (output_pos _ _ _).le
  refine (add_le_add (mul_le_mul_of_nonneg_right (shell_card d₀.K)
      (sq_nonneg (fine s d₀.δ d₀.K)))
    ((mul_le_mul_of_nonneg_left (reserve_sum hp (shell d₀.K)) (sq_nonneg d₀.δ)).trans
      (mul_le_mul_of_nonneg_right (fine_sq d₀.power.positive _ d₀.K)
        (by positivity : 0 ≤ 4*M)))).trans_eq ?_
  ring


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
