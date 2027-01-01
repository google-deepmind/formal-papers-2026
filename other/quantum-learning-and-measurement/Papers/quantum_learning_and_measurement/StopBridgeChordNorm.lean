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

public import Papers.quantum_learning_and_measurement.StopBridgeChord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {K : Matrix B (Slots m D × A) ℂ} {U V : Mat D} {t : ℝ}

omit [DecidableEq B] in
lemma pulse_norm (ht : ChannelTest K) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : Fin m) :
    ‖onePulse K U V i t‖ ≤ ‖V-U‖ := by
  apply (q_contract ht _).trans
  rw [firstPulse,echo_update_weight (mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => line_norm hu hv h0 h1))

omit [DecidableEq B] in
lemma twice_norm (ht : ChannelTest K) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (i j : Fin m) (hne : j ≠ i) :
    ‖twoPulses K U V i j t‖ ≤ ‖V-U‖^2 := by
  apply (q_contract ht _).trans
  rw [echo_update_weight (mem_univ j),firstPulse,
    echo_update_weight (mem_erase.mpr ⟨hne.symm,mem_univ i⟩),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => line_norm hu hv h0 h1)))
    (norm_nonneg _)

/-- `ChordBound` is given by `∃ g h : ℝ → E, (∀ t, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t) ∧
∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ≤ (m : ℝ) * ‖V-U‖ ∧ ‖h t‖ ≤ (m : ℝ) * ((m : ℝ)-1) * ‖V-U‖^2`. -/
def ChordBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (U V : Mat D) (f : ℝ → E) :=
  ∃ g h : ℝ → E, (∀ t, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g t‖ ≤ (m : ℝ) * ‖V-U‖ ∧
      ‖h t‖ ≤ (m : ℝ) * ((m : ℝ)-1) * ‖V-U‖^2

omit [DecidableEq B] in
theorem output_chord (ht : ChannelTest K) (hm : 0 < m)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ChordBound m U V (fun t => channelOutput K (line U V t)) := by
  refine ⟨(fun t => ∑ i, onePulse K U V i t),
    (fun t => ∑ i, ∑ j ∈ univ.erase i, twoPulses K U V i j t),?_,?_⟩
  · intro t
    exact ⟨line_output ht U V t, HasDerivAt.fun_sum
      (A:=fun i => onePulse K U V i) (fun i _ => pulse_derivative ht U V i t)⟩
  · intro t h
    constructor
    · apply (norm_sum_le _ _).trans
      refine (sum_le_sum (fun i _ => pulse_norm ht hu hv h.1 h.2 i)).trans_eq ?_
      simp
    · have he (i : Fin m) :
          ‖∑ j ∈ univ.erase i, twoPulses K U V i j t‖ ≤ ((m:ℝ)-1) * ‖V-U‖^2 := by
        apply (norm_sum_le _ _).trans
        refine (sum_le_sum (fun j hj => twice_norm ht hu hv h.1 h.2 i j
          (mem_erase.mp hj).1)).trans_eq ?_
        rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_sub hm,Nat.cast_one]
      apply (norm_sum_le _ _).trans
      refine (sum_le_sum (fun i _ => he i)).trans_eq ?_
      simp [mul_assoc]

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
