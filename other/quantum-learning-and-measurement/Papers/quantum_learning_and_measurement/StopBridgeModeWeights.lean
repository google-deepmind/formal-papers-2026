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

public import Papers.quantum_learning_and_measurement.StopBridgeQuadratures

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}

variable {Q : Type} [Fintype Q]

/-- `weight` is given by `∑ b, ‖B a b‖^2`. -/
def weight (B : Matrix (Modes n) Q ℂ) (a : Modes n) : ℝ := ∑ b, ‖B a b‖^2

theorem normalized (B : Matrix (Modes n) Q ℂ) (hb : ‖pureVec B‖ = 1) :
    weight B none + ∑ i, weight B (some i) = 1 := by
  have hh := congrArg (fun t : ℝ => t^2) hb
  simpa only [EuclideanSpace.norm_sq_eq,pureVec,WithLp.ofLp_toLp,Fintype.sum_prod_type,
    Fintype.sum_option,weight,one_pow] using hh

theorem transition_norm (B : Matrix (Modes n) Q ℂ) (a b : Modes n) :
    ‖pureKet B (Matrix.single a b 1)‖^2 = weight B b := by
  have hh (c : Modes n) (d : Q) :
      (Matrix.single a b (1:ℂ) * B) c d = if c = a then B b d else 0 := by
    by_cases he : c = a
    · rw [ite_eq_left he,he,Matrix.single_mul_apply_same,one_mul]
    · rw [ite_eq_right he,Matrix.single_mul_apply_of_ne _ _ _ _ _ he]
  simp only [EuclideanSpace.norm_sq_eq,pureKet,pureVec,weight,Fintype.sum_prod_type,
    hh]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single a]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem rare (B : Matrix (Modes n) Q ℂ) (hb : ‖pureVec B‖ = 1) (hn : 0 < n) :
    ∃ j, (n:ℝ) * (‖pureKet B (rise j)‖ + ‖pureKet B (fall j)‖)^2 ≤ n + 1 := by
  have ht := normalized B hb
  have ha : 0 < (n : ℝ) := by positivity
  have hh : (∑ i, weight B (some i)) ≤ ∑ _ : Fin n, ((1-weight B none)/n) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ ha.ne']
    linarith
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hh
  have hj' := (le_div_iff₀ ha).mp hj
  rw [← transition_norm B (some j) none,← transition_norm B none (some j)] at hj'
  change ‖pureKet B (fall j)‖^2 * n ≤ 1 - ‖pureKet B (rise j)‖^2 at hj'
  refine ⟨j,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hj' (show 0 ≤ (n:ℝ)+1 by positivity),
    sq_nonneg (‖pureKet B (rise j)‖ - n * ‖pureKet B (fall j)‖)]

omit [Fintype Q] in
theorem first_state (B : Matrix (Modes n) Q ℂ) (j : Fin n) :
    pureKet B (A n (some (first j))) = pureKet B (rise j) - pureKet B (fall j) := by
  simp only [A,Option.elim_some,gen_first,pureKet,Matrix.sub_mul]
  rfl

omit [Fintype Q] in
theorem second_state (B : Matrix (Modes n) Q ℂ) (j : Fin n) :
    pureKet B (A n (some (second j))) =
      Complex.I • (pureKet B (rise j) + pureKet B (fall j)) := by
  simp only [A,Option.elim_some,gen_second,pureKet,Matrix.add_mul,Matrix.smul_mul]
  rfl

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
