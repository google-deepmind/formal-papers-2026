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

public import Papers.quantum_learning_and_measurement.EchoBounds
public import Papers.quantum_learning_and_measurement.EchoPurified

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Norm control on the change of the target state
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor
open scoped Kronecker

variable {m : ℕ} {n h : Type} [Fintype n] [DecidableEq n] [Fintype h]
  {K : Matrix h (Slots m n) ℂ}

variable {U V B : Mat n} {C : Matrix h (n × n) ℂ}

theorem echo_displacement (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖echoState K U - echoState K V‖ ≤ (m:ℝ) * ‖V-U‖ := by
  have hp (s : Finset (Fin m)) :
      ‖echoProduct K (echoProfile U V s) - echoState K U‖ ≤ (s.card:ℝ)*‖V-U‖ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show echoProfile U V (∅ : Finset (Fin m)) = (fun _ => U) by ext; simp [echoProfile]]
      change ‖echoState K U-echoState K U‖ ≤ _
      simp
    | @insert a s ha ih =>
      have he : ‖echoMarked K U V s a‖ ≤ ‖V-U‖ := by
        refine le_trans (echoProduct_bound ht _) ?_
        rw [echo_update_weight (Finset.mem_univ a)]
        apply mul_le_of_le_one_right (norm_nonneg _)
        refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
        rw [echoProfile]
        split
        · exact echo_op_unitary hv
        exact echo_op_unitary hu
      rw [← echo_step K U V ha] at he
      have hh := norm_add_le_of_le he ih
      rw [sub_add_sub_cancel] at hh
      rw [Finset.card_insert_of_notMem ha,Nat.cast_succ]
      exact hh.trans_eq (by ring)
  have hh := hp Finset.univ
  rw [show echoProfile U V (Finset.univ : Finset (Fin m)) = (fun _ => V) by ext; simp [echoProfile],
    Finset.card_univ,Fintype.card_fin] at hh
  rw [norm_sub_rev]
  exact hh


variable [DecidableEq h]

/-- A single physical preparation and output contraction, determined
at U, replace every V in the experiment with a powered call. The trace
distance guarantee is simultaneous for all repetition counts. -/
theorem powered_simulation (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) :
    ∃ (B : Mat n) (C : Matrix h (n × n) ℂ), Echo K U B C ∧
      ∀ V : Mat n, Vᴴ * V = 1 →
        let S := act C (pureKet B (pureGate m U V))
        let σ := resetState S (echoState K U)
        σ.PosSemidef ∧ σ.trace = 1 ∧ ∀ N : ℕ,
          QuantumLearning.Block.Lower.traceNorm
            (copies N (outerKet (echoState K V)) - copies N σ)/2 ≤
              Real.sqrt (N * (((m:ℝ)*((m:ℝ)-1)*‖V-U‖^2)^2 + ((m:ℝ)*‖V-U‖)^4)) := by
  obtain ⟨_,B,C,_,_,_,he,_,hh⟩ := echo_uniform_vectors hm ht hu
  refine ⟨B,C,he,fun V hv => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hh V hv
  have hs := (he.contract _).trans_eq h1
  rw [← mul_pow] at h3
  exact ⟨reset_positive hs _,reset_normal _ (he.output _ hu),fun N =>
    purified_trace (he.output _ hv) (he.output _ hu) hs h2 (echo_displacement ht hu hv) h3 N⟩

end Phase.UnitaryMemory




end

end Papers.quantum_learning_and_measurement
