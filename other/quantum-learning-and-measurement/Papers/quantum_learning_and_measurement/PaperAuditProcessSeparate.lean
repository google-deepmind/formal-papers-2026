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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One separately optimized reader suffices at every discount
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable {A F : L → Mat D} {n : ℕ}

omit [DecidableEq D] in
lemma pair_prod {X Y : Fin n → Mat D} (hx : ∀ i, (X i).PosSemidef)
    (hy : ∀ i, (Y i).PosSemidef) :
    rp (Stream.tensor X) (Stream.tensor Y) = ∏ i, rp (X i) (Y i) := by
  have he (i : Fin n) : (X i * Y i).trace = (rp (X i) (Y i) : ℂ) :=
    (trace_re_eq (hx i) (hy i)).symm
  change (Stream.tensor X * Stream.tensor Y).trace.re = _
  simp only [Stream.tensor_pair, he, ← Complex.ofReal_prod, Complex.ofReal_re]

lemma separate (hf : test V F) (n : ℕ) : valid V (copies (n := n) F) := by
  refine ⟨fun g => Stream.tensor_psd (fun i => hf.1 (g i)), ?_⟩
  intro Y hY
  have hn (i : Fin n) : (∑ j, rp (F j) (Y i)) = 1 := by
    have h := (tester_iff hf.2.1).mp hf.2 _ (hY i)
    simp_rw [rp_comm _ (Y i)]
    rwa [← pair_sum]
  have hp (g : Fin n → L) : rp (copies F g) (Stream.tensor Y) =
      ∏ i, rp (F (g i)) (Y i) := pair_prod (fun i => hf.1 (g i)) (fun i => (hY i).1)
  simp only [hp, ← Fintype.prod_sum (κ := fun _ : Fin n => L)
      (fun i j => rp (F j) (Y i)), hn, prod_const_one]

variable [DecidableEq L]

theorem power_eq (ha : source V A) (hf : test V F) (n : ℕ) (v : ℝ) :
    expected A (copies (n := n) F) (fun k => v^k) = (v+(1-v)*score A F)^n := by
  have hi (g k : Fin n → L) :
      v^errors g k * rp (copies F g) (copies A k) =
      ∏ i, tilt v (g i) (k i) * rp (F (g i)) (A (k i)) := by
    rw [prod_mul_distrib,tilted_power]
    exact congrArg (_ * ·) (pair_prod (fun i => hf.1 (g i)) (fun i => ha.1 (k i)))
  have he (g : Fin n → L) :
      (∑ k, v^errors g k * rp (copies F g) (copies A k)) =
      ∏ i, rp (tilted A v (g i)) (F (g i)) := by
    simp_rw [hi]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => L)
      (fun i j => tilt v (g i) j * rp (F (g i)) (A j))]
    apply prod_congr rfl
    intro i _
    rw [rp_comm, tilted, pair_sum]
    simp only [rp_smul]
  rw [expected, ← score_weight ha hf]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun _ j => rp (tilted A v j) (F j)),prod_const,card_univ,Fintype.card_fin]
  rfl

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
