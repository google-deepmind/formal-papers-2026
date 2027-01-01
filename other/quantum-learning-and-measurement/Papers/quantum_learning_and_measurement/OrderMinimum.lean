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

public import Papers.quantum_learning_and_measurement.OrderHeterogeneous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two orders are sufficient and sometimes necessary
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open QuantumLearning.CombFactor Metrology

theorem branch_norm (v : PairIx → ℂ) {U : Matrix Lab PairIx ℂ} (h : Isometric U)
    (x y z : ℂ) : eval3 ((lastRows v U)ᴴ * lastRows v U) x y z = ∑ i, conj (v i) * v i := by
  rw [eval_layers (F:=(lastRows v U)ᴴ * lastRows v U) (routed_final _),rows_layers h]
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.trace]
  simp only [Matrix.diag_apply,diagonal_mul,pair_diag, mul_one]
  rfl

theorem two_normal {B : Matrix ControlLab Ix ℂ} (q : TwoOrders B) : Normal (Bᴴ * B) := by
  obtain ⟨v,w,U,V,p,h,k,rfl⟩ := q
  apply (normal_iff _).2
  intro x y z _ _ _
  have add (A B : CM) : eval3 (A+B) x y z = eval3 A x y z + eval3 B x y z := by
    rw [eval3, Matrix.add_mul,trace_add,eval3,eval3]
  rw [two_gram,add,eval_turn,eval_turn,branch_norm v h,branch_norm w k]
  rw [Prepared,Fintype.sum_sum_type] at p
  exact p

theorem two_values : valuesOf TwoOrders = infoSet jointRaw := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,E,⟨B,M,hB,hM,e⟩,rfl⟩
    obtain ⟨he,hs⟩ := total_effect hM e
    exact ⟨m,E,he,hs.symm ▸ (two_normal hB : Bᴴ * B ∈ jointRaw),rfl⟩
  · rintro _ ⟨m,E,hE,hR,rfl⟩
    have q : Simulates E (fun i => mirror (E i)) := fun i z => eval_mirror _ _ _ _
    exact ⟨m,_,two_simulation (E:=E) ⟨hE,hR⟩,(simulation_fisher q).symm⟩

theorem minimum_orders :
    sSup (valuesOf HasLast) < sSup (valuesOf TwoOrders) ∧
    (2187460/1000000 < sSup (valuesOf TwoOrders) ∧
      sSup (valuesOf TwoOrders) < 2187462/1000000) ∧
    sSup (valuesOf TwoOrders) = best jointRaw := by
  have e : sSup (valuesOf TwoOrders) = best jointRaw := by rw [two_values,best]
  have h := three_calls
  rw [e, ← h.2.2.2.2.2]
  exact ⟨h.2.1.2.trans ((by norm_num : (2177869:ℝ)/1000000 < 2187460/1000000).trans
    h.2.2.1.1), h.2.2.1,rfl⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
