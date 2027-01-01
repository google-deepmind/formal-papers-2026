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

public import Papers.quantum_learning_and_measurement.OrderAllThree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One, two and three passes on ordinary Choi matrices
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



variable {Ω : Type} [Fintype Ω]

theorem short_full (H : Ω → Device) (p : ∀ i, (H i).PosSemidef)
    (n : ∀ X : Device, Fits X → ((∑ i, H i) * X).trace = 1) :
    ∃ (v : Bit → ℂ) (M : Ω → Mat Bit), Prepared v ∧ Observable M ∧
      ∀ y (z : ℂ), (M y * (diagonal v * qubit z * (diagonal v)ᴴ)).trace =
        (H y * ordinary (qubit z)).trace := by
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) : ((∑ i, cut (H i)) * qubit z).trace = 1 := by
    rw [cut_sum,← cut_law]
    exact n _ (physical_qubit hz)
  obtain ⟨v,M,hv,hM,e⟩ := one_call _ (fun i => cut_psd (p i)) h
  exact ⟨v,M,hv,hM,fun y z => by rw [e,cut_law]⟩

theorem edge_pair (i j : PairIx) : topBit i = topBit j ∧ botBit i = botBit j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem pair_choi (x y : ℂ) :
    tensor2 (ordinary (qubit x)) (ordinary (qubit y)) = ordinary (pairState x y) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [basis_choi,tensor2,Matrix.of_apply,ports,pairState,ite_mul,zero_mul,mul_ite,
    mul_zero,← ite_and]
  congr 1
  simp only [← edge_pair i k, ← edge_pair j l]
  apply propext
  tauto

theorem pair_full (H : Ω → Mat DoublePin) (p : ∀ i, (H i).PosSemidef)
    (n : ∀ X Y : Device, Fits X → Fits Y → ((∑ i, H i) * tensor2 X Y).trace = 1) :
    ∃ (v : PairIx → ℂ) (M : Ω → Mat PairIx), Prepared v ∧ Observable M ∧
      ∀ i (x y : ℂ), (M i * (diagonal v * pairState x y * (diagonal v)ᴴ)).trace =
        (H i * tensor2 (ordinary (qubit x)) (ordinary (qubit y))).trace := by
  have h : twoNormal (∑ i, cut (H i)) := by
    intro x y hx hy
    rw [cut_sum,← cut_law,← pair_choi]
    exact n _ _ (physical_qubit hx) (physical_qubit hy)
  obtain ⟨v,M,hv,hM,e⟩ := two_calls _ (fun i => cut_psd (p i)) h
  exact ⟨v,M,hv,hM,fun i x y => by rw [e,pair_choi,cut_law]⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
