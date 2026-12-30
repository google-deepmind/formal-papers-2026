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

public import Papers.quantum_learning_and_measurement.OrderUniversal
public import Papers.quantum_learning_and_measurement.OrderAllThree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The attained three-call score is above the best fixed-last score.
Use the full tester attaining that score in the two-order construction. -/

open Matrix Phase Phase.Metrology Phase.ThreeCalls
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Orders

open CombFactor


theorem full_score :
    ∃ (m : ℕ) (H : Fin m → Mat Triple), FullTest H ∧
      oneFisher (fun i => cut (H i)) phaseState phaseDerivative = (jointJ : ℝ) ∧
      sSup (allValues noLast) < oneFisher (fun i => cut (H i)) phaseState phaseDerivative := by
  obtain ⟨E,hp,hs,he,hl⟩ := joint_lower
  have hw : oneFisher E phaseState phaseDerivative ∈ allValues (fun _ => True) := by
    rw [ordinary_values,two_values,joint_equal.1]
    exact ⟨8,E,hp,hs.symm ▸ joint_feasible,rfl⟩
  obtain ⟨m,H,h,_,e⟩ := hw
  exact ⟨m,H,h,e.symm.trans he,full_three_calls.2.1.2.trans
    ((show (2177869:ℝ)/1000000 < 109373/50000 by norm_num).trans (hl.trans_eq e))⟩

theorem two_order_test :
    ∃ (m : ℕ) (H : Fin m → Mat Triple), FullTest H ∧
      sSup (allValues noLast) < oneFisher (fun i => cut (H i)) phaseState phaseDerivative ∧
      ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Fin m → Mat ControlLab),
        Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
        FullTest (fun i => (bothFull v w U V)ᴴ * M i * bothFull v w U V) ∧
        ∀ {l a n : Type} [Fintype l] [Fintype a] [Fintype n]
          {A : l → PathAmp} {B : a → PathAmp} {C : n → PathAmp} {x y z : ℂ},
          Represents A x → Represents B y → Represents C z → ∀ i,
            (M i * physical v w U V A B C).trace =
            (H i * tensor3 (ordinary (qubit x)) (ordinary (qubit y)) (ordinary (qubit z))).trace :=
                by
  obtain ⟨m,H,h,_,hs⟩ := full_score
  exact ⟨m,H,h,hs,universal_two h⟩


end QuantumLearning.PaperWitness.Orders
end

end Papers.quantum_learning_and_measurement
