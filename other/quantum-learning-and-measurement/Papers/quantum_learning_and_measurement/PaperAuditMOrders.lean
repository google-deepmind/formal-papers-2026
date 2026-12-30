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
public import Papers.quantum_learning_and_measurement.OrderRotatePins

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! F43, S13. Choose the common first label before receiving any of the three settings. -/

open Matrix Phase Phase.ThreeCalls QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Orders

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat Triple}

theorem rotate_test (h : FullTest H) : FullTest (fun i => relabel3 (H i)) := by
  refine ⟨fun i => (h.1 i).submatrix permutePins, ?_⟩
  intro X Y Z hx hy hz
  have e : ∑ i, relabel3 (H i) = relabel3 (∑ i, H i) := by
    ext i j
    simp only [Matrix.sum_apply, relabel3, Matrix.submatrix_apply]
  rw [e, whole_rotate]
  exact h.2 _ _ _ hy hz hx

/-- The channel arguments are in the order of the chosen physical circuit.
The right hand side is always in the original order of the tester. -/
theorem prescribed_first (h : FullTest H) (j : Fin 3) :
    ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Ω → Mat ControlLab),
      Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
      FullTest (fun i => (bothFull v w U V)ᴴ * M i * bothFull v w U V) ∧
      ∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
        {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} (z : Fin 3 → ℂ),
        Represents A (z j) → Represents B (z (j+1)) → Represents C (z (j+2)) → ∀ i,
          (M i * physical v w U V A B C).trace =
          (H i * tensor3 (ordinary (qubit (z 0))) (ordinary (qubit (z 1)))
                         (ordinary (qubit (z 2)))).trace := by
  fin_cases j
  · obtain ⟨v,w,U,V,M,hv,hu,hw,hm,ht,e⟩ := universal_two h
    exact ⟨v,w,U,V,M,hv,hu,hw,hm,ht, fun _ ha hb hc i => e ha hb hc i⟩
  · obtain ⟨v,w,U,V,M,hv,hu,hw,hm,ht,e⟩ := universal_two (rotate_test (rotate_test h))
    refine ⟨v,w,U,V,M,hv,hu,hw,hm,ht, ?_⟩
    intro l m n _ _ _ A B C z ha hb hc i
    rw [e ha hb hc i, whole_rotate, whole_rotate]
    rfl
  · obtain ⟨v,w,U,V,M,hv,hu,hw,hm,ht,e⟩ := universal_two (rotate_test h)
    refine ⟨v,w,U,V,M,hv,hu,hw,hm,ht, ?_⟩
    intro l m n _ _ _ A B C z ha hb hc i
    rw [e ha hb hc i, whole_rotate]
    rfl


end QuantumLearning.PaperAudit.Middle.Orders
end

end Papers.quantum_learning_and_measurement
