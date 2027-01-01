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

public import Papers.quantum_learning_and_measurement.OrderInterference

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single apparatus valid for all the diagonal Kraus descriptions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open QuantumLearning.CombFactor Metrology

theorem apparatus {Ω : Type} [Fintype Ω] (H : Ω → Mat (Ix × Ix))
    (p : ∀ i, (H i).PosSemidef)
    (n : ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      ((∑ i, H i)*ordinary (state3 x y z)).trace = 1) :
    ∃ (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) (M : Ω → Mat ControlLab),
      Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧ Observable M ∧
      ∀ {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
        {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp} {x y z : ℂ},
        Represents A x → Represents B y → Represents C z → ∀ i,
          (M i * physical v w U V A B C).trace =
          (H i * ordinary (state3 x y z)).trace := by
  obtain ⟨D,M,⟨v,w,U,V,hv,hu,hw,rfl⟩,hM,e⟩ := heterogeneous H p n
  refine ⟨v,w,U,V,M,hv,hu,hw,hM,?_⟩
  intro l m n _ _ _ A B C x y z hx hy hz i
  rw [interference v w U V hx hy hz, e]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
