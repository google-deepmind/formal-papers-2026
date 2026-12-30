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

public import Papers.quantum_learning_and_measurement.ResetBridgeCeiling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Splitting the archive before the next active block
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Tree
variable {G P R : Gram} {m : Menu} {next : Fin m.L → Tree} {a b : Bool}

theorem bisect (hm : G.mass = P.mass + R.mass) (hd : G.bias = P.bias + R.bias)
    (hx : G.link ≤ P.link + R.link) :
    (node m next).value a b P + (node m next).value a b R ≤ (node m next).value a b G := by
  obtain ⟨L,l,hL,hl,eL⟩ := recursion m next a b P
  obtain ⟨U,u,hU,hu,eU⟩ := recursion m next a b R
  have h : G.Relaxed (Sum.elim L U) := by
    simp only [Gram.mass,Gram.bias,Gram.link] at hm hd hx
    constructor <;> simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      ← hL.left,← hL.right,← hL.cross,← hU.left,← hU.right,← hU.cross] <;>
      linarith only [hm,hd,hx]
  have hp : ∀ i, Restrict b m.allowed ((Sum.elim l u i).stop) := by
    rintro (i|i)
    · exact hl i
    · exact hu i
  have he := arbitrary (next := next) (a := a) (p := Sum.elim l u) h hp
  rw [Fintype.sum_sum_type] at he
  rw [eL,eU]
  exact he

theorem measure_signs {x d p : ℝ} (hP : P.Represents 1 d x)
    (hp : G.mass = p) (hd : G.bias = 0) (hx : G.link ≤ p * x) :
    p*(node m next).value a false P ≤ (node m next).value a false G := by
  have h : 0 ≤ p/2 := div_nonneg (G.mass_nonneg.trans_eq hp) (by norm_num)
  have hL := hP.scale h
  have hR := hP.swap.scale h
  have he : (node m next).value a false (P.scale _ h) +
      (node m next).value a false (P.swap.scale _ h) ≤ (node m next).value a false G := by
    apply bisect
    · rw [hp,hL.1,hR.1]
      ring
    · rw [hd,hL.2.1,hR.2.1]
      ring
    · rw [hL.2.2,hR.2.2]
      linarith only [hx]
  rw [scale_eq,scale_eq,swap_eq] at he
  exact le_trans (le_of_eq (by ring)) he

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
