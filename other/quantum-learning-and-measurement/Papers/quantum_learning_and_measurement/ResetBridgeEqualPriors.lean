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

public import Papers.quantum_learning_and_measurement.ResetBridgeBayes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The equal-prior success probability and optimal variation
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace Decision
variable {H : Ω → Mat (Fin M → n)} {q : Ω → ℝ}


omit [Nonempty n] in
theorem bit {A B : Mat (Fin M → n)} (h : joint V A B)
    (hx : proc V X) (hy : proc V Y) :
    ∃ H : ULift.{v} Bool → Mat (Fin M → n),
      Valid V H ∧ variation H X Y = advantage A X Y := by
  let H : ULift.{v} Bool → Mat (Fin M → n) := fun i => if i.down then A else B
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro i
    cases i with
    | up b =>
      cases b
      · exact h.2.1
      · exact h.1
  · rw [← Equiv.ulift.symm.sum_comp]
    simpa [H] using h.2.2
  · rw [variation,← Equiv.ulift.symm.sum_comp]
    have he := joint_gap h hx hy
    rw [rp_sub,rp_sub] at he
    simp [H,law,he]

theorem variation_maximum (M : ℕ) (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest {a : ℝ | ∃ (Ω : Type v) (_ : Fintype Ω)
      (H : Ω → Mat (Fin M → n)), Valid V H ∧ variation H X Y = a}
      (tAll V M X Y) := by
  constructor
  · obtain ⟨A,B,h,he⟩ := tAll_attained M hv X Y
    obtain ⟨H,hh,hh'⟩ := bit.{u,v} h hx hy
    exact ⟨ULift.{v} Bool,inferInstance,H,hh,hh'.trans he⟩
  · rintro _ ⟨_,_,_,hh,rfl⟩
    exact hh.variation_bound hv hx hy

theorem equal_priors (M : ℕ) (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest {a : ℝ | ∃ (Ω : Type v) (_ : Fintype Ω)
      (H : Ω → Mat (Fin M → n)) (q : Ω → ℝ), Valid V H ∧ Rule q ∧ success H X Y q = a}
      ((1+tAll V M X Y)/2) := by
  constructor
  · obtain ⟨Ω,fo,H,hh,he⟩ := (variation_maximum.{u,v} M hv hx hy).1
    exact ⟨Ω,fo,H,_,hh,bayes_rule H X Y,by rw [hh.bayes_value hx hy,he]⟩
  · rintro _ ⟨_,_,_,_,hh,hq,rfl⟩
    exact hh.upper hv hx Y hq

end Decision
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
