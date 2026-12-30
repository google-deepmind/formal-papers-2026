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

public import Papers.quantum_learning_and_measurement.GatePairFrame
public import Papers.quantum_learning_and_measurement.GatePairSimulation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The attaining one-call isometry

The same encoder acts on either possible incoming qubit. Exactly one
of the unknown gates acts on its sensor register. The normalized
ancilla need not retain any coherence after this call.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem act_scale (M : Matrix q n ℂ) (x : Ket n) (c : ℂ) :
    act M (c • x) = c • act M x := by
  rw [act, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, act]

theorem iso_sq [Fintype q] {R : Matrix q n ℂ} (h : Rᴴ * R = 1) (x : Ket n) :
    ‖act R x‖^2 = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [← self, ← self,act_isometric (U := R) h]

/-- `Gate.select` is given by `if s then U.plus else U.minus`. -/
def Gate.select (U : Gate n) (s : Bool) := if s then U.plus else U.minus

/-- `Gate.call` is given by `act (extended (U.select s)) (act A (G.state s))`. -/
def Gate.call (U : Gate n) (A : Matrix (Work n) Bool ℂ) (G : Gram) (s : Bool) :=
  act (extended (U.select s)) (act A (G.state s))

omit [Fintype n] [DecidableEq n] in
/-- `injectWork` has type `Bool ↪ Work n` in the attaining one-call isometry. -/
def injectWork [Nonempty n] : Bool ↪ Work n :=
  let i := Classical.arbitrary n
  ⟨fun b => (i,if b then Sum.inl i else Sum.inr i),by
    rintro (_|_) (_|_) <;> simp⟩

theorem Gate.encode [Nonempty n] (U : Gate n) (G : Gram) :
    ∃ v : Bool → Ket (Work n), G.Realizes v ∧
      ‖⟪act (extended U.minus) (v false),act (extended U.plus) (v true)⟫_ℂ‖ =
        G.cut U.angle := by
  obtain ⟨x,y,w,h,he⟩ := U.frame
  obtain ⟨z,hz,hxz,hyz⟩ := h.clipped G
  let a := (↑(Real.sqrt G.a) : ℂ)
  let v := labels (a • x) z
  have hxx : ⟪a • x,a • x⟫_ℂ = G.a := by
    unfold a
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,h.xx,mul_one,
      ← Complex.ofReal_mul,Real.mul_self_sqrt G.ha]
  have hxy : ⟪a • x,z⟫_ℂ = G.c := by
    unfold a
    rw [inner_smul_left,Complex.conj_ofReal,hxz,← Complex.ofReal_mul,G.parallel]
  refine ⟨v,Gram.realizes_of_inner hxx hz hxy,?_⟩
  change ‖⟪act (extended U.minus) (a • x), act (extended U.plus) z⟫_ℂ‖ = _
  rw [act_scale,inner_smul_left,norm_mul,Complex.norm_conj,he,← norm_mul]
  unfold a
  rw [hyz,Complex.norm_real]
  exact Real.norm_of_nonneg (G.step U.angle).hc

/-- The exact updated Gram matrix, with the cross term taken in modulus. -/
theorem Gate.attain [Nonempty n] (U : Gate n) (G : Gram) :
    ∃ A : Matrix (Work n) Bool ℂ, Aᴴ * A = 1 ∧
      record (U.call A G) = G.step U.angle := by
  obtain ⟨v,hv,he⟩ := U.encode G
  obtain ⟨A,ha,hA⟩ := G.code.encode hv injectWork
  refine ⟨A,ha,Gram.ext ?_ ?_ ?_⟩
  · change ‖act (extended U.minus) (act A (G.state false))‖^2 = G.a
    rw [hA,iso_sq (extended_iso U.left)]
    exact congrArg Gram.a hv.pair_eq
  · change ‖act (extended U.plus) (act A (G.state true))‖^2 = G.b
    rw [hA,iso_sq (extended_iso U.right)]
    exact congrArg Gram.b hv.pair_eq
  · change ‖⟪act (extended U.minus) (act A (G.state false)),
      act (extended U.plus) (act A (G.state true))⟫_ℂ‖ = _
    rw [hA,hA]
    exact he

/-- The output can be decoded directly into the two instrument sectors. -/
theorem Gate.instrument [Nonempty n] (U : Gate n) {G P Q : Gram}
    (h : (G.step U.angle).Split P Q) :
    ∃ A : Matrix (Work n) Bool ℂ, Aᴴ * A = 1 ∧
      Simulates (U.call A G) (fun i => join (P.state i) (Q.state i)) := by
  obtain ⟨A,ha,he⟩ := U.attain G
  refine ⟨A,ha,simulate ?_⟩
  rw [he, record, (h.joined P.code Q.code).pair_eq]
  exact Gram.Covers.refl _

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
