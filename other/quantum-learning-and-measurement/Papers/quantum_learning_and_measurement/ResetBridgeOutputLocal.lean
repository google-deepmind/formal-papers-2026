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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPicture

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

/-- `Local` is given by `F (f 0) = picture R ∧ ∀ i, HasDerivAt (fun z : ℝ => F (f (Pi.single i
z))) (picture (D i)) 0`. -/
def Local (f : (Fin p → ℝ) → Mat n) (R : Operation a b) (D : Fin p → Operation a b)
    (F : Mat n → Mat (b × a)) :=
  F (f 0) = picture R ∧ ∀ i,
    HasDerivAt (fun z : ℝ => F (f (Pi.single i z))) (picture (D i)) 0

omit [DecidableEq b] [Fintype a] [Fintype b] in
theorem picture_derivative [Finite a] [Finite b] (F : ℝ → Operation a b) (R : Operation a b) :
    HasDerivAt (fun z => picture (F z)) (picture R) 0 ↔
      ∀ X, HasDerivAt (fun z => F z X) (R X) 0 := by
  classical
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  constructor
  · intro hd X
    refine Matrix.induction_on' X ?_ ?_ ?_
    · simp only [map_zero]
      exact hasDerivAt_const (0:ℝ) (0 : Mat b)
    · intro X Y hx hy
      simp only [map_add]
      exact hx.fun_add hy
    intro i j z
    have he : HasDerivAt (fun t => F t (Matrix.single i j 1)) (R (Matrix.single i j 1)) 0 :=
      matrix_from_entries fun u v => matrix_entry hd (u,i) (v,j)
    have hz : (Matrix.single i j z : Mat a) = z • Matrix.single i j 1 := by
      ext x y
      simp [Matrix.single_apply,mul_ite]
    simp only [hz,map_smul]
    exact he.const_smul z
  intro hd
  exact matrix_from_entries fun u v => matrix_entry (hd (Matrix.single u.2 v.2 1)) u.1 v.1

omit [Fintype n] [DecidableEq n] in
omit [DecidableEq b] [Fintype a] [Fintype b] in
theorem local_iff [Finite a] [Finite b] (F : Mat n → Operation a b) (R : Operation a b) :
    Local f R D (picture ∘ F) ↔
      (F (f 0) = R ∧ ∀ i X, HasDerivAt (fun z => F (f (Pi.single i z)) X) (D i X) 0) := by
  classical
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  simp only [Local,Function.comp_apply,picture_injective.eq_iff]
  exact and_congr_right fun _ => forall_congr' fun i =>
    picture_derivative (fun z => F (f (Pi.single i z))) _

omit [DecidableEq n] [DecidableEq h] in
omit [DecidableEq b] [Fintype b] in
theorem test_local [Finite b] (R : Operation a b) :
    Local f R D (Radius.output K) ↔
      (returned K (f 0) = R ∧ ∀ i X, HasDerivAt
        (fun z => returned K (f (Pi.single i z)) X) (D i X) 0) := by
  classical
  let _ := Fintype.ofFinite b
  rw [← local_iff]
  exact congrArg (Local f R D) (funext fun V => (picture_returned K V).symm) |>.to_iff

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
