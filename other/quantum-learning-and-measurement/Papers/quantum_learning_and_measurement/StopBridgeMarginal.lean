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

public import Papers.quantum_learning_and_measurement.StopBridgeCP

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

/-- `omitEnv` in the companion construction. -/
def omitEnv : Operation (b × e) b where
  toFun X := Matrix.of fun i j => ∑ u, X (i,u) (j,u)
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

omit [DecidableEq b] [Fintype b] [DecidableEq e] in
theorem omitEnv_apply (X : Mat (b × e)) (i j : b) :
    omitEnv X i j = ∑ u, X (i,u) (j,u) := rfl

/-- `cross` in the companion construction. -/
def cross (Y Z : Matrix (b × e) a ℂ) : Operation a b where
  toFun X := omitEnv (Y*X*Zᴴ)
  map_add' X W := by rw [Matrix.mul_add,Matrix.add_mul,map_add]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul,map_smul]; rfl

omit [DecidableEq a] [DecidableEq b] [Fintype b] [DecidableEq e] in
theorem cross_apply (Y Z : Matrix (b × e) a ℂ) (X : Mat a) :
    cross Y Z X = omitEnv (Y*X*Zᴴ) := rfl

omit [DecidableEq b] [Fintype b] [DecidableEq e] in
theorem cross_unit (Y Z : Matrix (b × e) a ℂ) (x y : a) (i j : b) :
    cross Y Z (Matrix.single x y 1) i j = ∑ u, Y (i,u) x * star (Z (j,u) y) := by
  simp [cross_apply,omitEnv_apply,Matrix.mul_apply,Matrix.single_apply,ite_and]

omit [DecidableEq a] [DecidableEq b] [Fintype b] [DecidableEq e] in
theorem cross_coefficient (c : ℂ) (Y Z : Matrix (b × e) a ℂ) :
    cross (c • Y) Z = c • cross Y Z ∧ cross Y (c • Z) = star c • cross Y Z := by
  constructor <;> ext X i j <;>
    simp only [cross_apply,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,map_smul,
      LinearMap.smul_apply]

/-- `environment` is given by `Matrix.of fun u z => Y (z.1,u) z.2`. -/
def environment (Y : Matrix (b × e) a ℂ) : Matrix e (b × a) ℂ :=
  Matrix.of fun u z => Y (z.1,u) z.2

/-- `Minimal` is given by `∃ R : Matrix (b × a) e ℂ, environment Y * R = 1`. -/
def Minimal (Y : Matrix (b × e) a ℂ) : Prop :=
  ∃ R : Matrix (b × a) e ℂ, environment Y * R = 1

omit [Fintype b] [DecidableEq b] [DecidableEq e] in
theorem cross_to_gram (Y Z : Matrix (b × e) a ℂ) (x y : a) (i j : b) :
    ((environment Y)ᴴ * environment Z) (i,x) (j,y) =
      cross Z Y (Matrix.single y x 1) j i := by
  rw [cross_unit]
  simp [Matrix.mul_apply,environment,mul_comm]

omit [Fintype b] [DecidableEq b] [DecidableEq e] [DecidableEq h] in
omit [DecidableEq a] in
theorem same_gram {Y : Matrix (b × e) a ℂ} {Z : Matrix (b × h) a ℂ}
    (he : cross Z Z = cross Y Y) :
    (environment Z)ᴴ * environment Z = (environment Y)ᴴ * environment Y := by
  classical
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [cross_to_gram,cross_to_gram,he]

omit [DecidableEq b] [DecidableEq h] in
omit [DecidableEq a] in
theorem minimal_isometry {Y : Matrix (b × e) a ℂ} {Z : Matrix (b × h) a ℂ}
    (hm : Minimal Y) (he : cross Z Z = cross Y Y) :
    ∃ S : Matrix h e ℂ, Sᴴ * S = 1 ∧ S * environment Y = environment Z := by
  classical
  obtain ⟨R,hr⟩ := hm
  have hg := same_gram he
  let S := environment Z * R
  have hs : Sᴴ * S = 1 := by
    rw [show S = environment Z * R from rfl,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc Rᴴ,hg,← Matrix.mul_assoc,← conjTranspose_mul,hr,conjTranspose_one,
      Matrix.one_mul,hr]
  have hu : Sᴴ * environment Z = environment Y := by
    unfold S
    rw [conjTranspose_mul,Matrix.mul_assoc,hg,← Matrix.mul_assoc,← conjTranspose_mul,hr,
      conjTranspose_one,Matrix.one_mul]
  refine ⟨S,hs,?_⟩
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  have hv : (environment Z)ᴴ * S = (environment Y)ᴴ := by
    rw [← hu,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Sᴴ,hs,Matrix.mul_one,
    Matrix.mul_assoc _ Sᴴ,hu,← Matrix.mul_assoc _ S,hv,hg,sub_self]

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
