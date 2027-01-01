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

public import Papers.quantum_learning_and_measurement.StopBridgeStinespring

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
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

/-- `fixed` is given by `Matrix.of fun i j => (1 : Mat a) i.1 j`. -/
def fixed (a : Type) [DecidableEq a] : Matrix (a × Unit) a ℂ :=
  Matrix.of fun i j => (1 : Mat a) i.1 j

theorem fixed_left : (fixed a)ᴴ * fixed a = (1 : Mat a) := by
  ext i j
  simp [fixed,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,eq_comm]
  split <;> simp

theorem fixed_right : fixed a * (fixed a)ᴴ = (1 : Mat (a × Unit)) := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp [fixed,Matrix.mul_apply,Matrix.one_apply]

theorem fixed_minimal [Nonempty a] : Minimal (fixed a) := by
  let x := Classical.arbitrary a
  refine ⟨Matrix.single (x,x) () 1,?_⟩
  ext i j
  simp [environment,fixed,Matrix.mul_apply,Matrix.one_apply,Matrix.single_apply]

theorem fixed_remove (X : Mat a) : omitEnv (fixed a * X * (fixed a)ᴴ) = X := by
  ext i j
  simp [omitEnv_apply,fixed,Matrix.mul_apply,Matrix.one_apply]

theorem fixed_cross : cross (fixed a) (fixed a) = LinearMap.id := by
  ext X i j
  exact Matrix.ext_iff.mpr (fixed_remove X) i j

omit [DecidableEq k] [Fintype k] in
theorem zero_row [Finite k] {G : Mat k} (hg : G.PosSemidef) (i : k) (hz : G i i = 0) (j : k) :
    G i j = 0 := by
  classical
  let _ := Fintype.ofFinite k
  have he : G *ᵥ Pi.single i 1 = 0 := hg.dotProduct_mulVec_zero_iff.mp (by
    simp [mulVec,dotProduct,Pi.single_apply,hz])
  have hc := congrFun he j
  rw [← hg.isHermitian.apply i j]
  simp [Matrix.mulVec_single] at hc
  simp [hc]

theorem Program.first_row (hp : Program m A N D Φ Y) (hn : Nᴴ * N = 1)
    (hu : A none = 1) (i : Axis p) : Nᴴ * Y i = Φ (A i) := by
  let G := pullGram Φ A - (bundle Y)ᴴ * bundle Y
  have hg : G.PosSemidef := (schur _ _).mp hp.gram
  ext x y
  have hz : G (none,x) (none,x) = 0 := by
    simp only [G,Matrix.sub_apply,bundle_gram,pullGram,Matrix.of_apply,hu,conjTranspose_one,
      Matrix.mul_one,hp.ucp.unit,hp.nominal,hn,sub_self]
  have he := zero_row hg (none,x) hz (i,y)
  simp only [G,Matrix.sub_apply,bundle_gram,pullGram,Matrix.of_apply,hu,conjTranspose_one,
    Matrix.one_mul,hp.nominal,sub_eq_zero] at he
  exact he.symm

omit [Fintype a] [Fintype n] in
theorem UCP.hermitian [Finite a] [Finite n] (hc : UCP Φ) {H : Mat n} (hh : H.IsHermitian) :
    (Φ H).IsHermitian := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite n
  obtain ⟨L,_,rfl⟩ := hc.dilate
  change (compress L H)ᴴ = compress L H
  rw [compress_apply,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_kronecker,conjTranspose_one,hh.eq,Matrix.mul_assoc]

theorem center_real [Nonempty a] {H : Mat a} (hh : H.IsHermitian)
    (he : ∀ X : Mat a, H * X = X * H) : ∃ r : ℝ, H = (r : ℂ) • (1 : Mat a) := by
  let k := Classical.arbitrary a
  have hk : conj (H k k) = H k k := hh.apply k k
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hk
  refine ⟨r,?_⟩
  ext i j
  have hc := Matrix.ext_iff.mpr (he (Matrix.single j k 1)) i k
  simpa [Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,hr,ite_and,mul_ite,eq_comm] using hc

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
