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

public import Papers.quantum_learning_and_measurement.OrderPairState

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All normalization conditions on two noisy phase calls
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `topBit` is given by `high (place 0 i)`. -/
def topBit (i : PairIx) := high (place 0 i)
/-- `botBit` is given by `mid (place 0 i)`. -/
def botBit (i : PairIx) := mid (place 0 i)

/-- `pairEv` is given by `∑ i, ∑ j, F i j * A (code (topBit i) (topBit j)) * B (code (botBit i)
(botBit j))`. -/
def pairEv (F : Mat PairIx) (A B : Wire) :=
  ∑ i, ∑ j, F i j * A (code (topBit i) (topBit j)) * B (code (botBit i) (botBit j))

/-- `twoNormal` is given by `∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (F*pairState x y).trace = 1`. -/
def twoNormal (F : Mat PairIx) :=
  ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (F*pairState x y).trace = 1

theorem pair_trace (F : Mat PairIx) (x y : ℂ) :
    pairEv F (phase x) (phase y) = (F * pairState x y).trace := by
  simp only [pairEv,topBit,botBit,pairState,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.of_apply,on_support,mul_assoc]

/-- `fstLin` in all normalization conditions on two noisy phase calls. -/
def fstLin (F : Mat PairIx) (B : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun A := pairEv F A B
  map_add' := by
    intro u v
    simp only [pairEv,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [pairEv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- `sndLin` in all normalization conditions on two noisy phase calls. -/
def sndLin (F : Mat PairIx) (A : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun B := pairEv F A B
  map_add' := by
    intro u v
    simp only [pairEv,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [pairEv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem pair_cancel {F : Mat PairIx} (h : twoNormal F) (r s : Fin 3) :
    pairEv F (pick r) (pick s) = offset s * (offset r * 1) := by
  exact coefficient (sndLin F (pick r)) (offset r * 1)
    (fun y hy => coefficient (fstLin F (phase y)) 1
      (fun x hx => (pair_trace F x y).trans (h x y hx hy)) r) s

/-- `both` is given by `(1/2 : ℂ) • (F + Fᵀ.submatrix Fin.rev Fin.rev)`. -/
def both (F : Mat PairIx) := (1/2 : ℂ) • (F + Fᵀ.submatrix Fin.rev Fin.rev)

theorem both_positive {F : Mat PairIx} (p : F.PosSemidef) :
    (both F).PosSemidef :=
  (p.add (p.transpose.submatrix Fin.rev)).smul
    (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply])

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
