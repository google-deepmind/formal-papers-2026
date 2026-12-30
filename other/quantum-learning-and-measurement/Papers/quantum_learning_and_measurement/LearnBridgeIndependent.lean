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

public import Papers.quantum_learning_and_measurement.LearnBridgeFinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint block effects on distinct independent processes

The tensor product normalization is verified even when every slot is
filled by a different deterministic process. On identical processes it
gives the transcript probabilities used by the learner.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {D : Type u} [Fintype D] [DecidableEq D] {t : ℕ}
  {Ω : Type} [Fintype Ω]

/-- `batch` is given by `Matrix.of fun v w => ∏ i, X i (v i) (w i)`. -/
def batch (X : Fin t → Mat D) : Mat (Fin t → D) :=
  Matrix.of fun v w => ∏ i, X i (v i) (w i)

omit [DecidableEq D] in
theorem batch_mul (X Y : Fin t → Mat D) :
    batch (fun i => X i * Y i) = batch X * batch Y := by
  ext v w
  simp only [batch, Matrix.mul_apply, of_apply]
  exact Fintype.prod_sum (fun i (a : D) => X i (v i) a * Y i a (w i)) |>.trans
    (sum_congr rfl fun _ _ => prod_mul_distrib)

omit [Fintype D] [DecidableEq D] in
theorem batch_star (X : Fin t → Mat D) :
    batch (fun i => (X i)ᴴ) = (batch X)ᴴ := by
  ext v w
  simp only [batch, of_apply, conjTranspose_apply, Complex.star_def, map_prod]

omit [DecidableEq D] in
theorem batch_trace (X : Fin t → Mat D) :
    Matrix.trace (batch X) = ∏ i, Matrix.trace (X i) := by
  simp only [batch, Matrix.trace, diag_apply, of_apply]
  exact (Fintype.prod_sum (fun i (a : D) => X i a a)).symm

omit [DecidableEq D] in
theorem batch_mixed {X : Fin t → Mat D} (hx : ∀ i, Mixed (X i)) : Mixed (batch X) := by
  classical
  constructor
  · let Y := fun i => CFC.sqrt (X i)
    have he : X = fun i => Y i * (Y i)ᴴ := by
      funext i
      rw [show (Y i)ᴴ = Y i from (CFC.sqrt_nonneg _).isSelfAdjoint.isHermitian.eq]
      exact (CFC.sqrt_mul_sqrt_self _ (hx i).1).symm
    rw [he, batch_mul, batch_star]
    exact (posSemidef_self_mul_conjTranspose _).nonneg
  · rw [batch_trace]
    exact prod_eq_one fun i _ => (hx i).2

omit [DecidableEq D] in
theorem batch_normalized (X : Fin t → Mat D) :
    normalized (batch X) = batch (fun i => normalized (X i)) := by
  ext v w
  simp only [normalized, invCard, Matrix.smul_apply, smul_eq_mul, batch, of_apply,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, inv_pow]

/-- `Readout.blockEffect` is given by `normalized (L.effect y)`. -/
def Readout.blockEffect (L : Readout D t Ω) (y : Ω) := normalized (L.effect y)

theorem Readout.effect_nonneg (L : Readout D t Ω) (y : Ω) : 0 ≤ L.blockEffect y := by
  rw [blockEffect, real_normalized]
  exact smul_nonneg (by positivity) (L.positive y)

theorem Readout.block_pair (L : Readout D t Ω) (X : Fin t → Mat D) (y : Ω) :
    pair (L.blockEffect y) (batch X) = mass (L.effect y) (batch (fun i => normalized (X i))) := by
  rw [blockEffect, bell_pair, batch_normalized]
  rfl

theorem Readout.identical (L : Readout D t Ω) (X : Mat D) (y : Ω) :
    pair (L.blockEffect y) (copies t X) = L.prob (normalized X) y :=
  L.block_pair (fun _ => X) y

theorem Readout.product_normalization (L : Readout (B × T × A) t Ω)
    (X : Fin t → Mat (B × T × A)) (hx : ∀ i, pre.Deterministic (X i)) :
    (∀ y, 0 ≤ pair (L.blockEffect y) (batch X)) ∧
    ∑ y, pair (L.blockEffect y) (batch X) = 1 := by
  have hm := batch_mixed (X := fun i => normalized (X i)) (fun i => (hx i).state)
  simp_rw [L.block_pair]
  refine ⟨fun y => mass_nonneg (L.positive y) hm.1, ?_⟩
  rw [← mass_sum, L.total, mass_one hm]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
