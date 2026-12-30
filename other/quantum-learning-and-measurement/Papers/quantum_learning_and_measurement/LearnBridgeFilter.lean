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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirections
public import Papers.quantum_learning_and_measurement.LearnBridgeLaplace
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From unitary rotations to positive filters

On any projection the tensor action of an amplitude is polynomial.
Unitary covariance on the entire circle therefore gives commutation
for arbitrary complex amplitudes, including real exponential tilts.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {t l : ℕ} {Q : Mat D}

private theorem phases : {z : ℂ | Complex.normSq z = 1}.Infinite := by
  intro hf
  apply Set.Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one)
  apply (hf.image Complex.re).subset
  intro x hx
  refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, ?_, rfl⟩
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  change Complex.normSq ⟨x, Real.sqrt (1 - x ^ 2)⟩ = 1
  rw [Complex.normSq_mk, Real.mul_self_sqrt h]
  ring

theorem commute_filter {M : Mat (Fin t → D)}
    (h : ∀ z : ℂ, Complex.normSq z = 1 → Commute M (copies t (turn Q z))) (z : ℂ) :
    Commute M (copies t (turn Q z)) := by
  let F := fun i j : Fin t → D => ∏ k,
    (Polynomial.C ((1 : Mat D) (i k) (j k)) +
      (Polynomial.X - 1) * Polynomial.C (Q (i k) (j k)))
  have hf (i j : Fin t → D) (a : ℂ) :
      Polynomial.eval a (F i j) = copies t (turn Q a) i j := by
    change Polynomial.evalRingHom a (F i j) = _
    simp only [F, map_prod, map_add, map_mul, map_sub, map_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      copies_apply, turn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change M * copies t (turn Q z) = copies t (turn Q z) * M
  ext i j
  let p := ∑ w, Polynomial.C (M i w) * F w j
  let q := ∑ w, F i w * Polynomial.C (M w j)
  have hh (a : ℂ) : p.eval a = q.eval a ↔
      (M * copies t (turn Q a)) i j = (copies t (turn Q a) * M) i j := by
    simp only [p, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, hf, Matrix.mul_apply]
  apply (hh z).mp
  have he : p = q := Polynomial.eq_of_infinite_eval_eq _ _ (phases.mono
    (fun a ha => (hh a).mpr (congrArg (fun A => A i j) (h a ha).eq)))
  rw [he]

theorem gramMean_comm (t l : ℕ) (hq : IsStarProjection Q) (z : ℂ) :
    Commute (gramMean D t l) (copies t (turn Q z)) :=
  commute_filter (fun _ h => gramMean_unitary t l (turn_unitary hq h)) z

theorem tilt_square {s : ℝ} (hs : s < 1) (hq : IsStarProjection Q) :
    let A := turn Q (Real.sqrt (1 - s)⁻¹)
    star A * (1 - s • Q) * A = 1 := by
  let a := Real.sqrt (1 - s)⁻¹
  have he : 1 - s • Q = turn Q (Complex.ofReal (1 - s)) := by
    rw [turn, Complex.ofReal_sub, Complex.ofReal_one, sub_right_comm, sub_self, zero_sub,
      neg_smul, Complex.coe_smul, sub_eq_add_neg]
  have h : (a : ℂ) * ↑(1 - s : ℝ) * ↑a = 1 := by
    have hs' : 0 < 1 - s := sub_pos.mpr hs
    rw [mul_right_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (inv_nonneg.mpr hs'.le),
      ← Complex.ofReal_mul, inv_mul_cancel₀ hs'.ne', Complex.ofReal_one]
  change star (turn Q (a : ℂ)) * (1 - s • Q) * turn Q (a : ℂ) = 1
  rw [turn_star hq, Complex.star_def, Complex.conj_ofReal, he, turn_mul hq, turn_mul hq, h]
  simp [turn]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
