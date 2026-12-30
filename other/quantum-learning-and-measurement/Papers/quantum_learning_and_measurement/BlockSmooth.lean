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

public import Papers.quantum_learning_and_measurement.BlockAdaptive
public import Papers.quantum_learning_and_measurement.BlockScores

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Smooth transcript probabilities

Use the positive tester representation proved for stopped circuits. Its
action on the finite product gives a smooth extension of the likelihood
to the ambient matrix space.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block


theorem Wires.power_smooth {D I A : Type*} [Fintype D] [DecidableEq D] [Fintype I]
    [CStarAlgebra A] (w : Wires I D A) : ContDiff ℝ 1 w.power := by
  classical
  suffices h : ∀ s, ContDiff ℝ 1 (fun X => w.pack s (fun _ => X)) from h univ
  intro s
  induction s using Finset.induction with
  | empty => simp only [Wires.pack_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp_rw [w.pack_insert hi]
    let f := LinearMap.toContinuousLinearMap
      ((w.put i).toAlgHom.toLinearMap.restrictScalars ℝ)
    exact f.contDiff.mul ih

theorem Split.base_smooth {d D : Type*} [Fintype d] [DecidableEq d] [Fintype D]
    [DecidableEq D] (s : Split D d) : ContDiff ℝ 1 s.base := by
  let f := LinearMap.toContinuousLinearMap (s.signed.restrictScalars ℝ)
  exact contDiff_const.add f.contDiff

universe u v

namespace Last

open Lower Registers

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] [Fintype M] [DecidableEq M]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Ω I : Type v} [Fintype Ω] [Fintype I] [DecidableEq I]

namespace BlockRun

variable (r : BlockRun Ω I B P M)

/-- `prob` is given by `(r.readout y fun _ => (split P (halves B)).base H).re`. -/
def prob (H : Mat (Half B × P)) (y : Ω) : ℝ :=
  (r.readout y fun _ => (split P (halves B)).base H).re

theorem smooth (y : Ω) : ContDiff ℝ 1 (fun H => r.prob H y) := by
  let w := wires I (B × P)
  let s := split P (halves B)
  let F := LinearMap.toContinuousLinearMap ((r.test.effect y).toLinearMap.restrictScalars ℝ)
  have h : ContDiff ℝ 1 (fun H => (r.test.effect y (w.power (s.base H))).re) :=
    Complex.reCLM.contDiff.comp (F.contDiff.comp (w.power_smooth.comp s.base_smooth))
  simp only [w, Wires.power, packed, test_eq] at h
  exact h

theorem local_law (H : Mat (Half B × P)) (ha : Admissible H)
    (q : Coordinates (Half B × P) κ) :
    AtPoint q r.prob H (r.experiment H ha q) where
  base := funext (r.p H ha q)
  paths y a z := by
    rw [law, prob]
    have he : (split P (halves B)).base (H + (z / Real.sqrt 2) • q.H a) =
        line H (q.H a) z := by
      rw [Split.base, map_add, ← Complex.coe_smul, map_smul, Complex.coe_smul, ← add_assoc]
      rfl
    rw [he]

end BlockRun

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
