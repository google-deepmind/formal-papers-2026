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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorMajority

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

/-- `region` is given by `closure {x | x ∈ box κ h ∧ amp s q h x ≠ 0}`. -/
def region (s : Split D d) (q : Coordinates d κ) (h : ℝ) :=
  closure {x | x ∈ box κ h ∧ amp s q h x ≠ 0}

/-- `matrix` is given by `1 + perturb s q x`. -/
def matrix (s : Split D d) (q : Coordinates d κ) (x : κ → ℝ) :=
  1 + perturb s q x

theorem matrix_eq (s : Split D d) (q : Coordinates d κ) (x : κ → ℝ) :
    matrix s q x = s.base (coord q x) := rfl

theorem matrix_cont (s : Split D d) (q : Coordinates d κ) :
    Continuous (matrix s q) := continuous_const.add (perturb _ _).continuous

theorem matrix_self (s : Split D d) (q : Coordinates d κ) (x : κ → ℝ) :
    IsSelfAdjoint (matrix s q x) := (IsSelfAdjoint.one _).add (perturb_self _ _ _)

theorem region_box (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    region s q h ⊆ box κ h :=
  closure_minimal (fun _ hx => hx.1) isClosed_Icc

theorem region_compact (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    IsCompact (region s q h) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (region_box _ _ _)

theorem region_nonempty (s : Split D d) (q : Coordinates d κ) (hh : 0 < h) :
    (region s q h).Nonempty := by
  refine ⟨0, subset_closure ?_⟩
  refine ⟨mem_box.mpr (fun i => by simpa using hh.le), ?_⟩
  have hc : cut s q h 0 = 1 := by norm_num [cut]
  rw [amp,hc,mul_one,root]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp [wave,Real.sqrt_ne_zero'.mpr hh]

variable [Nonempty D]
theorem region_bound (hh : 0 < h) (hx : x ∈ region s q h) :
    ‖perturb s q x‖ ≤ 2 * radius (Fintype.card D) h :=
  closure_minimal (s := {z | z ∈ box κ h ∧ amp s q h z ≠ 0}) (t := {z | ‖perturb s q z‖ ≤ 2 *
      radius (Fintype.card D) h})
    (fun _ hz => cut_support hh (right_ne_zero_of_mul hz.2))
    (isClosed_le (perturb s q).continuous.norm continuous_const) hx

theorem region_physical (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) (hx : x ∈ region s q h) :
    Admissible (coord q x) :=
  ⟨coord_self q x,(perturb_norm hs q x).symm.le.trans ((region_bound hh hx).trans hr)⟩

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
