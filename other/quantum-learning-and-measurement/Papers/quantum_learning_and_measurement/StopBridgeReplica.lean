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

public import Papers.quantum_learning_and_measurement.StopBridgeStoredMap

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p h m : ℕ} {n q : Type} [Fintype n] [DecidableEq n]
  [Fintype q] [DecidableEq q] {W : Matrix (n × q) (Direction r) ℂ}
  {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
  {u : Fin h → ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

theorem real_isometry {E F : Type} [Fintype F] [DecidableEq E]
    {M : Matrix F E ℝ} (hm : Mᵀ * M = 1) :
    (M.map Complex.ofReal)ᴴ * M.map Complex.ofReal = 1 := by
  ext i j
  have hi := congrArg Complex.ofReal (Matrix.ext_iff.mpr hm i j)
  simpa [Matrix.mul_apply,Complex.ofReal_sum,Matrix.one_apply,apply_ite Complex.ofReal] using hi

/-- Explicitly summing out reset branches gives the same law on every sensor input. -/
theorem repeated_joint (hu : Sensor f A) (hw : Wᴴ * W = 1)
    {M : Matrix (Fin h) (Direction r) ℝ} (hm : Mᵀ * M = 1) (m : ℕ) :
    ∃ J : Fin h → Mat (Slots m n), JointTester J ∧
      outputLaw J f = repeatedLaw (controlledGate W f) M m := by
  obtain ⟨_,_,_,hn,hd⟩ := repeated_transfer hu hw m
  have hh := hn.through _ (fun _ => real_isometry hm)
  refine ⟨_,hh.tester,?_⟩
  funext θ w
  rw [hidden_law]
  simp only [← Matrix.mulVec_mulVec]
  exact hd θ _ _

theorem Matches.gradient {P : (Fin p → ℝ) → Fin h → ℝ} (he : Matches u G P) :
    gradients P = G := by
  ext w i
  exact (he.diff i w).deriv

theorem Matches.sum_zero {P : (Fin p → ℝ) → Fin h → ℝ} (he : Matches u G P) (i : Fin p) :
    ∑ w, G w i = 0 := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun w _ => he.diff i w)
  simp only [he.total] at h
  exact h.unique (hasDerivAt_const _ _)

theorem Matches.null {P : (Fin p → ℝ) → Fin h → ℝ} (he : Matches u G P)
    {w : Fin h} (hz : u w = 0) (i : Fin p) : G w i = 0 := by
  apply IsLocalMin.hasDerivAt_eq_zero _ (he.diff i w)
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.single_zero,he.nominal,hz]
  exact he.positive _ _

theorem matches_joint {J : Fin h → Mat (Slots m n)} (hu : Sensor f A)
    (hm : 0 < m) (hj : JointTester J) :
    Matches (outputLaw J f 0) (gradients (outputLaw J f)) (outputLaw J f) := by
  refine ⟨output_nonneg hj,output_normalized hj hu,rfl,fun i w => ?_⟩
  exact (output_derivative hm hj hu w i).differentiableAt.hasDerivAt

theorem Replicates.joint (hu : Sensor f A) (hr : Replicates f m r u G) :
    ∃ J : Fin h → Mat (Slots m n), JointTester J ∧ Matches u G (outputLaw J f) := by
  obtain ⟨W,D,M,hw,_,hm,he⟩ := hr
  obtain ⟨J,hj,hl⟩ := repeated_joint hu hw hm m
  exact ⟨J,hj,hl.symm ▸ he⟩

theorem joint_record_iff (hu : Sensor f A) (hm : 0 < m) :
    (∃ J : Fin h → Mat (Slots m n), JointTester J ∧ Matches u G (outputLaw J f)) ↔
    (∀ w, 0 ≤ u w) ∧ (∑ w, u w = 1) ∧ (∀ i, ∑ w, G w i = 0) ∧
      ∃ ρ L, Feasible m A G (indicatorCov u) ρ L := by
  constructor
  · rintro ⟨J,hj,he⟩
    have := hj.nonempty_input hm
    refine ⟨?_,?_,he.sum_zero,?_⟩
    · rw [← he.nominal]
      exact he.positive 0
    · rw [← he.nominal]
      exact he.total 0
    · rw [← he.nominal,← he.gradient]
      exact labels_feasible hu hj hm
  · rintro ⟨hn,hs,_,ρ,L,hf⟩
    exact (hf.replicate hu hn hs rfl).joint hu

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
