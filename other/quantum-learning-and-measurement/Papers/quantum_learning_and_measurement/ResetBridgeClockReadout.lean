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

public import Papers.quantum_learning_and_measurement.ResetBridgeClockSlope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attaining the squared-duration information and reading the phase difference
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


open QuantumLearning.GuardedPhase Phase.UnitaryMemory
namespace Precision.Clock

variable {M : ℕ} {L : Set (List ℕ)} {t : ℝ}


/-- `branch` is given by `arms (Real.sqrt (1/2)) 0 0 1`. -/
def branch := arms (Real.sqrt (1/2)) 0 0 1

lemma branch_cross : cross channelSpace branch := by
  apply arms_cross
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · norm_num

lemma branch_trace (A : Mat GuardedPhase.Q) :
    (GuardedPhase.scaled A * branch).trace = A 1 0 := by
  rw [branch,arms_trace]
  have he : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [inputAmp,rotate]
  have hi : ((↑(Real.sqrt 2) : ℂ)⁻¹)^2 = 1/2 := by rw [inv_pow,he,one_div]
  linear_combination 2*A 1 0*hi

theorem spin_read (t : ℝ) : (X t * branch).trace = spin t :=
  branch_trace _

theorem slope_read (t : ℝ) : (D t * branch).trace = Complex.I*spin t :=
  branch_trace _

theorem all_exact (M : ℕ) (t : ℝ) : jAll channelSpace M (X t) (D t) = (M:ℝ)^2 := by
  refine (all_bound M t).antisymm ?_
  obtain ⟨_,_,_,_,hj,_,_,he⟩ :=
    branch_cross.fisher_experiment M (valid t) (amplitude t) ⟨W t,centered t⟩
  have hh := he.trans (hj.fisher_le channel_traceless (valid t) (amplitude t) ⟨W t,centered t⟩)
  simpa [sScore,spin_read,slope_read,norm_mul,norm_spin] using hh

/-- `motion` is given by `(ContinuousLinearMap.id ℝ ℝ).smulRight (D 0)`. -/
def motion : ℝ →L[ℝ] Mat Wire := (ContinuousLinearMap.id ℝ ℝ).smulRight (D 0)

theorem smooth : Surface channelSpace X motion := by
  refine ⟨channel_traceless,valid,?_⟩
  intro v
  have hd : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact (show HasDerivAt X (D 0) ((0:ℝ) • v) by rw [zero_smul]; exact derivative 0).scomp
    (h := fun s : ℝ => s • v) 0 hd

theorem all_information (j : ℕ) : allInfo channelSpace X motion 1 j = duration j ^ 2 := by
  rw [allInfo,motion,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul,
    all_exact]
  rfl

theorem schedule_exact (hl : Schedules M L) : optimum channelSpace X L 1 = weight L := by
  rw [smooth.info_eq hl,funext all_information]
  rfl

theorem information_obstruction (hl : Schedules M L) (hm : 0 < M) {c : ℝ}
    (hc : c * jAll channelSpace M (X 0) (D 0) ≤ optimum channelSpace X L 1) :
    c ≤ weight L/(M:ℝ)^2 := by
  rw [all_exact,schedule_exact hl] at hc
  exact (le_div_iff₀ (by positivity)).mpr hc

end Precision.Clock
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
