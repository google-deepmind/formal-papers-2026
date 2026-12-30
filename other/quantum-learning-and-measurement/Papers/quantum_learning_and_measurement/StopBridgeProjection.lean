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

public import Papers.quantum_learning_and_measurement.StopBridgeStarRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

variable {H : Type} [Fintype H] {ks : List ℕ}
  {P : Params p → H → ℝ} {T : Fin p → H → ℝ}

theorem centered (hr : RegularLaw (fun a θ => P θ a)) (hg : reportedGain P T = 1) :
    LocallyUnbiased (fun a θ => P θ a) (fun a i => centerReports P T i a) := by
  have he (θ : Params p) (i) :
      (∑ a, P θ a * centerReports P T i a) = reportedMean P T θ i - reportedMean P T 0 i := by
    simp only [centerReports,mul_sub,sum_sub_distrib,← Finset.sum_mul,hr.mass,one_mul]
    rfl
  rw [unbiased_iff hr]
  constructor
  · funext i
    exact (he 0 i).trans (sub_self _)
  intro i j
  have hd := HasDerivAt.fun_sum (u:=univ)
    (fun a _ => (hr.partials a j).mul_const (centerReports P T i a))
  have hm := HasDerivAt.fun_sum (u:=univ) (fun a _ => (hr.partials a j).mul_const (T i a))
  have h' : HasDerivAt (fun x : ℝ => reportedMean P T (Pi.single j x) i)
      ((1 : Matrix (Fin p) (Fin p) ℝ) i j) 0 := by
    rw [← hg,reportedGain,Matrix.of_apply]
    exact hm.differentiableAt.hasDerivAt
  simp_rw [he] at hd
  exact (hd.unique (h'.sub_const _)).trans Matrix.one_apply

theorem covariance (P : Params p → H → ℝ) (T : Fin p → H → ℝ) :
    covarianceAtZero (fun a θ => P θ a) (fun a i => T i a) = reportedCov P T := by
  ext i j
  simp only [covarianceAtZero,reportedCov,Matrix.of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.sub_apply,mul_assoc]
  rfl

theorem projection (ho : Observed ks (fun a θ => P θ a))
    (hp : 0 < p) (hg : reportedGain P T = 1) :
    ∃ v, v ⬝ᵥ v = 1 ∧ (p:ℝ)/(4 * precision p ks) ≤ v ⬝ᵥ reportedCov P T *ᵥ v := by
  obtain ⟨v,hv,hb⟩ := ho.variance hp (centered ho.bound.1 hg)
  refine ⟨v,hv,?_⟩
  have hz := (centered ho.bound.1 hg).1
  simp only [varianceAtZero,hz,sub_zero] at hb
  rw [← covariance,← variance_eq]
  exact hb

theorem isotropic_lower (ho : Observed ks (fun a θ => P θ a))
    (hp : 0 < p) (hg : reportedGain P T = 1) {c : ℝ}
    (hv : (c • 1 - reportedCov P T).PosSemidef) :
    (p:ℝ)/(4 * precision p ks) ≤ c := by
  obtain ⟨v,hu,hh⟩ := projection ho hp hg
  have h := hv.dotProduct_mulVec_nonneg v
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,hu,smul_eq_mul,mul_one] at h
  exact hh.trans (sub_nonneg.mp h)

end Star
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
