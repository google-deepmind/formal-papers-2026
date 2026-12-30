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

public import Papers.quantum_learning_and_measurement.GateTetraList
public import Papers.quantum_learning_and_measurement.PhaseDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization on deterministic tests characterizes the process slice
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


open scoped Matrix.Norms.L2Operator
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {V : Submodule ℝ (Mat I)} {X : Mat I}

lemma converse_span (hv : traceless V)
    (hn : ∀ T, tester V T → rp X T = 1)
    {A : Mat I} (ha : IsSelfAdjoint A) (hz : ∀ P, proc V P → rp P A = 0) :
    rp X A = 0 := by
  let d : ℝ := Fintype.card I
  have hd : 0 < d := by unfold d; positivity
  let c : ℝ := ‖A‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hp : (c • (1:Mat I) - A).PosSemidef := by
    apply Matrix.le_iff.mp
    have h := IsSelfAdjoint.le_algebraMap_norm_self _ ha
    rw [Algebra.algebraMap_eq_smul_one] at h
    apply h.trans
    rw [show c = ‖A‖ + 1 from rfl, add_smul, one_smul]
    exact le_add_of_nonneg_right zero_le_one
  have he : tester V ((c*d)⁻¹ • (c • (1:Mat I) - A)) := by
    apply (tester_iff (hp.smul (inv_nonneg.mpr (mul_pos hc hd).le))).mpr
    intro P hP
    rw [rp_smul,rp_sub,rp_smul,rp_one,hz P hP,sub_zero,hP.trace_re hv]
    exact inv_mul_cancel₀ (mul_pos hc hd).ne'
  have hx := hn _ (uniform_tester hv)
  change rp X (d⁻¹ • 1) = 1 at hx
  rw [rp_smul,rp_one,← div_eq_inv_mul,div_eq_iff hd.ne',one_mul] at hx
  have hf := hn _ he
  rw [rp_smul,rp_sub,rp_smul,rp_one,hx,← div_eq_inv_mul,div_eq_iff (mul_pos hc hd).ne',
      one_mul] at hf
  linarith only [hf]

theorem deterministic_of_tests (hv : traceless V) (hp : X.PosSemidef)
    (hn : ∀ T, tester V T → rp X T = 1) : proc V X := by
  have hx : X ∈ Submodule.span ℝ {P | proc V P} := by
    apply mem_span_of_rp
    intro A ha
    have hr : IsSelfAdjoint (A + Aᴴ) := by
      rw [isSelfAdjoint_iff,star_eq_conjTranspose,conjTranspose_add,conjTranspose_conjTranspose,
          add_comm]
    have he := converse_span hv hn hr (fun P h => by rw [rp_add,rp_conj h.1.isHermitian,ha P h,
        add_zero])
    rw [rp_add,rp_conj hp.isHermitian] at he
    linarith
  obtain ⟨_,P,hpP,he⟩ := scaled_proc hv hp hx
  have hu := hn _ (uniform_tester hv)
  rw [rp_smul,rp_one,← div_eq_inv_mul] at hu
  rw [hu,one_smul] at he
  rwa [he]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
