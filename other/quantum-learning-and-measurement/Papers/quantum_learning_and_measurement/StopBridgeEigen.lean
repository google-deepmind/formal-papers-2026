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

public import Papers.quantum_learning_and_measurement.StopBridgeLayout
public import Papers.quantum_learning_and_measurement.CombFactorGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous response covectors of two pure inputs

Extremizing in a direction uses actual eigenvectors of the centered
sensor generator. The same two inputs determine the derivatives in
every other direction as well.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open CombFactor StopHull.Unitary
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Gate

variable (a : Gate E)

/-- Abbreviation for `{u : Ket a.space // ‖u‖ = 1}`. -/
abbrev Probe := {u : Ket a.space // ‖u‖ = 1}
/-- Abbreviation for `Bool → a.Probe`. -/
abbrev Pair := Bool → a.Probe

/-- `expect` is given by `star u.val.ofLp ⬝ᵥ (a.G v *ᵥ u.val.ofLp)`. -/
def expect (u : a.Probe) (v : E) :=
  star u.val.ofLp ⬝ᵥ (a.G v *ᵥ u.val.ofLp)

theorem probe_unit (u : a.Probe) : star u.val.ofLp ⬝ᵥ u.val.ofLp = 1 := by
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,
    u.property]
  simp

theorem bounds (u : a.Probe) (v : E) :
    (low (a.hermitian v) : ℂ) ≤ a.expect u v ∧ a.expect u v ≤ (high (a.hermitian v) : ℂ) := by
  obtain ⟨hl,hh⟩ := spectral_bounds (a.hermitian v)
  have h₁ := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl)).dotProduct_mulVec_nonneg u.val.ofLp
  have h₂ := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)).dotProduct_mulVec_nonneg u.val.ofLp
  simp only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    a.probe_unit,Complex.real_smul,mul_one,sub_nonneg] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem expect_real (u : a.Probe) (v : E) : ((a.expect u v).re : ℂ) = a.expect u v := by
  have hi := (a.bounds u v).1.2
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi.symm)

/-- `eigenProbe` is given by `⟨(a.hermitian v).eigenvectorBasis i, (a.hermitian
v).eigenvectorBasis.orthonormal.norm_eq_one i⟩`. -/
def eigenProbe (v : E) (i : a.space) : a.Probe :=
  ⟨(a.hermitian v).eigenvectorBasis i,
    (a.hermitian v).eigenvectorBasis.orthonormal.norm_eq_one i⟩

theorem expect_eigen (v : E) (i : a.space) :
    a.expect (a.eigenProbe v i) v = ((a.hermitian v).eigenvalues i : ℂ) := by
  have hh := (a.hermitian v).mulVec_eigenvectorBasis i
  change a.G v *ᵥ (a.eigenProbe v i).val.ofLp =
    (a.hermitian v).eigenvalues i • (a.eigenProbe v i).val.ofLp at hh
  rw [expect,hh,dotProduct_smul,a.probe_unit,Complex.real_smul,mul_one]

variable [FiniteDimensional ℝ E]

/-- `slope` in simultaneous response covectors of two pure inputs. -/
def slope (u : a.Probe) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (a.expect u v).re
      map_add' := by
        intro v w
        simp only [expect,G,generator,map_add,Matrix.mul_add,smul_add,add_mulVec,
          dotProduct_add,Complex.add_re]
      map_smul' := by
        intro r v
        simp only [expect,G,generator,map_smul,Matrix.mul_smul,smul_comm Complex.I r,
          smul_mulVec,dotProduct_smul,Complex.smul_re,RingHom.id_apply] }

/-- `gain` is given by `a.slope (u false) - a.slope (u true)`. -/
def gain (u : a.Pair) : E →L[ℝ] ℝ := a.slope (u false) - a.slope (u true)

theorem slope_coe (u : a.Probe) (v : E) : (a.slope u v : ℂ) = a.expect u v :=
  a.expect_real u v

theorem gain_le (u : a.Pair) (v : E) : a.gain u v ≤ a.width v := by
  exact sub_le_sub (a.bounds (u false) v).2.1
    (a.bounds (u true) v).1.1

theorem gain_abs (u : a.Pair) (v : E) : |a.gain u v| ≤ a.width v := by
  refine abs_le.mpr ⟨neg_le.mp ?_,a.gain_le u v⟩
  change -(a.slope (u false) v - a.slope (u true) v) ≤ _
  rw [neg_sub]
  exact a.gain_le (fun b => u (!b)) v

theorem extremes (v : E) : ∃ u : a.Pair, a.gain u v = a.width v := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (a.hermitian v).eigenvalues
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (a.hermitian v).eigenvalues
  refine ⟨fun b => if b then a.eigenProbe v j else a.eigenProbe v i,?_⟩
  apply Complex.ofReal_injective
  simp [gain, width,spread,low,high,hi,hj,slope_coe,expect_eigen]

end Gate


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
