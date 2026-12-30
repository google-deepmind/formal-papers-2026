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

public import Papers.quantum_learning_and_measurement.ResetBridgeSupremalRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit two-dimensional repeated phase realizing any gate angle

One alternative is the identity. The other has eigenphases plus and
minus the selected angle, hence a phase separation twice that angle.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gate

/-- `point` is given by `⟨γ.k,if i then γ.s else -γ.s⟩`. -/
def point (γ : Angle) (i : Bool) : ℂ := ⟨γ.k,if i then γ.s else -γ.s⟩

theorem point_exp (γ : Angle) (i : Bool) :
    point γ i = Complex.exp ((if i then (γ.θ:ℂ) else -γ.θ)*Complex.I) := by
  cases i <;> apply Complex.ext <;> simp [point,Complex.exp_re,Complex.exp_im,Angle.k,Angle.s]

lemma point_unit (γ : Angle) (i : Bool) : star (point γ i)*point γ i = 1 := by
  cases i <;> apply Complex.ext <;> simp [point] <;> nlinarith [γ.unit]

/-- `shift` is given by `diagonal (point γ)`. -/
def shift (γ : Angle) : Mat Bool := diagonal (point γ)

theorem shift_unit (γ : Angle) : (shift γ)ᴴ * shift γ = 1 := by
  have he : (shift γ)ᴴ = diagonal (fun i => star (point γ i)) := by
    ext i j
    by_cases hi : i = j
    · subst j
      simp [shift]
    · simp [shift,diagonal_apply_ne _ hi,diagonal_apply_ne _ (Ne.symm hi)]
  rw [he,shift,diagonal_mul_diagonal]
  simp only [point_unit,diagonal_one]

/-- `qubitPhase` has type `Gate Bool` in an explicit two-dimensional repeated phase realizing any
gate angle. -/
def qubitPhase (γ : Angle) : Gate Bool :=
  ⟨1,shift γ,by simp,shift_unit γ⟩

lemma shift_trace (γ : Angle) (ρ : Mat Bool) :
    (ρ * (qubitPhase γ).minusᴴ * (qubitPhase γ).plus).trace =
      ρ true true * point γ true + ρ false false * point γ false := by
  simp [qubitPhase,shift,Matrix.trace,mul_diagonal]

theorem phase_min (γ : Angle) : IsLeast (qubitPhase γ).moduli γ.k := by
  constructor
  · refine ⟨(1/2:ℝ) • (1 : Mat Bool),PosSemidef.one.smul (by norm_num),?_,?_⟩
    · norm_num [trace_smul,trace_one,Complex.real_smul]
    · rw [shift_trace]
      have he : ((1/2:ℝ) • (1 : Mat Bool)) true true * point γ true +
          ((1/2:ℝ) • (1 : Mat Bool)) false false * point γ false = (γ.k:ℂ) := by
        apply Complex.ext <;> norm_num [point,Complex.real_smul]
        ring
      rw [he,Complex.norm_real,Real.norm_of_nonneg γ.hk]
  · rintro _ ⟨ρ,hρ,ht,rfl⟩
    rw [shift_trace]
    refine le_trans ?_ (Complex.re_le_norm _)
    have hi (i : Bool) : (ρ i i).im = 0 := by
      have hh := congrArg Complex.im (hρ.isHermitian.apply i i)
      simp only [Complex.star_def,Complex.conj_im] at hh
      linarith
    have hr := congrArg Complex.re ht
    simp [Matrix.trace] at hr
    simp [point,hi]
    linarith only [congrArg (· * γ.k) hr]

theorem phase_angle (γ : Angle) : (qubitPhase γ).angle = γ := by
  have he : (qubitPhase γ).angle.θ = γ.θ := by
    change Real.arccos (sInf (qubitPhase γ).moduli) = _
    rw [(phase_min γ).csInf_eq]
    exact Real.arccos_cos γ.nonneg (by linarith [γ.le,Real.pi_pos])
  exact Angle.mk.injEq _ _ _ _ _ _ |>.mpr he

end Gate
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
