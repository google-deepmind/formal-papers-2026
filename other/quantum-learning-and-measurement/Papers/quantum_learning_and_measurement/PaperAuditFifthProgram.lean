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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The fractional objective as a linear semidefinite program
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open _root_.Papers.quantum_learning_and_measurement.Phase.Stream

variable {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)]
  {X Y Z W : ∀ i, Mat (n i)} {u : ℝ}

theorem allowance_continuous (X Y : ∀ i, Mat (n i)) :
    Continuous (allowance X Y) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.sub ((continuous_rp (mid (X i) (Y i))).comp (continuous_apply i)))

/-- `projection` is given by `binaryObjective X Y v Z / allowance X Y Z`. -/
def projection (X Y : ∀ i, Mat (n i)) (v : ℂ) (Z : ∀ i, Mat (n i)) : ℝ :=
  binaryObjective X Y v Z / allowance X Y Z

/-- This affine expression is constrained to equal one by homogenization. -/
def scaleEq (X Y : ∀ i, Mat (n i)) (u : ℝ) (W : ∀ i, Mat (n i)) : ℝ :=
  7/16 * u + ∑ i, (u - rp (mid (X i) (Y i)) (W i))

theorem scaleEq_smul (X Y Z : ∀ i, Mat (n i)) (u : ℝ) :
    scaleEq X Y u (u • Z) = u * allowance X Y Z := by
  simp only [scaleEq, Pi.smul_apply, rp_smul, allowance, mul_add, Finset.mul_sum,
    mul_sub, mul_one, mul_comm u (7 / 16)]

theorem objective_at_scale (X Y Z : ∀ i, Mat (n i)) (v : ℂ) :
    binaryObjective X Y v ((allowance X Y Z)⁻¹ • Z) = projection X Y v Z := by
  rw [binaryObjective_smul, projection, div_eq_inv_mul]

variable [∀ i, DecidableEq (n i)] {V : Spaces n}

/-- One common scale and a pair of diagonal tester slices at each site. -/
def Ray (V : Spaces n) (X Y : ∀ i, Mat (n i)) (u : ℝ) (W : ∀ i, Mat (n i)) : Prop :=
  0 ≤ u ∧
  (∀ i, ∃ F G, onSlice (V i) u F ∧ onSlice (V i) u G ∧
    (fromBlocks F (W i) (W i)ᴴ G).PosSemidef) ∧
  scaleEq X Y u W = 1

omit [∀ i, DecidableEq (n i)] in
theorem Ray.positive (h : Ray V X Y u W) : 0 < u := by
  obtain ⟨hn,hb,he⟩ := h
  apply lt_of_le_of_ne hn
  intro hz
  have hw : W = 0 := by
    funext i
    obtain ⟨F,G,hf,hg,hp⟩ := hb i
    have htr : (fromBlocks F (W i) (W i)ᴴ G).trace.re = 0 := by
      rw [trace_fromBlocks, Complex.add_re, hf.1, hg.1, ← hz, zero_add]
    have hzero := trace_re_zero hp htr
    rw [← fromBlocks_zero, fromBlocks_inj] at hzero
    exact hzero.2.1
  rw [← hz, hw] at he
  simp [scaleEq] at he

theorem Ray.recover (h : Ray V X Y u W) :
    (∀ i, cross (V i) ((u⁻¹ • W) i)) ∧ u = (allowance X Y (u⁻¹ • W))⁻¹ := by
  have hp := h.positive
  obtain ⟨_,hb,he⟩ := h
  refine ⟨?_, eq_inv_of_mul_eq_one_left ?_⟩
  · intro i
    obtain ⟨F,G,hf,hg,ht⟩ := hb i
    have hc : fromBlocks F (W i) (W i)ᴴ G ∈ calibrated (V i) := by
      rw [calibrated_iff]
      exact fun P hP Q hQ => (onSlice_iff.mp hf _ hP).trans (onSlice_iff.mp hg _ hQ).symm
    have h := calibrated_testers hc ht (by rw [hf.1]; exact hp)
    rwa [hf.1] at h
  · rwa [← scaleEq_smul, smul_inv_smul₀ hp.ne']

theorem Ray.of_cross (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hz : ∀ i, cross (V i) (Z i)) :
    Ray V X Y (allowance X Y Z)⁻¹ ((allowance X Y Z)⁻¹ • Z) := by
  have hp := allowance_pos hx hy hz
  have hn := inv_nonneg.mpr hp.le
  refine ⟨hn, ?_, ?_⟩
  · intro i
    obtain ⟨F,G,hf,hg,hb⟩ := hz i
    refine ⟨_,_,hf.onSlice_smul _,hg.onSlice_smul _,?_⟩
    simpa only [Pi.smul_apply, fromBlocks_smul, conjTranspose_smul, star_trivial] using hb.smul hn
  · rw [scaleEq_smul, inv_mul_cancel₀ hp.ne']

theorem Ray.parameterization (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    Ray V X Y u W ↔
      ∃ Z, (∀ i, cross (V i) (Z i)) ∧ u = (allowance X Y Z)⁻¹ ∧ W = u • Z := by
  constructor
  · intro h
    exact ⟨_,h.recover.1,h.recover.2,(smul_inv_smul₀ h.positive.ne' W).symm⟩
  · rintro ⟨Z,hz,rfl,rfl⟩
    exact Ray.of_cross hx hy hz

theorem Ray.values (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (v : ℂ) :
    binaryObjective X Y v '' {W | ∃ u, Ray V X Y u W} =
    projection X Y v '' binarySet V := by
  ext r
  constructor
  · rintro ⟨W,⟨u,h⟩,rfl⟩
    obtain ⟨Z,hz,rfl,rfl⟩ := (Ray.parameterization hx hy).mp h
    exact ⟨Z,hz,(objective_at_scale X Y Z v).symm⟩
  · rintro ⟨Z,hz,rfl⟩
    exact ⟨_,⟨_,Ray.of_cross hx hy hz⟩,objective_at_scale X Y Z v⟩

theorem projection_continuous (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (v : ℂ) : ContinuousOn (projection X Y v) (binarySet V) := by
  have hc : Continuous (binaryObjective X Y v) :=
    Complex.continuous_re.comp (continuous_const.mul (binaryContrast_continuous X Y))
  exact hc.continuousOn.div₀ (allowance_continuous X Y).continuousOn
    (fun _ hz => (allowance_pos hx hy hz).ne')

theorem Ray.attained [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) (v : ℂ) :
    ∃ u W, Ray V X Y u W ∧
      ∀ r U, Ray V X Y r U → binaryObjective X Y v U ≤ binaryObjective X Y v W := by
  obtain ⟨Z,hz,hmax⟩ := (binarySet_compact V).exists_isMaxOn
    (binarySet_nonempty hv) (projection_continuous hx hy v)
  refine ⟨_,_,Ray.of_cross hx hy hz,?_⟩
  intro r U hu
  obtain ⟨A,ha,rfl,rfl⟩ := (Ray.parameterization hx hy).mp hu
  rw [objective_at_scale, objective_at_scale]
  exact isMaxOn_iff.mp hmax A ha

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
