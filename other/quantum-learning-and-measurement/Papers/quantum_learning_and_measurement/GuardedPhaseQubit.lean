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

public import Papers.quantum_learning_and_measurement.GuardedPhaseChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two local amplitude choices for a noisy qubit phase

Write q = √(1-v²). The flat choice has overlap exactly equal to the
Hermitian unit phase derivative, at cost v²/q². The distinguished
choice uses the cheaper cost v², trading this for an imaginary diagonal
residue. The joint estimate then applies to unequal visibilities and
unequal phase velocities.
-/

open Matrix Phase Phase.Stream
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `rootAmp` is given by `!![1,0; v,q]`. -/
def rootAmp (v q : ℝ) : Mat Q := !![1,0; v,q]

/-- `flatAmp` is given by `!![0,-Complex.I; Complex.I*q,-Complex.I*v]`. -/
def flatAmp (v q : ℝ) : Mat Q :=
  !![0,-Complex.I; Complex.I*q,-Complex.I*v]

/-- `localAmp` is given by `!![-Complex.I*v,-Complex.I*q; Complex.I,0]`. -/
def localAmp (v q : ℝ) : Mat Q :=
  !![-Complex.I*v,-Complex.I*q; Complex.I,0]

variable {v q : ℝ}

theorem root_gram (h : v ^ 2 + q ^ 2 = 1) :
    rootAmp v q * (rootAmp v q)ᴴ = correlation v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rootAmp,correlation,Matrix.mul_apply,Fin.sum_univ_two]
  nlinarith only [h]

theorem flat_gram (h : v ^ 2 + q ^ 2 = 1) :
    flatAmp v q * (flatAmp v q)ᴴ = correlation v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [flatAmp,correlation,Matrix.mul_apply,Fin.sum_univ_two]
  nlinarith only [h]

theorem local_gram (h : v ^ 2 + q ^ 2 = 1) :
    localAmp v q * (localAmp v q)ᴴ = correlation (-v) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [localAmp,correlation,Matrix.mul_apply,Fin.sum_univ_two]
  nlinarith only [h]

theorem flat_overlap (hq : 0 < q) (v : ℝ) :
    (v/q) • (flatAmp v q * (rootAmp v q)ᴴ) = direction v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [direction,rootAmp,flatAmp] <;>
    field_simp
  ring

theorem local_overlap (h : v ^ 2 + q ^ 2 = 1) :
    localAmp v q * (rootAmp v q)ᴴ + rootAmp v q * (localAmp v q)ᴴ =
      (2 : ℝ) • direction 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [direction,rootAmp,localAmp] <;>
    nlinarith only [h]

theorem direction_scale (v : ℝ) : v • direction 1 = direction v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [direction,Complex.real_smul,mul_comm]

theorem channel_proc_of_sq (h : v ^ 2 + q ^ 2 = 1) : proc channelSpace (channel v) := by
  apply scaled_proc (scaled_pos (root_gram h))
  intro i
  fin_cases i <;> rfl

theorem channel_proc (hv : Valid v) : proc channelSpace (channel v) := by
  apply channel_proc_of_sq (q := √(1-v^2))
  rw [Real.sq_sqrt (by nlinarith only [hv.1,hv.2])]
  ring

theorem phase_gauges (hv : Valid v) :
    Gauges channelSpace (channel v) (phaseDerivative v) (noise v) := by
  let q := √(1-v^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by nlinarith only [hv.1,hv.2])
  have hq2 : q^2 = 1-v^2 := Real.sq_sqrt (Real.sqrt_pos.mp hq).le
  have he : v^2+q^2 = 1 := by linarith only [hq2]
  let U := scaledAmp (rootAmp v q)
  let W := (v/q) • scaledAmp (flatAmp v q)
  let L := v • scaledAmp (localAmp v q)
  have hU : channel v = U*Uᴴ := by
    rw [show U = _ from rfl,scaled_overlap,root_gram he]
    rfl
  have hW : W*Uᴴ = phaseDerivative v := by
    unfold W U
    rw [Matrix.smul_mul,scaled_overlap,← scaled_smul,flat_overlap hq]
    rfl
  have hh := phase_hermitian v
  have hm := hermitian_variation hh (phase_mem v)
  refine ⟨U,W,L,⟨hU,?_,hm,?_⟩,hW,hh,⟨hU,?_,hm,?_⟩⟩
  · have hh' := congrArg Matrix.conjTranspose hW
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hh.eq] at hh'
    rw [hW,hh',two_smul]
  · refine ⟨channel v, channel_proc hv, ?_⟩
    unfold W
    rw [Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,scaled_overlap,
      flat_gram he, smul_smul,← sq, div_pow,hq2,noise, inv_div]
    rfl
  · unfold L U
    rw [Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,scaled_overlap,
      scaled_overlap, ← smul_add,← scaled_add,local_overlap he,scaled_smul,
      smul_comm v, ← scaled_smul v, direction_scale]
    rfl
  · refine ⟨channel (-v),channel_proc_of_sq (q := q) (by rw [neg_sq,he]),?_⟩
    unfold L
    rw [Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,scaled_overlap,
      local_gram he,smul_smul,← sq,noise_identity hv,channel,Complex.ofReal_neg]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d : ι → ℝ}

/-- `phaseSpaces` is given by `fun _ => channelSpace`. -/
def phaseSpaces (ι : Type) : Spaces (fun _ : ι => Wire) := fun _ => channelSpace

/-- `lossRatios` is given by `noise (v i)`. -/
def lossRatios (v : ι → ℝ) (i : ι) := noise (v i)

/-- `nominal` is given by `channel (v i)`. -/
def nominal (v : ι → ℝ) (i : ι) := channel (v i)

/-- `velocities` is given by `d i • phaseDerivative (v i)`. -/
def velocities (v d : ι → ℝ) (i : ι) := d i • phaseDerivative (v i)

/-- The same supremum over product-normalized tests used for the
general heterogeneous list experiment. -/
def unrestricted (v d : ι → ℝ) :=
  Stream.jAll (phaseSpaces ι) (nominal v) (velocities v d)

theorem unrestricted_upper (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    unrestricted v d ≤ relaxedValue d (lossRatios v) :=
  joint_relaxed (V := phaseSpaces ι) (D := fun i => phaseDerivative (v i))
    (fun _ => channel_traceless) (fun i => channel_proc (hv i)) (fun i => phase_gauges (hv i))
    hd (fun i => noise_pos (hv i))

theorem unrestricted_factor_e (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    unrestricted v d ≤ Real.exp 1 * coherentValue d (lossRatios v)^2 :=
  (unrestricted_upper hv hd).trans (factor_e hd fun i => noise_pos (hv i))

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
