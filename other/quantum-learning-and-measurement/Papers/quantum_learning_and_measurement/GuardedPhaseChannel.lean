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

public import Papers.quantum_learning_and_measurement.GuardedPhaseFrame
public import Papers.quantum_learning_and_measurement.UnitaryChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The phase channel in scaled Choi coordinates

The full channel index is (output,input). On the two coordinates
(0,0) and (1,1) the unscaled Choi matrix is a correlation matrix.
The scaled version multiplies this by the output dimension, as in
the general process normalization. Testers still have to normalize
on every channel, including those outside this two-coordinate support.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open Phase.Metrology (variations differences)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- Abbreviation for `Fin 2`. -/
abbrev Q := Fin 2
/-- Abbreviation for `Q × Q`. -/
abbrev Wire := Q × Q
/-- Abbreviation for `outputKernel Q`. -/
abbrev channelSpace := outputKernel Q

/-- `noise` is given by `(1-v^2)/v^2`. -/
def noise (v : ℝ) := (1-v^2)/v^2

/-- `Valid` is given by `0 < v ∧ v < 1`. -/
def Valid (v : ℝ) : Prop := 0 < v ∧ v < 1

variable {v : ℝ}

theorem noise_pos (hv : Valid v) : 0 < noise v :=
  div_pos (by nlinarith only [hv.1,hv.2]) (sq_pos_of_pos hv.1)

theorem noise_identity (hv : Valid v) : (noise v + 1)⁻¹ = v^2 := by
  have := hv.1
  unfold noise
  field_simp
  ring

theorem channel_traceless : traceless channelSpace := by
  intro X hx
  change traceOut X = 0 at hx
  rw [← foldTrace,hx,trace_zero,Complex.zero_re]

/-- Embed a two-by-two core at the two equal output-input indices. -/
def embed (A : Mat Q) : Mat Wire :=
  Matrix.of fun i j => if i.1 = i.2 then (if j.1 = j.2 then A i.1 j.1 else 0) else 0

/-- `scaled` is given by `(2 : ℝ) • embed A`. -/
def scaled (A : Mat Q) := (2 : ℝ) • embed A
/-- `scaledAmp` is given by `(√2 : ℝ) • embed A`. -/
def scaledAmp (A : Mat Q) := (√2 : ℝ) • embed A

theorem embed_mul (A B : Mat Q) : embed A * embed B = embed (A*B) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i = j <;> by_cases h' : k = l <;>
    simp [embed,Matrix.mul_apply,Fintype.sum_prod_type,h,h']

theorem embed_adj (A : Mat Q) : (embed A)ᴴ = embed Aᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i = j <;> by_cases h' : k = l <;> simp [embed,h,h']

theorem scaled_add (A B : Mat Q) : scaled (A+B) = scaled A + scaled B := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i = j <;> by_cases h' : k = l <;> simp [scaled,embed,h,h']

theorem scaled_smul (x : ℝ) (A : Mat Q) : scaled (x • A) = x • scaled A := by
  unfold scaled
  rw [smul_comm x]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i = j <;> by_cases h' : k = l <;> simp [embed,h,h']

theorem scaled_adj (A : Mat Q) : (scaled A)ᴴ = scaled Aᴴ := by
  rw [scaled,conjTranspose_smul,star_trivial,embed_adj]
  rfl

theorem scaled_overlap (A B : Mat Q) :
    scaledAmp A * (scaledAmp B)ᴴ = scaled (A * Bᴴ) := by
  rw [scaledAmp,scaledAmp,Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt (by norm_num),embed_adj,embed_mul]
  rfl

theorem scaled_pos {A B : Mat Q} (he : B * Bᴴ = A) : (scaled A).PosSemidef := by
  rw [← he, ← scaled_overlap]
  exact posSemidef_self_mul_conjTranspose _

theorem scaled_trace (A : Mat Q) :
    traceOut (scaled A) = (2 : ℝ) • diagonal (fun i => A i i) := by
  ext i j : 1
  by_cases hij : i = j <;> simp [scaled,embed,traceOut,hij,eq_comm]

theorem scaled_proc {A : Mat Q} (hp : (scaled A).PosSemidef) (h : ∀ i, A i i = 1) :
    proc channelSpace (scaled A) := by
  refine ⟨hp,?_⟩
  change traceOut (scaled A - 1) = 0
  rw [foldSub,scaled_trace,traceOut_one]
  simp [h,Q,← Complex.coe_smul]

/-- `correlation` is given by `!![1,conj z; z,1]`. -/
def correlation (z : ℂ) : Mat Q := !![1,conj z; z,1]
/-- `direction` is given by `!![0,-Complex.I*v; Complex.I*v,0]`. -/
def direction (v : ℝ) : Mat Q := !![0,-Complex.I*v; Complex.I*v,0]
/-- `channel` is given by `scaled (correlation v)`. -/
def channel (v : ℝ) := scaled (correlation v)
/-- `phaseDerivative` is given by `scaled (direction v)`. -/
def phaseDerivative (v : ℝ) := scaled (direction v)

theorem direction_adj (v : ℝ) : (direction v)ᴴ = direction v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [direction]

theorem phase_hermitian (v : ℝ) : (phaseDerivative v).IsHermitian := by
  rw [Matrix.IsHermitian,phaseDerivative,scaled_adj,direction_adj]

theorem phase_mem (v : ℝ) : phaseDerivative v ∈ channelSpace := by
  change traceOut (scaled (direction v)) = 0
  have he : (fun i => direction v i i) = fun _ => 0 := by
    funext i
    fin_cases i <;> rfl
  rw [scaled_trace,he,diagonal_zero,smul_zero]

theorem phase_total (v t : ℝ) {F : Mat Wire} (hf : tester channelSpace F) :
    rp F (t • phaseDerivative v) = 0 := by
  rw [rp_smul,rp,trace_mul_comm,tester_annihilates hf (phase_hermitian v) (phase_mem v),
    Complex.zero_re,mul_zero]

/-- Every Hermitian element of the variation space is a multiple of a
difference of two deterministic processes in the affine slice. -/
theorem hermitian_variation {m : Type} [Finite m] [DecidableEq m]
    {V : Submodule ℝ (Mat m)} {A : Mat m} (hh : A.IsHermitian) (ha : A ∈ V) :
    A ∈ variations V := by
  let _ := Fintype.ofFinite m
  let t : ℝ := ‖A‖ + 1
  have ht : 0 < t := by unfold t; positivity
  have h := IsSelfAdjoint.neg_algebraMap_norm_le_self A hh
  rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff,sub_neg_eq_add] at h
  have h' : (A + t • (1 : Mat m)).PosSemidef := by
    unfold t
    rw [add_smul,one_smul,← add_assoc]
    exact h.add PosSemidef.one
  have hx := h'.smul (inv_pos.mpr ht).le
  rw [smul_add,inv_smul_smul₀ ht.ne',add_comm] at hx
  have hp : proc V (1+t⁻¹ • A) := ⟨hx,by rw [add_sub_cancel_left]; exact V.smul_mem _ ha⟩
  have hv : t⁻¹ • A ∈ variations V := Submodule.subset_span
    (show t⁻¹ • A ∈ differences V from ⟨_,hp,(add_sub_cancel_left _ _).symm⟩)
  have he := (variations V).smul_mem (t : ℂ) hv
  rwa [Complex.coe_smul,smul_inv_smul₀ ht.ne'] at he

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
