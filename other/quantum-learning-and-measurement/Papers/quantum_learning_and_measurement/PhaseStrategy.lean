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

public import Papers.quantum_learning_and_measurement.PhaseMatrix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scaled deterministic processes and normalized effects

The variation space is a real submodule of the finite matrices. The positive
affine slice through the identity is the deterministic set. Only real
tracelessness is required. The result applies to every such slice.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real variations preserve the trace of every Hermitian element. -/
def traceless (V : Submodule ℝ (Mat n)) : Prop := ∀ U ∈ V, U.trace.re = 0

/-- Deterministic processes in the normalization with the identity in the slice. -/
def proc (V : Submodule ℝ (Mat n)) (X : Mat n) : Prop :=
  X.PosSemidef ∧ X - 1 ∈ V

/-- The single-copy tester base. -/
def tester (V : Submodule ℝ (Mat n)) (F : Mat n) : Prop :=
  F.PosSemidef ∧ ∀ X, proc V X → (X * F).trace = 1

/-- Off-diagonal blocks allowed in the phase score. -/
def cross (V : Submodule ℝ (Mat n)) (Z : Mat n) : Prop :=
  ∃ F G, tester V F ∧ tester V G ∧ (fromBlocks F Z Zᴴ G).PosSemidef

variable {V : Submodule ℝ (Mat n)} {X F G Z : Mat n}

omit [Fintype n] in
lemma proc_one (V : Submodule ℝ (Mat n)) : proc V 1 :=
  ⟨PosSemidef.one, by simp⟩

lemma proc.trace_re (hv : traceless V) (hx : proc V X) :
    X.trace.re = Fintype.card n := by
  have h := hv _ hx.2
  simpa [sub_eq_zero] using h

lemma tester.trace (hf : tester V F) : F.trace = 1 := by
  simpa using hf.2 1 (proc_one V)

lemma tester.rp_eq (hf : tester V F) (hx : proc V X) : rp X F = 1 := by
  simp [rp, hf.2 X hx]

lemma tester_iff (hf : F.PosSemidef) :
    tester V F ↔ ∀ X, proc V X → rp X F = 1 := by
  refine ⟨fun h _ hx => h.rp_eq hx, fun h => ⟨hf, fun X hx => ?_⟩⟩
  rw [← trace_re_eq hx.1 hf, h X hx, Complex.ofReal_one]

lemma uniform_tester [Nonempty n] (hv : traceless V) :
    tester V (((Fintype.card n : ℝ)⁻¹) • 1) := by
  apply (tester_iff (PosSemidef.one.smul (by positivity))).mpr
  intro X hx
  rw [rp_smul, rp_one, proc.trace_re hv hx, inv_mul_cancel₀ (by positivity)]

omit [DecidableEq n] [Fintype n] in
lemma repeated_block_psd (hf : F.PosSemidef) :
    (fromBlocks F F Fᴴ F).PosSemidef := by
  rw [hf.isHermitian.eq]
  convert hf.submatrix (Sum.elim (id : n → n) id) using 1
  ext (i|i) (j|j) <;> rfl

lemma tester.cross_self (hf : tester V F) : cross V F :=
  ⟨F, F, hf, hf, repeated_block_psd hf.1⟩

lemma cross_nonempty [Nonempty n] (hv : traceless V) :
    {Z | cross V Z}.Nonempty :=
  ⟨_, (uniform_tester hv).cross_self⟩

lemma tester.mix {a b : ℝ} (hf : tester V F) (hg : tester V G)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tester V (a • F + b • G) := by
  apply (tester_iff ((hf.1.smul ha).add (hg.1.smul hb))).mpr
  intro X hx
  rw [rp_add, rp_smul, rp_smul, hf.rp_eq hx, hg.rp_eq hx, mul_one, mul_one, hab]

lemma cross.mix {W : Mat n} {a b : ℝ} (hz : cross V Z) (hw : cross V W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    cross V (a • Z + b • W) := by
  obtain ⟨F, G, hf, hg, h⟩ := hz
  obtain ⟨F', G', hf', hg', h'⟩ := hw
  refine ⟨_, _, hf.mix hf' ha hb hab, hg.mix hg' ha hb hab, ?_⟩
  simpa only [fromBlocks_smul, fromBlocks_add, conjTranspose_add, conjTranspose_smul,
    star_trivial] using (h.smul ha).add (h'.smul hb)

omit [DecidableEq n] in
lemma rp_nonneg {E A : Mat n} (he : E.PosSemidef) (ha : A.PosSemidef) :
    0 ≤ rp E A :=
  (Complex.nonneg_iff.mp (trace_psd_mul he ha)).1

omit [DecidableEq n] in
lemma trace_adj {E : Mat n} (he : E.IsHermitian) (J : Mat n) :
    (E * Jᴴ).trace = conj (E * J).trace := by
  rw [trace_mul_comm, ← he.eq, ← conjTranspose_mul, trace_conjTranspose, he.eq,
    Complex.star_def]

omit [Fintype n] [DecidableEq n] in
lemma align (z : ℂ) : ∃ u : ℂ, u * conj u = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  refine ⟨conj z / ‖z‖, ?_, ?_⟩
  · rw [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply, div_mul_div_comm,
      Complex.conj_mul', sq, div_self (mul_ne_zero hn hn)]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn]

omit [DecidableEq n] in
lemma trace_compression {A J B E : Mat n} (he : E.PosSemidef)
    (h : (fromBlocks A J Jᴴ B).PosSemidef) (c : ℂ) :
    0 ≤ (c * conj c * (E * A).trace + c * (E * J).trace +
         conj (c * (E * J).trace) + (E * B).trace).re := by
  classical
  have h' := h.mul_mul_conjTranspose_same (fromCols (c • (1 : Mat n)) (1 : Mat n))
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_smul, Complex.star_def,
    conjTranspose_one, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
    Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul, one_mul, one_mul, add_mul,
    Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one, mul_one] at h'
  have hp := rp_nonneg he h'
  unfold rp at hp
  simp only [mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    trace_adj he.isHermitian] at hp
  rw [map_mul]
  convert hp using 2
  ring

omit [DecidableEq n] in
/-- Scalar Cauchy--Schwarz after testing both diagonal blocks with a positive effect. -/
theorem block_cauchy {A J B E : Mat n} (he : E.PosSemidef)
    (h : (fromBlocks A J Jᴴ B).PosSemidef) :
    ‖(E * J).trace‖ ^ 2 ≤ rp E A * rp E B := by
  obtain ⟨u, hu, hz⟩ := align (E * J).trace
  have hh (r : ℝ) : 0 ≤ rp E A * (r * r) + (2 * ‖(E * J).trace‖) * r + rp E B := by
    have hp := trace_compression he h (r * u)
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, hu, mul_one, mul_assoc _ u,
      hz, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at hp
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im] at hp
    unfold rp
    linarith
  have hd := discrim_le_zero hh
  unfold discrim at hd
  linarith

theorem cross.disk (hz : cross V Z) (hx : proc V X) : ‖(X * Z).trace‖ ≤ 1 := by
  obtain ⟨F, G, hf, hg, h⟩ := hz
  have hle := block_cauchy hx.1 h
  rw [hf.rp_eq hx, hg.rp_eq hx] at hle
  nlinarith


end Phase
end

end Papers.quantum_learning_and_measurement
