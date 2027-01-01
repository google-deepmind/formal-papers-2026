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

public import Papers.quantum_learning_and_measurement.FisherSLD
public import Papers.quantum_learning_and_measurement.FisherResidue

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The single-copy measurement program

Testing a feasible block against an amplitude Gram gives weak duality.
A shift by a small multiple of the identity allows the fixed-tester
spectral optimum to bound even a singular test, with no limit of
logarithmic derivatives needed.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] {X D F K Y : Mat n}

/-- The objective of the one-copy block program. -/
def firstObjective (X D K Y : Mat n) : ℝ := 2 * rp D K - rp X Y

variable [Fintype k] {U W : Matrix n k ℂ}

/-- Weak duality holds for every total, also singular and unnormalized. -/
theorem program_weak (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hp : (fromBlocks F K K Y).PosSemidef) :
    firstObjective X D K Y ≤ 4 * rp F (W * Wᴴ) := by
  have h := rp_nonneg hp (gram_block U ((-2 : ℝ) • W))
  rw [rp_blocks, conjTranspose_mul, conjTranspose_conjTranspose] at h
  simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, rp_smul] at h
  rw [firstObjective, rp_comm D, rp_comm X, hX, hD, rp_add]
  linarith only [h]

variable [DecidableEq n] [Nonempty n] {V : Submodule ℝ (Mat n)}

omit [Fintype k] [Nonempty n] in
lemma flat_of_tester (hf : tester V F) : F ∈ flatTests V := by
  intro P hP
  rw [hf.rp_eq hP, hf.rp_eq (proc_one _)]

omit [Fintype k] [Nonempty n] in
lemma scaled_tester (hf : F ∈ flatTests V) (hp : F.PosSemidef)
    (ht : 0 < F.trace.re) : tester V (F.trace.re⁻¹ • F) := by
  apply (tester_iff (hp.smul (inv_pos.mpr ht).le)).mpr
  intro P hP
  rw [rp_smul, hf P hP, rp_one_left, inv_mul_cancel₀ ht.ne']

theorem positive_cost_bound (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hf : F ∈ flatTests V) (hp : F.PosDef) :
    ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ ∧
      4 * rp F (W * Wᴴ) ≤ F.trace.re * jOne V X D := by
  have ht := (Complex.pos_iff.mp hp.trace_pos).1
  have hs := scaled_tester hf hp.posSemidef ht
  obtain ⟨W,H,hD,hG,he,hv⟩ := optimal_at_test (hp.smul (inv_pos.mpr ht)) hX had
  have ht' : tester V (∑ i, H i) := he.symm ▸ hs
  have h := oneFisher_le_jOne hX hD hG ht'
  rw [hv, rp_comm, rp_smul, rp_comm, mul_left_comm, inv_mul_le_iff₀ ht] at h
  exact ⟨W,hD,h⟩

/-- An arbitrary feasible block has objective bounded by its normalization
times the information supremum, including at zero normalization. -/
theorem scaled_program_bound (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hf : F ∈ flatTests V) (hp : (fromBlocks F K K Y).PosSemidef) :
    firstObjective X D K Y ≤ F.trace.re * jOne V X D := by
  have h (t : ℝ) (ht : 0 < t) :
      firstObjective X D K Y ≤
        (F.trace.re + t * Fintype.card n) * jOne V X D := by
    have h₁ := (flatTests V).add_mem hf ((flatTests V).smul_mem t (flatTests_one hv))
    have h₂ : (F + t • 1).PosDef := by
      rw [add_comm]
      exact (PosDef.one.smul ht).add_posSemidef (psd_corner_left hp)
    obtain ⟨W,hD,hw⟩ := positive_cost_bound hX had h₁ h₂
    have hn := rp_nonneg (PosSemidef.one.smul ht.le) (posSemidef_self_mul_conjTranspose W)
    rw [trace_add, trace_smul, trace_one, Complex.add_re, Complex.smul_re, smul_eq_mul,
      Complex.natCast_re, rp_comm, rp_add, rp_comm, rp_comm _ (t • (1 : Mat n))] at hw
    linarith only [program_weak hX hD hp,hn,hw]
  obtain ⟨W,hD⟩ := had
  have hj := jOne_nonneg hv hX hD
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := ε / ((Fintype.card n : ℝ) * jOne V X D + 1)
  have ht : 0 < t := by unfold t; positivity
  have he : t * ((Fintype.card n : ℝ) * jOne V X D + 1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [h t ht,he,ht]

theorem program_bound (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hf : tester V F) (hp : (fromBlocks F K K Y).PosSemidef) :
    firstObjective X D K Y ≤ jOne V X D := by
  have h := scaled_program_bound hv hX had (flat_of_tester hf) hp
  rwa [hf.trace, Complex.one_re, one_mul] at h


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
