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

public import Papers.quantum_learning_and_measurement.FisherDesign
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An attained design with a uniform tester floor

On the restricted domain the fixed-tester optimum equals the infimum
of linear functions of the tester. Compactness and upper semicontinuity
give an actual maximizer. Mixing in 1/500 of the uniform tester loses at
most that fraction of the unrestricted supremum.
-/

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Topology

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} {F X D : Mat n}

/-- The chosen strict lower bound on the total effect. -/
def testerFloor (n : Type*) [Fintype n] [DecidableEq n] : Mat n :=
  (1 / (500 * Fintype.card n) : ℝ) • 1

/-- `regularTests` is given by `{F | tester V F} ∩ Set.Ici (testerFloor n)`. -/
def regularTests (V : Submodule ℝ (Mat n)) : Set (Mat n) :=
  {F | tester V F} ∩ Set.Ici (testerFloor n)

/-- The regularized semidefinite program. -/
def jStar (V : Submodule ℝ (Mat n)) (X D : Mat n) : ℝ :=
  sSup (programValues (regularTests V) X D)

variable [Nonempty n]

lemma regular_posDef (hf : F ∈ regularTests V) : F.PosDef := by
  have hp : (testerFloor n).PosDef := PosDef.one.smul (by positivity)
  have hq : testerFloor n ≤ F := hf.2
  have hh := hp.add_posSemidef (Matrix.le_iff.mp hq)
  rwa [add_sub_cancel] at hh

lemma regular_mix (hv : traceless V) (hf : tester V F) :
    (499/500 : ℝ) • F + testerFloor n ∈ regularTests V := by
  refine ⟨?_,le_add_of_nonneg_left (hf.1.smul (by norm_num)).nonneg⟩
  have he : testerFloor n = (1/500 : ℝ) • (((Fintype.card n : ℝ)⁻¹) • (1 : Mat n)) := by
    rw [testerFloor, smul_smul, one_div, mul_inv, one_div]
  rw [he]
  exact hf.mix (uniform_tester hv) (by norm_num) (by norm_num) (by norm_num)

lemma regular_compact (V : Submodule ℝ (Mat n)) : IsCompact (regularTests V) := by
  apply (testers_compact V).inter_right
  exact isClosed_Ici

variable [Fintype k] {U W : Matrix n k ℂ}

/-- The lower envelope of all admissible linear costs. -/
def fixedInfo (U : Matrix n k ℂ) (D F : Mat n) : ℝ :=
  sInf {a | ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ ∧ a = 4 * rp F (W * Wᴴ)}

omit [Nonempty n] in
omit [DecidableEq n] in
theorem fixedInfo_attained (hp : F.PosDef) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ (W : Matrix n k ℂ) (H : n → Mat n), D = W * Uᴴ + U * Wᴴ ∧
      (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = F ∧
      fixedInfo U D F = oneFisher H X D ∧ oneFisher H X D = 4 * rp F (W * Wᴴ) := by
  classical
  obtain ⟨W,H,hd,hH,ht,he⟩ := optimal_at_test hp hX had
  refine ⟨W,H,hd,hH,ht,?_,he⟩
  have hl : IsLeast {a | ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ ∧
      a = 4 * rp F (W * Wᴴ)} (oneFisher H X D) := by
    refine ⟨⟨W,hd,he⟩,?_⟩
    rintro _ ⟨W',hd',rfl⟩
    have h := oneFisher_le hX hd' hH
    rwa [ht] at h
  exact hl.csInf_eq

omit [Nonempty n] [DecidableEq n] in
lemma fixedInfo_le (hp : F.PosSemidef) (hd : D = W * Uᴴ + U * Wᴴ) :
    fixedInfo U D F ≤ 4 * rp F (W * Wᴴ) := by
  apply csInf_le _ (show ∃ G : Matrix n k ℂ, D = G * Uᴴ + U * Gᴴ ∧
    4 * rp F (W * Wᴴ) = 4 * rp F (G * Gᴴ) from ⟨W,hd,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨G,_,rfl⟩
  exact mul_nonneg (by norm_num) (rp_nonneg hp (posSemidef_self_mul_conjTranspose _))

theorem fixedInfo_usc (V : Submodule ℝ (Mat n)) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    UpperSemicontinuousOn (fixedInfo U D) (regularTests V) := by
  apply upperSemicontinuousOn_iff.mpr
  intro F hf
  apply upperSemicontinuousWithinAt_iff.mpr
  intro t ht
  obtain ⟨W,_,hd,_,_,he,hh⟩ := fixedInfo_attained (regular_posDef hf) hX had
  rw [he, hh, rp_comm] at ht
  have hc : Continuous (fun G => 4 * rp (W * Wᴴ) G) := continuous_const.mul (continuous_rp _)
  have h : ∀ᶠ G in 𝓝[regularTests V] F, 4 * rp (W * Wᴴ) G < t :=
    upperSemicontinuousWithinAt_iff.mp hc.continuousWithinAt.upperSemicontinuousWithinAt t ht
  filter_upwards [h, self_mem_nhdsWithin] with G hg hG
  rw [rp_comm] at hg
  exact lt_of_le_of_lt (fixedInfo_le (regular_posDef hG).posSemidef hd) hg

/-- The regularized optimum is attained by an actual measurement. -/
theorem regular_greatest (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ H : n → Mat n, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) ∈ regularTests V ∧
      IsGreatest (programValues (regularTests V) X D) (oneFisher H X D) := by
  have hn : (regularTests V).Nonempty := ⟨_,regular_mix hv (uniform_tester hv)⟩
  obtain ⟨F,hf,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hn (regular_compact V)
    (fixedInfo_usc V hX had)
  obtain ⟨_,H,_,hH,ht,he,_⟩ := fixedInfo_attained (regular_posDef hf) hX had
  have ht' : (∑ i, H i) ∈ regularTests V := ht.symm ▸ hf
  refine ⟨H,hH,ht',?_,?_⟩
  · obtain ⟨K,Y,hp,hk⟩ := measurement_program hH X D
    exact ⟨_,ht',K,Y,hp,hk.symm⟩
  · rintro _ ⟨G,hG,K,Y,hp,rfl⟩
    obtain ⟨W,_,hd,_,_,h₁,h₂⟩ := fixedInfo_attained (regular_posDef hG) hX had
    have h := isMaxOn_iff.mp hm G hG
    rw [h₁,h₂,he] at h
    exact (program_weak hX hd hp).trans h

/-- Keeping the uniform tester label loses at most 1/500 of the supremum.
The estimate uses the minimizing velocity at the mixed tester. -/
theorem regular_fraction (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    (499/500 : ℝ) * jOne V X D ≤ jStar V X D := by
  obtain ⟨H,_,_,hmax⟩ := regular_greatest hv hX had
  rw [jStar, hmax.csSup_eq, mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 499/500)]
  apply csSup_le (oneValues_nonempty hv X D)
  rintro _ ⟨m,G,hG,ht,rfl⟩
  have hr := regular_mix hv ht
  obtain ⟨W,J,hd,hJ,hf,he⟩ := optimal_at_test (regular_posDef hr) hX had
  obtain ⟨K,Y,hp,hk⟩ := measurement_program hJ X D
  have hj : oneFisher J X D ≤ oneFisher H X D := hmax.2 ⟨_,hf.symm ▸ hr,K,Y,hp,hk.symm⟩
  have hh := oneFisher_le hX hd hG
  have hn : 0 ≤ rp (testerFloor n) (W * Wᴴ) :=
    rp_nonneg (PosSemidef.one.smul (by positivity)) (posSemidef_self_mul_conjTranspose _)
  rw [he, rp_comm, rp_add, rp_smul, rp_comm, rp_comm _ (testerFloor n)] at hj
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 499/500)]
  linarith only [hj,hh,hn]

/-- A finite-outcome design at a strictly positive total with both its exact
program value and its explicit approximation to the unrestricted optimum. -/
theorem regular_optimum (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ H : n → Mat n, (∀ i, (H i).PosSemidef) ∧ tester V (∑ i, H i) ∧
      testerFloor n ≤ ∑ i, H i ∧ oneFisher H X D = jStar V X D ∧
      (499/500 : ℝ) * jOne V X D ≤ oneFisher H X D := by
  obtain ⟨H,hH,hf,hm⟩ := regular_greatest hv hX had
  have he : jStar V X D = oneFisher H X D := hm.csSup_eq
  exact ⟨H,hH,hf.1,hf.2,he.symm,(regular_fraction hv hX had).trans_eq he⟩


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
