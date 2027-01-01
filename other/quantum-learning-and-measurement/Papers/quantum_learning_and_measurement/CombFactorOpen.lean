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

public import Papers.quantum_learning_and_measurement.CombFactorSquare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positivity under Hermitian perturbations

Normalize a fixed positive matrix to the identity and use the Frobenius
perturbation bound. Compactness makes the local estimates uniform over
the whole circle, including the reference point.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] [Fintype I] in
theorem posdef_limit [Finite I] {α : Type} {l : Filter α} {B : Matrix I I ℂ}
    {f : α → Matrix I I ℂ} (hp : B.PosDef) (hf : Tendsto f l (𝓝 B))
    (hh : ∀ x, (f x).IsHermitian) :
    ∀ᶠ x in l, (f x).PosDef := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨C, hc⟩ := constant_square hp.posSemidef
  have hu : IsUnit C :=
    isUnit_of_mul_isUnit_left (show IsUnit (C * Cᴴ) by rw [hc]; exact hp.isUnit)
  have hi := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hu)
  have hi' := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hu)
  let F := fun A : Matrix I I ℂ => C⁻¹ * A * (C⁻¹)ᴴ
  have hcont : Continuous F :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hB : F B = 1 := by
    unfold F
    rw [← hc, ← Matrix.mul_assoc, hi, Matrix.one_mul, ← conjTranspose_mul, hi, conjTranspose_one]
  have ht := (hcont.tendsto _).comp hf
  rw [hB] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht (1/2) (by norm_num)] with x hx
  rw [dist_eq_norm, Function.comp_apply] at hx
  have hd : Dominates (1 : Matrix I I ℂ) 1 := by rw [Dominates, one_smul, sub_self]; exact
      PosSemidef.zero
  have hh' : (F (f x)).IsHermitian := isHermitian_mul_mul_conjTranspose _ (hh x)
  have h := hd.perturb (hh'.sub Matrix.isHermitian_one) hx.le
  rw [add_sub_cancel] at h
  have h' := (h.positive (by norm_num)).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_conjTranspose C).mpr hu))
  rw [conjTranspose_conjTranspose] at h'
  unfold F at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi', Matrix.one_mul, Matrix.mul_assoc,
    ← conjTranspose_mul, hi', conjTranspose_one, Matrix.mul_one] at h'
  exact h'

theorem circle_eventually {P : ℕ → boundary → Prop}
    (h : ∀ z : boundary, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 z, P p.1 p.2) :
    ∀ᶠ L in atTop, ∀ z, P L z := by
  let _ : CompactSpace boundary := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hs := isCompact_univ.mem_prod_nhdsSet_of_forall
    (l := (atTop : Filter ℕ)) (s := {p : ℕ × boundary | P p.1 p.2}) (fun z _ => h z)
  obtain ⟨t, ht, u, hu, htu⟩ := Filter.mem_prod_iff.mp hs
  filter_upwards [ht] with L hL
  exact fun z => htu (show (L, z) ∈ t ×ˢ u from ⟨hL, subset_of_mem_nhdsSet hu (Set.mem_univ z)⟩)

omit [DecidableEq I] [Fintype I] in
theorem positive_approximants [Finite I] {M : ℂ → Matrix I I ℂ} {u : ℕ → boundary → Matrix I I ℂ}
    (hp : ∀ z ∈ boundary, (M z).PosDef) (hh : ∀ L z, (u L z).IsHermitian)
    (ht : ∀ (i j : I) (z : boundary), Tendsto (fun p : ℕ × boundary => u p.1 p.2 i j)
      (atTop ×ˢ 𝓝 z) (𝓝 (M z i j))) :
    ∀ᶠ L in atTop, ∀ z, (u L z).PosDef := by
  classical
  let _ := Fintype.ofFinite I
  apply circle_eventually
  intro z
  apply posdef_limit (f := fun p : ℕ × boundary => u p.1 p.2) (hp z z.property) _
    (fun p => hh p.1 p.2)
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i j z

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
