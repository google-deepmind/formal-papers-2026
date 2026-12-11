module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.DirichletPoincare
public import Papers.arxiv_2610_02983.Section3.OriginalForm

/-! The genuine Dirichlet gradient form on H¹₀. Boundedness and symmetry
come from the actual L² gradient; coercivity is proved by Poincare. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}

theorem WeakSobolevJet.norm_zero_field (u : WeakSobolevJet d 1 (volume.restrict S) S) :
    ‖WeakSobolevJet.field 0 u‖ = ‖WeakSobolevJet.value u‖ := by
  have he : ∀ᵐ x ∂volume.restrict S,
      ‖WeakSobolevJet.field 0 u x‖ = ‖WeakSobolevJet.value u x‖ := by
    filter_upwards [derivativeComponent_ae Sym.nil (WeakSobolevJet.field 0 u)] with x hx
    change WeakSobolevJet.value u x = WeakSobolevJet.field 0 u x Sym.nil at hx
    rw [hx,Real.norm_eq_abs]
    have hh := derivativeFiber_zero_norm_sq (WeakSobolevJet.field 0 u x)
    nlinarith [norm_nonneg (WeakSobolevJet.field 0 u x),abs_nonneg
        (WeakSobolevJet.field 0 u x Sym.nil),
      sq_abs (WeakSobolevJet.field 0 u x Sym.nil)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ hx => hx.ge))

/-- The first-order conforming energy space with values in the Dirichlet subspace. -/
abbrev DirichletEnergy (S : Set (SpatialCoordinates d)) :=
  conformingHilbert (m := 1) (S := S) (dirichletSubspace S)

/-- The continuous linear map extracting the L² weak gradient of a Dirichlet energy state. -/
@[expose]
def dirichletGradient (S : Set (SpatialCoordinates d)) :
    DirichletEnergy S →L[ℝ] Lp (DerivativeFiber d 1) 2 (volume.restrict S) :=
  (WeakSobolevJet.fieldCLM 1).comp
    (SobolevHilbert.toJet.comp (conformingHilbert (m := 1) (S := S) (dirichletSubspace S)).subtypeL)

/-- The Dirichlet bilinear form given by the L² inner product of weak gradients. -/
@[expose]
def dirichletForm (S : Set (SpatialCoordinates d)) :
    DirichletEnergy S →L[ℝ] DirichletEnergy S →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (dirichletGradient S) (dirichletGradient S)

theorem dirichletForm_apply (u v : DirichletEnergy S) :
    dirichletForm S u v = inner ℝ (dirichletGradient S u) (dirichletGradient S v) := rfl

theorem dirichletForm_symmetric (u v : DirichletEnergy S) :
    dirichletForm S u v = dirichletForm S v u := by
  simp only [dirichletForm_apply]
  exact real_inner_comm _ _

theorem dirichletForm_integral (u v : DirichletEnergy S) :
    dirichletForm S u v = ∫ x, ∑ α : Sym (Fin d) 1,
      dirichletGradient S u x α * dirichletGradient S v x α ∂volume.restrict S := by
  calc
    _ = ∫ x, inner ℝ (dirichletGradient S u x) (dirichletGradient S v x)
          ∂volume.restrict S :=
      L2.inner_def (𝕜 := ℝ) (dirichletGradient S u) (dirichletGradient S v)
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem dirichletEnergy_norm_sq (u : DirichletEnergy S) :
    ‖u‖^2 = ‖conformingEmbed (m := 1) (S := S) (dirichletSubspace S) u‖^2 +
      ‖dirichletGradient S u‖^2 := by
  have hh := SobolevHilbert.norm_sq u.val
  rw [Fin.sum_univ_two,WeakSobolevJet.norm_zero_field] at hh
  exact hh

theorem dirichletForm_coercive (hS : IsOpen S) (i : Fin d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ S, |x i| ≤ R) (u : DirichletEnergy S) :
    ((2*R)^2+1)⁻¹ * ‖u‖ * ‖u‖ ≤ dirichletForm S u u := by
  have hu : SobolevHilbert.toJet u.val ∈ dirichletJetSpace S :=
    (mem_dirichletJetSpace_iff S hS _).mpr u.property
  have hp := dirichlet_poincare hS i hR0 hR _ hu
  change ‖conformingEmbed (m := 1) (S := S) (dirichletSubspace S) u‖ ≤
    2*R*‖dirichletGradient S u‖ at hp
  have hs := sq_le_sq₀ (norm_nonneg _) (show 0 ≤
    2*R*‖dirichletGradient S u‖ by positivity) |>.mpr hp
  have hk : 0 < (2*R)^2+1 := by positivity
  have hbound : ‖u‖^2 ≤ ((2*R)^2+1)*‖dirichletGradient S u‖^2 := by
    rw [dirichletEnergy_norm_sq]
    nlinarith only [hs]
  rw [dirichletForm_apply,real_inner_self_eq_norm_sq]
  have hdiv := (div_le_iff₀ hk).mpr (by nlinarith only [hbound] : ‖u‖^2 ≤
    ‖dirichletGradient S u‖^2*((2*R)^2+1))
  convert hdiv using 1; ring

/-- The coercive Dirichlet form on an open domain bounded in a specified coordinate direction. -/
def dirichletOriginalForm (hS : IsOpen S) (i : Fin d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ S, |x i| ≤ R) :
    OriginalForm (m := 1) (ν := volume.restrict S) hS (ae_restrict_mem hS.measurableSet) where
  V := dirichletSubspace S
  sobolev := dirichletSubspace_sobolev S
  closed := dirichletSubspace_closed S hS
  dense := dirichletSubspace_dense S hS
  form := dirichletForm S
  symmetric := dirichletForm_symmetric
  coercive := ⟨((2*R)^2+1)⁻¹,by positivity,dirichletForm_coercive hS i hR0 hR⟩

private theorem dirichlet_coordinate_bound_of_bounded (hb : Bornology.IsBounded S) (i : Fin d) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ S, |x i| ≤ R := by
  obtain ⟨R, hR0, hR⟩ := hb.exists_pos_norm_le
  refine ⟨R, hR0, fun x hx => ?_⟩
  exact (PiLp.norm_apply_le x i).trans (hR x hx)

private theorem dirichlet_coercivity_witness (hS : IsOpen S) (i : Fin d) (R : ℝ)
    (hR : 0 < R) (hb : ∀ x ∈ S, |x i| ≤ R) :
    ∃ c > (0 : ℝ), ∀ u : DirichletEnergy S, c * ‖u‖ * ‖u‖ ≤ dirichletForm S u u :=
  ⟨((2 * R) ^ 2 + 1)⁻¹, inv_pos.mpr (by positivity),
    dirichletForm_coercive (S := S) hS i hR.le hb⟩

theorem dirichletForm_coercive_of_bounded (hS : IsOpen S) (hd : 0 < d)
    (hb : Bornology.IsBounded S) :
    ∃ c > (0 : ℝ), ∀ u : DirichletEnergy S, c*‖u‖*‖u‖ ≤ dirichletForm S u u := by
  let i : Fin d := ⟨0, hd⟩
  exact (dirichlet_coordinate_bound_of_bounded hb i).elim fun R h =>
    dirichlet_coercivity_witness hS i R h.1 h.2

/-- The coercive Dirichlet form on a bounded open domain of positive dimension. -/
@[expose] def boundedDirichletOriginalForm (hS : IsOpen S) (hd : 0 < d)
    (hb : Bornology.IsBounded S) :
    OriginalForm (m := 1) (ν := volume.restrict S) hS (ae_restrict_mem hS.measurableSet) where
  V := dirichletSubspace S
  sobolev := dirichletSubspace_sobolev S
  closed := dirichletSubspace_closed S hS
  dense := dirichletSubspace_dense S hS
  form := dirichletForm S
  symmetric := dirichletForm_symmetric
  coercive := dirichletForm_coercive_of_bounded hS hd hb

end Papers.arxiv_2610_02983
