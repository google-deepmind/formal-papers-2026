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

public import Papers.arxiv_2610_02983.Spatial.FiniteHalfspaceRegularity
public import Papers.arxiv_2610_02983.Spatial.WeakProduct
public import Papers.arxiv_2610_02983.Continuous.FormAssociated

/-! Bounded nonnegative perturbations and the Dirichlet graph estimate in Remark A.1. -/

public noncomputable section

open MeasureTheory

namespace Papers.arxiv_2610_02983.CoerciveForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (a : CoerciveForm H V) (P : H →L[ℝ] H)
  (hs : ∀ x y, inner ℝ (P x) y = inner ℝ (P y) x)
  (hp : ∀ x, 0 ≤ inner ℝ (P x) x)

/-- The coercive form perturbed by a bounded nonnegative symmetric operator. -/
@[expose] def positivePerturbation : CoerciveForm H V where
  embed := a.embed
  injective := a.injective
  dense := a.dense
  form := a.form + ((innerSL ℝ).bilinearComp (P.comp a.embed) a.embed : V →L[ℝ] V →L[ℝ] ℝ)
  symmetric u v := congrArg₂ (· + ·) (a.symmetric u v) (hs _ _)
  coercive := by
    obtain ⟨c, hc, h⟩ := a.coercive
    exact ⟨c, hc, fun u ↦ (h u).trans (le_add_of_nonneg_right (hp _))⟩

/-- The variational operator of the perturbed form is the old operator plus the perturbation,
on precisely the original operator domain. -/
theorem positivePerturbation_isAssociated :
    (a.positivePerturbation P hs hp).IsAssociated
      (a.operator + P.toLinearMap.comp a.domain.subtype) := by
  intro x f
  constructor
  · rintro ⟨z, rfl, rfl⟩
    refine ⟨a.energy z, a.embed_energy z, ?_⟩
    intro w
    change a.form (a.energy z) w + inner ℝ (P (a.embed (a.energy z))) (a.embed w) =
      inner ℝ (a.operator z + P (z : H)) (a.embed w)
    rw [← a.operator_test, a.embed_energy, inner_add_left]
  · rintro ⟨u, hu, h⟩
    change a.embed u = x at hu
    have horig (w : V) : a.form u w = inner ℝ (f - P x) (a.embed w) := by
      specialize h w
      change a.form u w + inner ℝ (P (a.embed u)) (a.embed w) = inner ℝ f (a.embed w) at h
      rw [hu] at h
      rw [inner_sub_left]
      linarith
    refine ⟨a.domainElement u (f - P x) horig, hu, ?_⟩
    change a.operator (a.domainElement u (f - P x) horig) + P (a.embed u) = f
    rw [a.operator_domainElement, hu, sub_add_cancel]

/-- A bounded positive perturbation preserves the variational operator domain. -/
theorem positivePerturbation_domain :
    (a.positivePerturbation P hs hp).domain = a.domain :=
  ((a.positivePerturbation_isAssociated P hs hp).domain_eq _).symm

/-- On the common domain the perturbed variational operator acts as the sum. -/
theorem positivePerturbation_operator (z : (a.positivePerturbation P hs hp).domain) :
    (a.positivePerturbation P hs hp).operator z =
      a.operator ⟨(z : H), a.positivePerturbation_domain P hs hp ▸ z.property⟩ + P (z : H) := by
  let q := a.positivePerturbation P hs hp
  let x : a.domain := ⟨(z : H), a.positivePerturbation_domain P hs hp ▸ z.property⟩
  have graph := (a.positivePerturbation_isAssociated P hs hp (z : H) _).mp
    ⟨x, rfl, rfl⟩
  obtain ⟨y, hy, hf⟩ := (q.operator_isAssociated (z : H) _).mpr graph
  exact (congrArg q.operator (Subtype.ext hy)).symm.trans hf

include hp in
/-- Positive bounded perturbations control the original operator in its homogeneous graph norm. -/
theorem positivePerturbation_graph_bound :
    ∃ C > (0 : ℝ), ∀ z : a.domain, ‖a.operator z‖ ≤ C * ‖a.operator z + P (z : H)‖ := by
  obtain ⟨c, hc, hb⟩ := a.coercive
  let K := ‖a.embed‖ ^ 2 / c
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) hc.le
  refine ⟨1 + ‖P‖ * K, by positivity, ?_⟩
  intro z
  let e := a.energy z
  let f := a.operator z + P (z : H)
  have he : a.embed e = (z : H) := a.embed_energy z
  have hz : ‖(z : H)‖ ≤ ‖a.embed‖ * ‖e‖ := he ▸ a.embed.le_opNorm e
  have hf : c * ‖e‖ * ‖e‖ ≤ (‖f‖ * ‖a.embed‖) * ‖e‖ := by
    calc
      _ ≤ a.form e e := hb e
      _ ≤ inner ℝ f (z : H) := by
        rw [← a.operator_test, he]
        change _ ≤ inner ℝ (a.operator z + P (z : H)) (z : H)
        rw [inner_add_left]
        exact le_add_of_nonneg_right (hp _)
      _ ≤ ‖f‖ * ‖(z : H)‖ := real_inner_le_norm _ _
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have henergy : c * ‖e‖ ≤ ‖f‖ * ‖a.embed‖ := by
    rcases eq_or_lt_of_le (norm_nonneg e) with h | h
    · rw [← h, mul_zero]; positivity
    · exact le_of_mul_le_mul_right hf h
  have hzK : ‖(z : H)‖ ≤ K * ‖f‖ := by
    apply hz.trans
    calc
      _ ≤ ‖a.embed‖ * (‖f‖ * ‖a.embed‖ / c) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by simpa [mul_comm] using henergy))
          (norm_nonneg _)
      _ = _ := by unfold K; ring
  calc
    ‖a.operator z‖ = ‖f - P (z : H)‖ := by simp [f]
    _ ≤ ‖f‖ + ‖P (z : H)‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖P‖ * (K * ‖f‖) :=
      add_le_add_right ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hzK (norm_nonneg _))) _
    _ = _ := by ring

/-- An elliptic graph estimate into a stronger space survives a bounded positive perturbation. -/
theorem positivePerturbation_regular {U : Type*} [NormedAddCommGroup U] (value : U → H)
    (lift : a.domain → U) (hlift : ∀ x, value (lift x) = (x : H))
    (hreg : ∃ R > (0 : ℝ), ∀ x : a.domain, ‖lift x‖ ≤ R * ‖a.operator x‖) :
    ∃ C > (0 : ℝ), ∀ z : (a.positivePerturbation P hs hp).domain, ∃ u : U,
      value u = (z : H) ∧ ‖u‖ ≤ C * ‖(a.positivePerturbation P hs hp).operator z‖ := by
  obtain ⟨R, hR, hr⟩ := hreg
  obtain ⟨K, hK, hk⟩ := a.positivePerturbation_graph_bound P hp
  refine ⟨R * K, mul_pos hR hK, ?_⟩
  intro z
  let x : a.domain := ⟨(z : H), a.positivePerturbation_domain P hs hp ▸ z.property⟩
  refine ⟨lift x, hlift x, ?_⟩
  rw [a.positivePerturbation_operator P hs hp, mul_assoc]
  exact (hr x).trans (mul_le_mul_of_nonneg_left (hk x) hR.le)

end Papers.arxiv_2610_02983.CoerciveForm

namespace Papers.arxiv_2610_02983.BoundedMultiplier

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Multiplication by an almost everywhere nonnegative real potential has a nonnegative
quadratic form on the real spatial `L²` space. -/
theorem map_inner_nonnegative (b : BoundedMultiplier ν) (hb : ∀ᵐ x ∂ν, 0 ≤ b.value x)
    (u : Lp ℝ 2 ν) : 0 ≤ inner ℝ (b.map u) u := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [b.map_ae u, hb] with x hu hx
  rw [hu, real_inner_smul_left]
  exact mul_nonneg hx (real_inner_self_nonneg)

end Papers.arxiv_2610_02983.BoundedMultiplier

namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)}

/-- The exact Dirichlet form plus the `L²` pairing of the actual multiplication operator. -/
@[expose] def dirichletPositivePotential (hS : IsOpen S) (hd : 0 < d)
    (hSbdd : Bornology.IsBounded S)
    (b : BoundedMultiplier (volume.restrict S)) (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x) :
    CoerciveForm (Lp ℝ 2 (volume.restrict S)) (DirichletEnergy S) :=
  (boundedDirichletOriginalForm hS hd hSbdd).model.positivePerturbation b.continuousLinearMap
    (fun u v ↦ (b.inner_map_left u v).trans (real_inner_comm _ _)) (b.map_inner_nonnegative hb)

/-- The perturbed form is exactly the Dirichlet gradient pairing plus the potential pairing. -/
theorem dirichletPositivePotential_apply (hS : IsOpen S) (hd : 0 < d)
    (hSbdd : Bornology.IsBounded S)
    (b : BoundedMultiplier (volume.restrict S)) (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x)
    (u v : DirichletEnergy S) :
    (dirichletPositivePotential hS hd hSbdd b hb).form u v =
      inner ℝ (dirichletGradient S u) (dirichletGradient S v) +
      inner ℝ (b.map (conformingEmbed (m := 1) (S := S) (dirichletSubspace S) u))
        (conformingEmbed (m := 1) (S := S) (dirichletSubspace S) v) := rfl

private theorem dirichletPositivePotential_domain (hS : IsOpen S) (hd : 0 < d)
    (hSbdd : Bornology.IsBounded S) (b : BoundedMultiplier (volume.restrict S))
    (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x) :
    (dirichletPositivePotential hS hd hSbdd b hb).domain =
      (boundedDirichletOriginalForm hS hd hSbdd).model.domain := by
  unfold dirichletPositivePotential
  exact (boundedDirichletOriginalForm hS hd hSbdd).model.positivePerturbation_domain
    b.continuousLinearMap (fun u v ↦ (b.inner_map_left u v).trans (real_inner_comm _ _))
    (b.map_inner_nonnegative hb)

private theorem dirichletPositivePotential_regular (hS : IsOpen S) (hd : 0 < d)
    (hSbdd : Bornology.IsBounded S) (b : BoundedMultiplier (volume.restrict S))
    (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x)
    (hD : (boundedDirichletOriginalForm hS hd hSbdd).model.domain ≤
      sobolevSubspace d 2 (volume.restrict S) S)
    (hreg : ∃ R > (0 : ℝ), ∀ z : (boundedDirichletOriginalForm hS hd hSbdd).model.domain,
      ‖domainSobolevJet hS (ae_restrict_mem hS.measurableSet) hD z‖ ≤
      R * ‖(boundedDirichletOriginalForm hS hd hSbdd).model.operator z‖) :
    let Q := dirichletPositivePotential hS hd hSbdd b hb
    ∃ C > (0 : ℝ), ∀ z : Q.domain, ∃ u : WeakSobolevJet d 2 (volume.restrict S) S,
      WeakSobolevJet.value u = (z : Lp ℝ 2 (volume.restrict S)) ∧ ‖u‖ ≤ C * ‖Q.operator z‖ := by
  apply CoerciveForm.positivePerturbation_regular _ b.continuousLinearMap _ _
    (fun u ↦ WeakSobolevJet.value u) (domainSobolevJet hS _ hD)
    (domainSobolevJet_value hS _ hD) hreg

/-- On a bounded intersection of finitely many open halfspaces with an interior point,
adding a bounded nonnegative multiplication potential preserves the Dirichlet `H²` domain
and the homogeneous elliptic estimate with the perturbed operator as the load. -/
theorem finite_halfspace_positive_potential_domain_and_graph {ι : Type*} [Finite ι]
    (hd : 0 < d) (L : ι → SpatialCoordinates d →L[ℝ] ℝ) (a : ι → ℝ)
    (hSbdd : Bornology.IsBounded {x | ∀ i, a i < L i x})
    {x₀ : SpatialCoordinates d} (h₀ : ∀ i, a i < L i x₀)
    (b : BoundedMultiplier (volume.restrict {x | ∀ i, a i < L i x}))
    (hb : ∀ᵐ x ∂volume.restrict {x | ∀ i, a i < L i x}, 0 ≤ b.value x) :
    let S := {x | ∀ i, a i < L i x}
    let Q := dirichletPositivePotential (finite_halfspace_isOpen L a) hd hSbdd b hb
    Q.domain = sobolevSubspace d 2 (volume.restrict S) S ⊓ dirichletSubspace S ∧
      ∃ C > (0 : ℝ), ∀ z : Q.domain, ∃ u : WeakSobolevJet d 2 (volume.restrict S) S,
        WeakSobolevJet.value u = (z : Lp ℝ 2 (volume.restrict S)) ∧ ‖u‖ ≤ C * ‖Q.operator z‖ := by
  constructor
  · exact (dirichletPositivePotential_domain _ hd hSbdd b hb).trans
      (finite_halfspace_dirichlet_domain_eq_h2 hd L a hSbdd h₀)
  · exact dirichletPositivePotential_regular _ hd hSbdd b hb
      (finite_halfspace_dirichlet_domain_le_h2 hd L a hSbdd h₀)
      (finite_halfspace_dirichlet_graph_estimate hd L a hSbdd h₀)

end Papers.arxiv_2610_02983
