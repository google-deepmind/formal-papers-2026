/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOverlapMoments
public import Papers.arxiv_2612_50207.SphericalSpectrumMeasurability
public import Papers.arxiv_2612_50207.MeasurableSelection
import Mathlib.Tactic

/-! # Measurable least posterior directions and their squared overlaps -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory NormedSpace WithLp Set
open scoped RealInnerProductSpace

local notation "I[" p "," q "]" => Fin (p+1) ⊕ Fin (q+1)

theorem exists_least_selector (n p q : ℕ) (ρ : ℝ) :
    ∃ f : SphericalSample n p q → I[p,q] → ℝ, Measurable f ∧ ∀ d,
      ‖toLp 2 (f d)‖ = 1 ∧ posteriorTraceDataMatrix n p q ρ d *ᵥ f d =
        (sphericalPosteriorLowEigenvalues n p q ρ d).1 • f d := by
  classical
  let K := posteriorTraceDataMatrix n p q ρ
  let κ := fun d ↦ (sphericalPosteriorLowEigenvalues n p q ρ d).1
  have dim : 2 ≤ Fintype.card (I[p,q]) := by simp; omega
  have hK := continuous_posteriorTraceDataMatrix n p q ρ
  have hκ : Continuous κ :=
    (continuous_orderedHermitianEigenvalue ⟨Fintype.card (I[p,q])-1, by omega⟩).comp
      (hK.subtype_mk (posteriorTraceDataMatrix_hermitian n p q ρ))
  let R : Set (SphericalSample n p q × (I[p,q] → ℝ)) :=
    {z | ‖toLp 2 z.2‖ = 1 ∧ K z.1 *ᵥ z.2 = κ z.1 • z.2}
  have hR : IsClosed R := by
    simp only [R, Set.ofPred_and]
    apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    apply isClosed_eq
    · apply continuous_pi
      intro i
      simp only [mulVec, dotProduct]
      fun_prop
    · exact (hκ.comp continuous_fst).smul continuous_snd
  obtain ⟨f,hf,hs⟩ := exists_measurable_selection_of_isClosed hR
  refine ⟨f,hf,fun d ↦ hs d ?_⟩
  let h := posteriorTraceDataMatrix_hermitian n p q ρ d
  let i := posteriorLeastModeIndex (I[p,q]) dim
  refine ⟨(h.eigenvectorBasis i).ofLp,h.eigenvectorBasis.norm_eq_one _,?_⟩
  exact (h.mulVec_eigenvectorBasis i).trans (congrArg (· • (h.eigenvectorBasis i).ofLp)
    (posteriorLeastModeIndex_eigenvalue h dim))

/-- A measurable unit eigenvector at the least eigenvalue of the posterior matrix. -/
noncomputable def sphericalLeastDirection (n p q : ℕ) (ρ : ℝ) :
    SphericalSample n p q → I[p,q] → ℝ := (exists_least_selector n p q ρ).choose

theorem measurable_sphericalLeastDirection (n p q : ℕ) (ρ : ℝ) :
    Measurable (sphericalLeastDirection n p q ρ) :=
  (exists_least_selector n p q ρ).choose_spec.1

theorem sphericalLeastDirection_spec (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q) :
    ‖toLp 2 (sphericalLeastDirection n p q ρ d)‖ = 1 ∧
      posteriorTraceDataMatrix n p q ρ d *ᵥ sphericalLeastDirection n p q ρ d =
        (sphericalPosteriorLowEigenvalues n p q ρ d).1 • sphericalLeastDirection n p q ρ d :=
  (exists_least_selector n p q ρ).choose_spec.2 d

/-- The squared alignments with the two separately normalized coefficient blocks. -/
noncomputable def sphericalDirectionSquaredOverlaps {p q : ℕ} (w : I[p,q] → ℝ)
    (θ : SphericalParameters p q) : ℝ × ℝ :=
  (⟪normalize (toLp 2 (w ∘ Sum.inl)),θ.1.val⟫^2,
   ⟪normalize (toLp 2 (w ∘ Sum.inr)),θ.2.val⟫^2)

theorem measurable_directionSquaredOverlaps {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {w : Ω → I[p,q] → ℝ} (hw : Measurable w) :
    Measurable (fun z : Ω × SphericalParameters p q ↦ sphericalDirectionSquaredOverlaps (w z.1) z.2) := by
  have block {j : ℕ} (f : Fin j → I[p,q]) :
      Measurable (fun d ↦ normalize (toLp 2 (w d ∘ f))) := by
    have h : Measurable (fun d ↦ toLp 2 (w d ∘ f)) :=
      (MeasurableEquiv.toLp 2 (Fin j → ℝ)).measurable.comp
        (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hw)
    exact h.norm.inv.smul h
  have hx := block Sum.inl
  have hy := block Sum.inr
  unfold sphericalDirectionSquaredOverlaps
  exact ((continuous_inner.measurable.comp ((hx.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)))).pow_const 2).prodMk
    ((continuous_inner.measurable.comp ((hy.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))).pow_const 2)

theorem directionSquaredOverlaps_mem {p q : ℕ} (w : I[p,q] → ℝ) (θ : SphericalParameters p q) :
    (sphericalDirectionSquaredOverlaps w θ).1 ∈ Icc (0:ℝ) 1 ∧
    (sphericalDirectionSquaredOverlaps w θ).2 ∈ Icc (0:ℝ) 1 := by
  have bound {k : ℕ} (x u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) :
      ⟪normalize x,u⟫^2 ∈ Icc (0:ℝ) 1 := by
    refine ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 ?_⟩
    by_cases hz : x = 0
    · simp [hz]
    · simpa only [norm_normalize hz, hu, one_mul] using abs_real_inner_le_norm (normalize x) u
  exact ⟨bound _ _ (mem_sphere_zero_iff_norm.mp θ.1.property),
    bound _ _ (mem_sphere_zero_iff_norm.mp θ.2.property)⟩

/-- Squared overlaps for the measurable choice of least direction. -/
noncomputable def sphericalLeastSquaredOverlaps (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (θ : SphericalParameters p q) : ℝ × ℝ :=
  sphericalDirectionSquaredOverlaps (sphericalLeastDirection n p q ρ d) θ

theorem measurable_sphericalLeastSquaredOverlaps (n p q : ℕ) (ρ : ℝ) :
    Measurable (fun z : SphericalSample n p q × SphericalParameters p q ↦
      sphericalLeastSquaredOverlaps n p q ρ z.1 z.2) :=
  measurable_directionSquaredOverlaps (measurable_sphericalLeastDirection n p q ρ)

theorem sphericalLeastSquaredOverlaps_mem (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (θ : SphericalParameters p q) :
    (sphericalLeastSquaredOverlaps n p q ρ d θ).1 ∈ Icc (0:ℝ) 1 ∧
    (sphericalLeastSquaredOverlaps n p q ρ d θ).2 ∈ Icc (0:ℝ) 1 :=
  directionSquaredOverlaps_mem _ _

private theorem least_eigenvector_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (h : K.IsHermitian) (dim : 2 ≤ Fintype.card ι)
    (e₁ e₂ : ℝ)
    (h₂ : h.eigenvalues₀ ⟨Fintype.card ι-2, by omega⟩ = e₂) (hgap : e₁ < e₂)
    (w : ι → ℝ) (hw : K *ᵥ w = e₁ • w) :
    ∃ c : ℝ, w = c • (h.eigenvectorBasis (posteriorLeastModeIndex ι dim)).ofLp := by
  classical
  let i := posteriorLeastModeIndex ι dim
  let u := fun j ↦ (h.eigenvectorBasis j).ofLp
  let c := fun j ↦ w ⬝ᵥ u j
  have hs : ∑ j, c j • u j = w := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_sum, ofLp_toLp,
      ofLp_smul, c, u] using congrArg WithLp.ofLp (h.eigenvectorBasis.sum_repr' (toLp 2 w))
  refine ⟨c i,hs.symm.trans (Finset.sum_eq_single i ?_ (by simp))⟩
  intro j _ hj
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hj' : e.symm j ≠ ⟨Fintype.card ι-1, by omega⟩ := by
    intro he
    exact hj ((e.apply_symm_apply j).symm.trans (congrArg e he))
  have hidx : e.symm j ≤ (⟨Fintype.card ι - 2, by omega⟩ : Fin (Fintype.card ι)) := by
    change (e.symm j).val ≤ Fintype.card ι - 2
    have hlt := (e.symm j).isLt
    by_contra! hn
    exact hj' (Fin.ext (by dsimp; omega))
  have hlt : e₁ < h.eigenvalues j := by
    rw [← h₂] at hgap
    exact hgap.trans_le (h.eigenvalues₀_antitone hidx)
  have he := dotProduct_transpose_mulVec K w (u j)
  have hsym : Kᵀ = K := by simpa only [← conjTranspose_eq_transpose_of_trivial] using h.eq
  rw [hsym, h.mulVec_eigenvectorBasis j, hw, dotProduct_smul, dotProduct_smul, dotProduct_comm (u j) w] at he
  have hz : (h.eigenvalues j-e₁)*c j=0 := by dsimp only [c]; simpa only [sub_mul, sub_eq_zero, smul_eq_mul] using he
  rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hlt.ne'), zero_smul]

/-- At a simple least eigenvalue the squared overlaps are independent of the choice
of unit eigenvector. This identifies the measurable version with the posterior statistic. -/
theorem sphericalLeastSquaredOverlaps_eq (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q)
    (hgap : (sphericalPosteriorLowEigenvalues n p q ρ d).1 <
      (sphericalPosteriorLowEigenvalues n p q ρ d).2) (θ : SphericalParameters p q) :
    sphericalLeastSquaredOverlaps n p q ρ d θ = sphericalPosteriorSquaredOverlaps n p q ρ d θ := by
  let hK := posteriorTraceDataMatrix_hermitian n p q ρ d
  have dim : 2 ≤ Fintype.card (I[p,q]) := by simp; omega
  let u := (hK.eigenvectorBasis (posteriorLeastModeIndex (I[p,q]) dim)).ofLp
  obtain ⟨hunit,hw⟩ := sphericalLeastDirection_spec n p q ρ d
  obtain ⟨c,hc⟩ := least_eigenvector_eq_smul hK dim _ _ rfl hgap _ hw
  change sphericalLeastDirection n p q ρ d = c • u at hc
  have hc₀ : c ≠ 0 := by intro h; simp [hc,h] at hunit
  change sphericalDirectionSquaredOverlaps (sphericalLeastDirection n p q ρ d) θ =
    sphericalDirectionSquaredOverlaps u θ
  rw [hc]
  have block {j : ℕ} (f : Fin j → I[p,q]) (a : EuclideanSpace ℝ (Fin j)) :
      ⟪normalize (toLp 2 ((c • u) ∘ f)), a⟫ ^ 2 =
        ⟪normalize (toLp 2 (u ∘ f)), a⟫ ^ 2 := by
    change ⟪normalize (c • toLp 2 (u ∘ f)), a⟫ ^ 2 = _
    rcases lt_or_gt_of_ne hc₀ with h | h
    · rw [normalize_smul_of_neg h, inner_neg_left, neg_sq]
    · rw [normalize_smul_of_pos h]
  exact Prod.ext (block Sum.inl _) (block Sum.inr _)

end Papers.arxiv_2612_50207
