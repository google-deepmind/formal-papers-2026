/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.MatrixWeakLimitAtSize
public import Papers.arxiv_2612_50207.WeakBulkScalarSupport
public import Papers.arxiv_2612_50207.WeakEdgeMass
public import Papers.arxiv_2612_50207.MatrixTraceVariation
public import Papers.arxiv_2612_50207.LimitingBoundaryIntegral
import Mathlib.Tactic

/-! # The boundary integral from Gaussian root counts and the global weak law -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set SphericalDesign WithLp
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
variable {p q N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Gram" n => Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ

/-- Taking traces in the matrix weak law gives the weak law for its trace measure. -/
theorem HasRidgeMatrixWeakLimitAtSize.trace {P : ∀ n, Measure (Ω n)}
    {S : ∀ n, Ω n → Gram n} {x y : ℕ → ℝ} {μ : VectorMeasure ℝ Two}
    {ν : Measure ℝ} [IsFiniteMeasure ν] (h : HasRidgeMatrixWeakLimitAtSize N P S x y μ)
    (hp : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D) (f : ℝ →ᵇ ℝ) :
    TendsToZeroInProbability P (fun n ω ↦
      ridgeEdgeTraceTest (N n) (S n ω) (x n) (y n) f - ∫ z, f z ∂ν) := by
  have bound (A : Two) : |A.trace| ≤ 2 * ‖A‖ := by
    have hd (i : Fin 2) : |A i i| ≤ ‖A‖ := by
      let v := EuclideanSpace.single i (1 : ℝ)
      let z := toLp 2 (A *ᵥ ofLp v)
      have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have h₂ : ‖z‖ ≤ ‖A‖*‖v‖ := A.l2_opNorm_mulVec v
      simpa [v, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
    rw [Matrix.trace, Fin.sum_univ_two]
    exact (abs_add_le _ _).trans ((add_le_add (hd 0) (hd 1)).trans_eq (two_mul _).symm)
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h f (δ/2) (half_pos hδ)) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  change δ ≤ |ridgeEdgeTraceTest _ _ _ _ f - ∫ z, f z ∂ν| at hω
  rw [← trace_ridgeMatrixTraceTest, ← matrixTrace_integral_eq μ ν hp htr (f.integrable ν),
    ← trace_sub] at hω
  change δ/2 ≤ |‖_‖|
  rw [abs_of_nonneg (norm_nonneg _)]
  linarith only [hω.trans (bound _)]

/-- Each mode has trace weight at most one, so a continuous test supported in a
window is bounded by the number of ordered roots in that window divided by N. -/
theorem ridgeEdgeTraceTest_le_window {m a b : ℕ}
    (S : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) {x y e u : ℝ}
    (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y) (f : ℝ →ᵇ ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (hoff : ∀ z, u ≤ |z-e| → f z = 0) :
    ridgeEdgeTraceTest m S x y f ≤ (m:ℝ)⁻¹ *
      ((Finset.univ.filter fun j ↦ |selectedRidgeRoot x y j S-e| ≤ u).card : ℝ) := by
  classical
  obtain ⟨F,hr,hd⟩ := selectedRidgeBasis_spec S hS hx hy
  let J := Finset.univ.filter fun j ↦ |selectedRidgeRoot x y j S-e| ≤ u
  let w := fun j ↦ (edgeModeWeight S (selectedRidgeDirection x y j S)).trace *
    f (selectedRidgeRoot x y j S)
  change (m:ℝ)⁻¹ * ∑ i, w i ≤ (m:ℝ)⁻¹ * (J.card:ℝ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ j, w j = ∑ j ∈ J, w j := by
         symm
         apply Finset.sum_subset (Finset.subset_univ J)
         intro j _ hj
         have far : u < |selectedRidgeRoot x y j S-e| :=
           lt_of_not_ge (fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
         simp only [w,hoff _ far.le,mul_zero]
       _ ≤ ∑ j ∈ J, (1:ℝ) := by
         apply Finset.sum_le_sum
         intro j _
         have hw := (ordered_edgeModeWeight_bounds hS hx.le hy.le F j).2
         rw [hd] at hw
         exact (mul_le_mul_of_nonneg_right hw (hf _).1).trans (by simpa using (hf _).2)
       _ = _ := by simp

/-- Confinement gives support below e. Counting ordered roots in fixed neighborhoods
of e bounds the limiting trace mass and makes the inverse kernel integrable at e. -/
theorem ridgeTrace_boundary_of_windowCounts
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ∀ n, Ω n → Gram n) (x y : ℕ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    (dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)))
    (hS : ∀ n ω, (S n ω).PosSemidef) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    {e R K : ℝ} (hR : 0 < R)
    (hw : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
      ridgeEdgeTraceTest (N n) (S n ω) (x n) (y n) f - ∫ z, f z ∂ν))
    (hs : TendsToZeroInProbability P (fun n ω ↦
      selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S n ω)-e))
    (hc : ∀ u > 0, 2*u ≤ R → Tendsto (fun n ↦ (P n).real {ω | ¬
      ((Finset.univ.filter fun j ↦ |selectedRidgeRoot (x n) (y n) j (S n ω)-e| ≤ u).card : ℝ) ≤
        K*(N n)*(2*u*Real.sqrt (2*u))+(N n:ℝ)^(1/2:ℝ)}) atTop (𝓝 0)) :
    (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ IntegrableOn (fun z : ℝ ↦ (e-z)⁻¹) (Iic e) ν ∧
      ∀ r > 0, r ≤ R/4 → ν.real (Icc (e-r) e) ≤ (8*K)*(r*Real.sqrt r) ∧
        (∫ z in Icc (e-r) e, (e-z)⁻¹ ∂ν) ≤ (8*(8*K))*Real.sqrt r := by
  have support : ∀ᵐ z ∂ν, z ≤ e := by
    apply weakBulkScalar_ae_le_of_vanishing_tests P ν _ hw
    intro b hb f hf δ hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hs (b-e) (sub_pos.mpr hb)) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
    intro ω hbad
    by_contra! hfar
    have hlead : selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S n ω) ≤ b := by
      change ¬ b-e ≤ |_| at hfar
      linarith [(abs_lt.mp (lt_of_not_ge hfar)).2]
    obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec (S n ω) (hS n ω) (hx n) (hy n)
    have hz (j) : f (selectedRidgeRoot (x n) (y n) j (S n ω)) = 0 := by
      apply hf
      rw [← hr] at hlead ⊢
      exact (F.decreasing (show (⟨0,dim n⟩ : Fin _) ≤ j from Nat.zero_le _)).trans hlead
    change δ ≤ |ridgeEdgeTraceTest _ _ _ _ f| at hbad
    simp only [ridgeEdgeTraceTest,hz,mul_zero,Finset.sum_const_zero,abs_zero] at hbad
    exact hδ.not_ge hbad
  have mass (r : ℝ) (hr : 0 < r) (hrr : r ≤ R/4) :
      ν.real (Icc (e-r) e) ≤ (8*K)*(r*Real.sqrt r) := by
    apply edgeMass_le_of_weakTestLimits P ν _ hr hw
    intro f hf hoff δ hδ
    have err : Tendsto (fun n ↦ (N n:ℝ)^((1/2:ℝ)-1)) atTop (𝓝 0) := by
      rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num]
      exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2:ℝ))).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    have cnt := hc (2*r) (by positivity) (by linarith)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cnt
      (.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [err.eventually_lt_const hδ] with n hnδ
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hbad hgood
    have he := ridgeEdgeTraceTest_le_window (m := N n) (S n ω) (hS n ω) (hx n) (hy n) f hf hoff
    have den : 0 < (N n:ℝ) := by exact_mod_cast hn n
    have ha := he.trans (mul_le_mul_of_nonneg_left hgood (inv_nonneg.mpr den.le))
    rw [show 2*(2*r) = 4*r by ring,Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))] at ha
    rw [show Real.sqrt 4 = 2 by norm_num] at ha
    rw [Real.rpow_sub_one den.ne'] at hnδ
    change 8*K*(r*Real.sqrt r)+δ < _ at hbad
    have halg : (N n:ℝ)⁻¹*(K*(N n)*(4*r*(2*Real.sqrt r))+(N n:ℝ)^(1/2:ℝ)) =
        8*K*(r*Real.sqrt r)+(N n:ℝ)^(1/2:ℝ)/(N n:ℝ) := by field_simp; ring
    linarith only [ha,halg,hbad,hnδ]
  refine ⟨support,boundaryEdge_mass_singleton_eq_zero ν (by positivity : 0 < R/4) mass,
    boundaryEdge_integrableOn_Iic ν (by positivity : 0 < R/4) mass,?_⟩
  intro r hr hrr
  exact ⟨mass r hr hrr,(boundaryEdge_integrableOn_and_integral_le ν mass hr hrr).2⟩

end Papers.arxiv_2612_50207
