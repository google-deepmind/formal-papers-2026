/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.RobustLimit
public import Papers.arxiv_2611_30220.UncalibratedAncillaLimit

/-! The rates in Section 6.4 suffice for convergence uniformly over allowed error signs.
At a fixed positive tolerance an allowed overestimate cancels the error subtraction exactly. -/
public section
noncomputable section
open Filter Set
open scoped Topology Matrix.Norms.L2Operator
namespace Papers.arxiv_2611_30220.Robust
open ClassicalCurve CompactStability Measurement ConditionalContinuity Ancilla AncillaLimit
open Quadratic (inverse statistic)
variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- Take the exact state and vₖ=Cₖ+η, for any fixed positive η. The error tolerance
is attained; multiplying it by the ancilla dimension diverges. The robust inverse
nevertheless coincides with the unperturbed one and has the same limit. -/
theorem fixed_tolerance_exact (l : ℕ) (hn : Fintype.card X = l + 2) (E : Ensemble X D)
    {η : ℝ} (hη : 0 < η) :
    let ν := fun k : ℕ ↦ uniformMatrix (Fin (k + 1))
    let C := fun k ↦ extendedQ (blocks E) k
    let v := fun k ↦ C k + η
    let q := fun k ↦ max 0 (v k - η - 0 / ((k + 1:ℕ):ℝ))
    (∀ k, |v k - C k| = η ∧ q k = C k) ∧
    Tendsto (fun k : ℕ ↦ ((k + 1:ℕ):ℝ) * η) atTop atTop ∧
    ∃ h : ∀ k, q k ∈ calibratedCurveRange (ν k) l,
      Tendsto (fun k ↦ calibratedPhiInverse (ν k)
        (uniformMatrix_density _).1 (uniformMatrix_density _).2 l (q k) (h k)) atTop
        (𝓝 (inverse l (statistic (blocks E)))) := by
  intro ν C v q
  have hr (k) : C k ∈ calibratedCurveRange (ν k) l :=
    uniform_range l hn _ E.1.property _ (fun x ↦ (E.2 x).property) k
  have hq (k) : q k = C k := by simp [q,v,max_eq_right (hr k).1]
  refine ⟨fun k ↦ ⟨by simp [v,abs_of_pos hη], hq k⟩, ?_, ?_⟩
  · apply Tendsto.atTop_mul_const hη
    simpa only [Nat.cast_add,Nat.cast_one] using
      tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  · refine ⟨fun k ↦ (hq k) ▸ hr k, ?_⟩
    obtain ⟨_, _, _, hinverse⟩ :=
      uniform_ancilla_corollary l hn _ E.1.property _ (fun x ↦ (E.2 x).property)
    apply hinverse.congr'
    apply Eventually.of_forall
    intro k
    dsimp only [ensembleCalibratedInverse]
    simp only [hq k]
    rfl

/-- For the opposite evaluation error vₖ=Cₖ−η at exactly the same tolerance,
the clipped argument and the returned bound eventually both vanish. -/
theorem fixed_tolerance_lower (l : ℕ) (hn : Fintype.card X = l + 2) (E : Ensemble X D)
    {η : ℝ} (hη : 0 < η) :
    let ν := fun k : ℕ ↦ uniformMatrix (Fin (k + 1))
    let C := fun k ↦ extendedQ (blocks E) k
    let v := fun k ↦ C k - η
    let q := fun k ↦ max 0 (v k - η - 0 / ((k + 1:ℕ):ℝ))
    (∀ k, |v k - C k| = η) ∧
    ∀ᶠ k in atTop, q k = 0 ∧ ∃ h : q k ∈ calibratedCurveRange (ν k) l,
      calibratedPhiInverse (ν k) (uniformMatrix_density _).1 (uniformMatrix_density _).2 l (q k) h =
        0 := by
  intro ν C v q
  constructor
  · intro k
    simp [v,abs_of_pos hη]
  have hC : Tendsto C atTop (𝓝 0) :=
    (AncillaExamples.uncalibrated_ancilla_inverse_tendsto l hn E).1
  filter_upwards [hC.eventually_lt_const hη] with k hk
  have hq : q k = 0 := by
    simp only [q,v,zero_div,sub_zero]
    exact max_eq_left (by linarith)
  have hz : (0:ℝ) ∈ Icc 0 (ClassicalCurve.uniformError l) :=
    ⟨le_rfl,(ClassicalCurve.uniformError_mem l).1⟩
  have h := calibratedPhiInverse_phi (ν k)
    (uniformMatrix_density _).1 (uniformMatrix_density _).2 l 0 hz
  have he : q k = calibratedPhi (ν k) l 0 :=
    hq.trans (calibratedPhi_zero (ν k) (uniformMatrix_density _).1 l).symm
  refine ⟨hq, ?_⟩
  exact he ▸ ⟨_,h⟩

/-- The ordinary inverse certificate with the improved uncertainty budget at a fixed marginal. -/
theorem ordinary_certificate_fixed_marginal (m : ℕ) (hn : Fintype.card X = m + 2)
    (E F : Ensemble X D) (hsame : (∑ x, blocks E x) = ∑ x, blocks F x) {v η δ : ℝ}
    (hv : |v - conditionalQ (blocks F)| ≤ η)
    (hd : MixedQubit.traceDistance (jointState (blocks E)) (jointState (blocks F)) ≤ δ) :
    let R := min (‖spatialSign (∑ x, blocks E x)‖ * δ)
      (min (dimensionModulus (Fintype.card X * Fintype.card D) δ +
        dimensionModulus (Fintype.card D) δ) (phi m (uniformError m)))
    ∃ h : max 0 (v - η - R) ∈ curveRange m, phiInverse m (max 0 (v - η - R)) h ≤ error E :=
  ordinary_certificate m hn E F hv (fixed_conditional_continuity m hn E F hsame hd)

end Papers.arxiv_2611_30220.Robust
