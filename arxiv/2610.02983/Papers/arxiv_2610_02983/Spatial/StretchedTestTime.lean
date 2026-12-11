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

public import Papers.arxiv_2610_02983.Spatial.StretchedTestResidual
public import Papers.arxiv_2610_02983.Spatial.StretchedNodalNorm
public import Papers.arxiv_2610_02983.Spatial.FiniteDiagonalOperator
public import Papers.arxiv_2610_02983.Weights.TemporalDerivatives

/-! The diagonal physical test along time, in the actual finite nodal mass pairing. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

/-- The prescribed physical scalar product on node arrays. -/
@[expose] def nodePair (f g : CartesianInteriorIndex G.count → ℝ) : ℝ :=
  ∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * f i * g i

/-- Actual continuous linear operators multiplying by the squared allowed weights. -/
@[expose] def testOperator (ρ : SpatialCoordinates d → ℝ) (w : TimeWeight) (τ η t : ℝ) :
    (CartesianInteriorIndex G.count → ℝ) →L[ℝ] (CartesianInteriorIndex G.count → ℝ) :=
  finiteDiagonalOperatorFamily (fun i => (TimeWeightRegularity.allowedWeight (w := w) τ
    (η*ρ (G.node (cartesianInteriorLatticeIndex G.count i))) t)^2)

/-- The physical diagonal time derivative as a continuous linear operator. -/
@[expose] def testDerivative (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η t : ℝ) :
    (CartesianInteriorIndex G.count → ℝ) →L[ℝ] (CartesianInteriorIndex G.count → ℝ) :=
  finiteDiagonalOperatorFamily (fun i =>
    let a := η*ρ (G.node (cartesianInteriorLatticeIndex G.count i))
    2*(TimeWeightRegularity.allowedWeight (w := w) τ a t)^2 *
      (τ*(H.derivative t/w.q t)+a*H.derivative t))

/-- The operator path differentiates in the finite-dimensional operator norm. -/
theorem testOperator_hasDeriv (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 g.period) :
    HasDerivWithinAt (G.testOperator ρ w τ η) (G.testDerivative ρ H τ η t)
      (Set.Icc 0 g.period) t := by
  apply finiteDiagonalOperatorFamily_hasDerivWithinAt
  intro i
  convert (H.hasDerivWithinAt_allowedWeight τ
    (η*ρ (G.node (cartesianInteriorLatticeIndex G.count i))) ht).pow 2 using 1
  ring

/-- Periodicity gives matching endpoint operators. -/
theorem testOperator_endpoints (ρ : SpatialCoordinates d → ℝ) {w : TimeWeight} {g : TimeGrid}
    {β : ℝ} (H : TimeWeightRegularity w g β) (τ η : ℝ) :
    G.testOperator ρ w τ η 0 = G.testOperator ρ w τ η g.period := by
  unfold testOperator TimeWeightRegularity.allowedWeight
  rw [H.endpoint]

/-- At every instant the time-dependent operator is the squared nodal multiplier. -/
theorem testOperator_diagonal (ρ : SpatialProfile (volume.restrict G.domain)) (w : TimeWeight)
    (τ η t : ℝ) (f : CartesianInteriorIndex G.count → ℝ) :
    G.testOperator ρ.value w τ η t f = G.diagonalTest ((ρ.scaled η).multiplier w τ t).value f := rfl

/-- Symmetry in the physical diagonal mass. -/
theorem diagonalTest_symmetric (w : SpatialCoordinates d → ℝ)
    (f g : CartesianInteriorIndex G.count → ℝ) :
    G.nodePair f (G.diagonalTest w g) = G.nodePair (G.diagonalTest w f) g := by
  apply sum_congr rfl
  intro i _
  change _*f i*(w _^2*g i) = _*(w _^2*f i)*g i
  ring

/-- The test quadratic form is precisely the squared weighted nodal state norm. -/
theorem diagonalTest_pair (w : SpatialCoordinates d → ℝ) (f : CartesianInteriorIndex G.count → ℝ) :
    G.nodePair f (G.diagonalTest w f) = (G.nodalNorm w f)^2 := by
  have hp : 0 ≤ ∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) *
      (w (G.node (cartesianInteriorLatticeIndex G.count i))*f i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (G.mass_pos i).le (sq_nonneg _)
  rw [nodalNorm, Real.sq_sqrt hp]
  apply sum_congr rfl
  intro i _
  change _*f i*(w _^2*f i) = _*(w _*f i)^2
  ring

/-- Positive weights give a strictly positive quadratic form on every nonzero nodal state. -/
theorem diagonalTest_positive (w : SpatialCoordinates d → ℝ) (hw : ∀ x, 0 < w x)
    {f : CartesianInteriorIndex G.count → ℝ} (hf : f ≠ 0) :
    0 < G.nodePair f (G.diagonalTest w f) := by
  have he : ∃ i, f i ≠ 0 := by by_contra! h; exact hf (funext h)
  obtain ⟨i,hi⟩ := he
  rw [G.diagonalTest_pair, nodalNorm]
  apply pow_pos
  apply Real.sqrt_pos.mpr
  exact (mul_pos (G.mass_pos i) (sq_pos_of_ne_zero (mul_ne_zero
    (hw (G.node (cartesianInteriorLatticeIndex G.count i))).ne' hi))).trans_le
    (single_le_sum (fun j _ => mul_nonneg (G.mass_pos j).le
      (sq_nonneg (w (G.node (cartesianInteriorLatticeIndex G.count j))*f j))) (Finset.mem_univ i))

/-- Explicit estimate of the differentiated quadratic pairing before reconstruction. -/
theorem derivative_pairing_bound (ρ : SpatialProfile (volume.restrict G.domain)) {R : ℝ}
    (hR : ∀ i, |ρ.value (G.node (cartesianInteriorLatticeIndex G.count i))| ≤ R)
    {w : TimeWeight} {g : TimeGrid} {β : ℝ} (H : TimeWeightRegularity w g β)
    (τ η : ℝ) (hη : |η| = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 g.period)
    (f : CartesianInteriorIndex G.count → ℝ) :
    |G.nodePair f (G.testDerivative ρ.value H τ η t f)| ≤
      2*β*(|τ|+R)*(w.q t)^2 * (G.nodalNorm ((ρ.scaled η).multiplier w τ t).value f)^2 := by
  let a (i : CartesianInteriorIndex G.count) :=
    η*ρ.value (G.node (cartesianInteriorLatticeIndex G.count i))
  let s (i : CartesianInteriorIndex G.count) :=
    TimeWeightRegularity.allowedWeight (w := w) τ (a i) t
  let L (i : CartesianInteriorIndex G.count) := τ*(H.derivative t/w.q t)+a i*H.derivative t
  let m (i : CartesianInteriorIndex G.count) := G.mass (cartesianInteriorLatticeIndex G.count i)
  let A := 2*β*(|τ|+R)*(w.q t)^2
  have hb (i) : |L i| ≤ β*(|τ|+R)*(w.q t)^2 := by
    have hh := H.logWeight_derivative_bound τ (a i) ht
    rw [show |a i| = |ρ.value (G.node (cartesianInteriorLatticeIndex G.count i))| by
      simp only [a, abs_mul, hη, one_mul]] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hR i)) H.beta_pos.le) (sq_nonneg _))
  have hterm (i) : |m i*f i*(2*(s i)^2*L i*f i)| ≤ A*(m i*(s i*f i)^2) := by
    have he : m i*f i*(2*(s i)^2*L i*f i) = (2*m i*(s i*f i)^2)*L i := by ring
    have hn : 0 ≤ 2*m i*(s i*f i)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) (G.mass_pos i).le) (sq_nonneg _)
    rw [he, abs_mul, abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_left (hb i) hn).trans_eq
    dsimp only [A]
    ring
  change |∑ i, m i*f i*(2*(s i)^2*L i*f i)| ≤ A*(_)^2
  have hq : (G.nodalNorm ((ρ.scaled η).multiplier w τ t).value f)^2 =
      ∑ i, m i*(s i*f i)^2 :=
    Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (G.mass_pos i).le (sq_nonneg _))
  rw [hq,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hterm i)

end TensorGrid
namespace ChartFamily
variable (F : ChartFamily d)

/-- The test quadratic form and its temporal derivative are bounded with constants
fixed before the grid, weights, period, allowed exponent, evaluation time, and state. -/
theorem physical_test_time {L R β τStar : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hβ : 0 < β)
    (hτ : 0 ≤ τStar) :
    ∃ C > (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ ρ : SpatialProfile (volume.restrict G.domain),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x-ρ.value y| ≤ L*dist x y) →
      (∀ i, |ρ.value (G.node (cartesianInteriorLatticeIndex N i))| ≤ R) →
      ∀ (w : TimeWeight) (g : TimeGrid) (H : TimeWeightRegularity w g β) (τ η t : ℝ),
      |τ| ≤ τStar → |η| = 1 → t ∈ Set.Icc 0 g.period → h*w.q t ≤ 1 →
      let σ := (ρ.scaled η).multiplier w τ t
      ∀ f : CartesianInteriorIndex N → ℝ,
        (σ.seminorm (G.reconstruction f))^2 ≤ C * G.nodePair f (G.testOperator ρ.value w τ η t f) ∧
        G.nodePair f (G.testOperator ρ.value w τ η t f) ≤ C * (σ.seminorm (G.reconstruction f))^2 ∧
        |G.nodePair f (G.testDerivative ρ.value H τ η t f)| ≤
          C*(w.q t * σ.seminorm (G.reconstruction f))^2 := by
  obtain ⟨D,hD,HD⟩ := F.physical_mass_comparison hL
  let A := 2*β*(τStar+R)
  let C := (1+A)*D^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hDC : D^2 ≤ C := le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right hA)
  have hAC : A*D^2 ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  refine ⟨C, (pow_pos (zero_lt_one.trans_le hD) 2).trans_le hDC, ?_⟩
  intro N h hh hmesh G ρ hρ hρR w g H τ η t hτ' hη ht hm σ f
  have HH := HD N h hh hmesh ρ hρ w τ t η hη hm f
  let v := σ.seminorm (G.reconstruction f)
  let n := G.nodalNorm σ.value f
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hv : 0 ≤ v := apply_nonneg _ _
  have hb : n^2 ≤ D^2*v^2 := by simpa only [mul_pow] using pow_le_pow_left₀ hn HH.1 2
  have hb' : v^2 ≤ D^2*n^2 := by simpa only [mul_pow] using pow_le_pow_left₀ hv HH.2 2
  have he : G.nodePair f (G.testOperator ρ.value w τ η t f) = n^2 :=
    G.diagonalTest_pair σ.value f
  refine ⟨hb'.trans (by rw [he]; exact mul_le_mul_of_nonneg_right hDC (sq_nonneg _)), ?_, ?_⟩
  · rw [he]
    exact hb.trans (mul_le_mul_of_nonneg_right hDC (sq_nonneg _))
  · have ha : 2*β*(|τ|+R) ≤ A :=
      mul_le_mul_of_nonneg_left (add_le_add hτ' le_rfl) (by positivity)
    apply (G.derivative_pairing_bound ρ hρR H τ η hη ht f).trans
    calc
      _ ≤ (A*(w.q t)^2)*(D^2*v^2) := mul_le_mul (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
        hb (sq_nonneg n) (mul_nonneg hA (sq_nonneg _))
      _ = (A*D^2)*(w.q t*v)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAC (sq_nonneg _)

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
