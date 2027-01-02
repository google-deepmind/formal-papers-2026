/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2612_50207.DeletedInverseWitness
import Mathlib.Tactic

/-! # Removing one fitted direction from each marginal trace -/
@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp NormedSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private theorem trace_outer_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (x : ι → ℝ) (hx : ‖toLp 2 x‖ ≤ 1) :
    |(vecMulVec x x * G).trace| ≤ ‖G‖ := by
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec]
  have h := abs_real_inner_le_norm (toLp 2 x) (toLp 2 (G *ᵥ x))
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  calc
    _ ≤ ‖toLp 2 x‖ * ‖toLp 2 (G *ᵥ x)‖ := h
    _ ≤ 1 * (‖G‖ * ‖toLp 2 x‖) := mul_le_mul hx (G.l2_opNorm_mulVec (toLp 2 x))
      (norm_nonneg _) zero_le_one
    _ ≤ ‖G‖ := by simpa only [one_mul, mul_one] using
        (mul_le_mul_of_nonneg_left hx (norm_nonneg G))

variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "Mat" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J

/-- The normalized traces used in the two weighted overlap equations. -/
noncomputable def projectedInverseTracePair (n : ℕ) (G : Mat) (a : E) (b : F) :
    ℝ × ℝ := ((posteriorTraceProjectionX a * G).trace / n,
      (posteriorTraceProjectionY b * G).trace / n)

/-- Removing a direction of norm at most one from each block costs at most ‖G‖/n. -/
theorem projectedInverseTracePair_dist_le (n : ℕ) (G : Mat) (a : E) (b : F)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    dist (projectedInverseTracePair n G a b) (posteriorMarginalTracePair n G) ≤ ‖G‖ / n := by
  let x : I ⊕ J → ℝ := Sum.elim a.ofLp (fun _ ↦ 0)
  let y : I ⊕ J → ℝ := Sum.elim (fun _ ↦ 0) b.ofLp
  have hx : ‖toLp 2 x‖ ≤ 1 := by
    have he : ‖toLp 2 x‖^2 = ‖a‖^2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, x]
    nlinarith [norm_nonneg a]
  have hy : ‖toLp 2 y‖ ≤ 1 := by
    have he : ‖toLp 2 y‖^2 = ‖b‖^2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, y]
    nlinarith [norm_nonneg b]
  let dx := diagonal (Sum.elim (fun _ : I ↦ (1 : ℝ)) (fun _ : J ↦ 0))
  let dy := diagonal (Sum.elim (fun _ : I ↦ (0 : ℝ)) (fun _ : J ↦ 1))
  have ex : posteriorTraceProjectionX (q := q) a = dx - vecMulVec x x := by
    ext (i|i) (j|j) <;> simp [posteriorTraceProjectionX,dx,x,vecMulVec,diagonal_apply,Matrix.one_apply]
  have ey : posteriorTraceProjectionY (p := p) b = dy - vecMulVec y y := by
    ext (i|i) (j|j) <;> simp [posteriorTraceProjectionY,dy,y,vecMulVec,diagonal_apply,Matrix.one_apply]
  have tx : (dx*G).trace = G.toBlocks₁₁.trace := by
    simp [dx,trace,diag,diagonal_mul,Fintype.sum_sum_type,toBlocks₁₁]
  have ty : (dy*G).trace = G.toBlocks₂₂.trace := by
    simp [dy,trace,diag,diagonal_mul,Fintype.sum_sum_type,toBlocks₂₂]
  rw [Prod.dist_eq, max_le_iff]
  change |(posteriorTraceProjectionX a * G).trace / n - G.toBlocks₁₁.trace / n| ≤ _ ∧
    |(posteriorTraceProjectionY b * G).trace / n - G.toBlocks₂₂.trace / n| ≤ _
  rw [ex,ey,Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub,tx,ty,sub_div,sub_div]
  constructor
  · convert div_le_div_of_nonneg_right (trace_outer_unit G x hx) (Nat.cast_nonneg n) using 1
    rw [show G.toBlocks₁₁.trace / n - (vecMulVec x x * G).trace / n - G.toBlocks₁₁.trace / n =
      -((vecMulVec x x * G).trace / n) by ring, abs_neg, abs_div, show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
  · convert div_le_div_of_nonneg_right (trace_outer_unit G y hy) (Nat.cast_nonneg n) using 1
    rw [show G.toBlocks₂₂.trace / n - (vecMulVec y y * G).trace / n - G.toBlocks₂₂.trace / n =
      -((vecMulVec y y * G).trace / n) by ring, abs_neg, abs_div, show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]

/-- The statistic in eq:oracle-deleted-traces, using the least posterior eigenvector. -/
noncomputable def sphericalProjectedInverseTraces (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) : ℝ × ℝ :=
  let hK := posteriorTraceDataMatrix_hermitian n p q ρ d
  let i := posteriorLeastModeIndex (Fin (p+1) ⊕ Fin (q+1)) (by simp; omega)
  let w := (hK.eigenvectorBasis i).ofLp
  projectedInverseTracePair n (posteriorReducedInverse hK i)
    (normalize (toLp 2 (w ∘ Sum.inl))) (normalize (toLp 2 (w ∘ Sum.inr)))

private theorem reduced_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (i : ι) : (posteriorReducedInverse hK i).IsHermitian := by
  unfold posteriorReducedInverse
  rw [Unitary.conjStarAlgAut_apply]
  exact isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal _)

private theorem norm_normalize_le_one' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) :
    ‖normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (norm_normalize h).le

/-- On the spectral event a bad projected trace gives a bounded matrix witness. -/
theorem projectedInverseTraces_mem_witness (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q)
    {s ε : ℝ} (t : ℝ × ℝ) (hs : 0 < s)
    (hsecond : s ≤ (sphericalPosteriorLowEigenvalues n p q ρ d).2)
    (hn : (1/s)/(n:ℝ) < ε/2) (hbad : ε ≤ dist (sphericalProjectedInverseTraces n p q ρ d) t) :
    d ∈ posteriorTraceWitnessEvent n p q ρ (1/s) t (ε/2) := by
  let hK := posteriorTraceDataMatrix_hermitian n p q ρ d
  let dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
  let i := posteriorLeastModeIndex (Fin (p+1) ⊕ Fin (q+1)) dim
  let w := hK.eigenvectorBasis i
  let G := posteriorReducedInverse hK i
  have hgap := posteriorLeastModeIndex_gap hK dim hsecond
  have hop := posteriorReducedInverse_norm_le hK i hs hgap
  refine ⟨G,w,hop,(hK.eigenvectorBasis.norm_eq_one i).le,reduced_hermitian hK i,
    posteriorReducedInverse_mul hK i hs hgap,?_⟩
  let a := normalize (toLp 2 (w.ofLp ∘ Sum.inl))
  let b := normalize (toLp 2 (w.ofLp ∘ Sum.inr))
  have h₁ := (projectedInverseTracePair_dist_le n G a b (norm_normalize_le_one' _)
    (norm_normalize_le_one' _)).trans (div_le_div_of_nonneg_right hop (Nat.cast_nonneg n))
  have h₂ := dist_triangle (projectedInverseTracePair n G a b) (posteriorMarginalTracePair n G) t
  change ε ≤ dist (projectedInverseTracePair n G a b) t at hbad
  linarith only [h₁, h₂, hn, hbad]

end Papers.arxiv_2612_50207
