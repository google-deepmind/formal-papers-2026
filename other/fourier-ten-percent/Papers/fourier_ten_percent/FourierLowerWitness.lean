/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierWordWitnessPolynomial
public import Papers.fourier_ten_percent.FourierTraceLowerTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A lower-edge certificate testable by normalized traces of finitely many
words, with the exact principal compression as its finite input. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierLowerWitness

open FourierMatchingWitness FourierWordWitnessPolynomial FourierAnalyticSubordination
open RandomDenseCompression FourierCyclicTraceMoment ContinuousLinearMap Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section Quadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem quadratic (A B : H →L[ℂ] H) (ha : star A = A) (c : ℝ) (x : H) :
    (⟪x, (star B * (A^2 - (c:ℂ)^2 • 1) * B : H →L[ℂ] H) x⟫_ℂ).re =
      ‖A (B x)‖^2 - c^2 * ‖B x‖^2 := by
  have hA : A.adjoint = A := ha
  have aa : ⟪B x,A (A (B x))⟫_ℂ = ⟪A (B x),A (B x)⟫_ℂ := by
    simpa only [hA] using A.adjoint_inner_right (B x) (A (B x))
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
    star_eq_adjoint, adjoint_inner_right]
  rw [_root_.sub_apply, _root_.smul_apply,
      _root_.one_apply_eq_self, inner_sub_right, inner_smul_right, pow_two,
    _root_.mul_apply_eq_comp, aa]
  simp [inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.mul_re, pow_two]

end Quadratic

theorem matchingProjection_star (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (b : Bool) :
    star (matchingProjection s t h b) = matchingProjection s t h b := by
  cases b <;> simp [matchingProjection, Matching.projection, star_eq_adjoint, adjoint_comp]

theorem vacuum_inner (A : Vertices →L[ℂ] Vertices) :
    vacuumMean A = ⟪evenVertex 0,A (evenVertex 0)⟫_ℂ := by
  simp [vacuumMean, WithLp.prod_inner_apply, evenVertex, lp.inner_single_left, RCLike.inner_apply]

/-- A strictly positive limiting trace detects the event that the principal
norm exceeds any nonnegative candidate below 3/5. -/
theorem positive_witness {b : ℝ} (hb : 0 ≤ b) (htop : b < 3 / 5) :
    ∃ p : Terms, 0 < (vacuumMean (evaluate tenthProjection (edgeTest p (1+b)))).re := by
  obtain ⟨p,hp⟩ := tenth_rayleigh (c := 1+b) (by linarith) (by linarith)
  refine ⟨fromSupport p,?_⟩
  have hstar (s : Bool) : star (tenthProjection s) = tenthProjection s :=
    matchingProjection_star _ _ _ _
  rw [evaluate_edgeTest _ hstar, evaluate_fromSupport, vacuum_inner,
    quadratic _ _ (by rw [star_add,hstar,hstar])]
  have sqBound := (sq_lt_sq₀ (mul_nonneg (by linarith : 0≤1+b) (norm_nonneg _))
    (norm_nonneg _)).2 hp
  rw [mul_pow] at sqBound
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coordinate projection for `false` and its conjugate by `F` for `true`. -/
@[expose] def finiteProjection (F : Matrix I I ℂ) (s : Finset I) : Bool → Matrix I I ℂ
  | false => coordP s
  | true => Fᴴ * coordP s * F

theorem finiteProjection_star (F : Matrix I I ℂ) (s : Finset I) (b : Bool) :
    star (finiteProjection F s b) = finiteProjection F s b := by
  have h : (coordP s).IsHermitian := by
    ext i j
    by_cases e : i=j <;> simp [coordP_apply, Matrix.conjTranspose_apply, e, Ne.symm]
  cases b
  · exact h
  · change (Fᴴ*coordP s*F)ᴴ = Fᴴ*coordP s*F
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,h.eq,
      Matrix.mul_assoc]

private theorem inner_coord (T : Matrix I I ℂ) (i : I) :
    ⟪EuclideanSpace.single i (1:ℂ), (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) T)
        (EuclideanSpace.single i 1)⟫_ℂ =
      T i i := by
  change ⟪WithLp.toLp 2 (Pi.single i 1),
    (Matrix.toEuclideanLin T) (WithLp.toLp 2 (Pi.single i 1))⟫_ℂ = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp,Matrix.mulVec_single_one]
  simp [PiLp.inner_apply, RCLike.inner_apply]

/-- If the finite principal norm is at most b, the same signed quadratic
polynomial is nonpositive at every vector and has nonpositive normalized trace. -/
theorem trace_nonpos_of_principal_le [Nonempty I] (F : Matrix I I ℂ)
    (hF : F ∈ unitary (Matrix I I ℂ)) (s : Finset I) {b : ℝ} (hb : 0 ≤ b)
    (small : principalNorm F s ≤ b) (p : Terms) :
    (normalizedTrace (evaluate (finiteProjection F s) (edgeTest p (1+b)))).re ≤ 0 := by
  let P := finiteProjection F s
  let A := P false+P true
  let B := evaluate P p
  have cap : ‖A‖ ≤ 1+b := by
    rcases s.eq_empty_or_nonempty with empty | nonempty
    · have h0 : coordP (∅ : Finset I) = 0 := by ext i j; simp [coordP_apply]
      simp [A,P,finiteProjection,empty,h0]
      linarith
    · change ‖coordP s + Fᴴ*coordP s*F‖ ≤ _
      rw [principalNorm_projection_sum F hF s nonempty]
      linarith
  let T := Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ)
  have ha : star (T A) = T A := by
    rw [← map_star]
    exact congrArg T (by dsimp only [A]; rw [star_add,finiteProjection_star,finiteProjection_star])
  have ht : ‖T A‖ ≤ 1+b := cap
  have hc : 0≤(1+b) := by linarith
  have each (i : I) : (evaluate P (edgeTest p (1+b)) i i).re ≤ 0 := by
    rw [← inner_coord (evaluate P (edgeTest p (1+b))) i]
    rw [evaluate_edgeTest _ (finiteProjection_star F s)]
    change (⟪_,T (star B * (A^2 - ((1+b:ℝ):ℂ)^2 • 1) * B) _⟫_ℂ).re ≤ 0
    rw [map_mul,map_mul,map_sub,map_pow,map_smul,map_one,map_star,
      quadratic _ _ ha]
    apply sub_nonpos.mpr
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((T A).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  change (normalizedTrace (evaluate P (edgeTest p (1+b)))).re ≤ 0
  rw [normalizedTrace, Complex.div_natCast_re]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact (Complex.re_sum _ _).trans_le (Finset.sum_nonpos (fun i _ => each i))

end FourierLowerWitness

end

end Papers.fourier_ten_percent
