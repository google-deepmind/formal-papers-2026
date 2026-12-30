/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.PolynomialCount
public import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # Irreducible measurement loss over a latent source ball -/

@[expose] public section

open Matrix Set
open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- In clean eigen-coordinates, the oracle gap is a weighted sum of squared
source coordinates. The equality includes zero measurement noise. -/
theorem source_measurementLoss_eq_sum (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν : ℝ} (hν : 1 ≤ ν) (w : Feature p) :
    measurementLoss (diagonal d) c (diagonalSource d ν w) =
      ∑ i, ((c:ℝ)*d i^ν/(c+d i))*(w i)^2 := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  rw [measurementLoss_diagonal_eq_sum d hd hc]
  apply Finset.sum_congr rfl
  intro i _
  have htheta : (diagonalSource d ν w i)^2 = (d i)^(ν-1)*(w i)^2 := by
    simp only [diagonalSource, WithLp.ofLp_toLp, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hd i)]
    norm_num
  have hpow : d i * d i^(ν-1) = d i^ν := by
    calc
      _ = (d i)^((1:ℝ)+(ν-1)) := by
        rw [Real.rpow_add_of_nonneg (hd i) zero_le_one (sub_nonneg.mpr hν), Real.rpow_one]
      _ = _ := by congr 1; ring
  rw [htheta, ← hpow]
  ring

private theorem source_measurementLoss_single (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν : ℝ} (hν : 1 ≤ ν) (R : ℝ) (i : Fin p) :
    measurementLoss (diagonal d) c (diagonalSource d ν (EuclideanSpace.single i R)) =
      ((c:ℝ)*d i^ν/(c+d i))*R^2 := by
  rw [source_measurementLoss_eq_sum d hd c hν]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The exact worst gap for a fixed spectrum is attained on a single
coordinate maximizing c dᵢ^ν/(c+dᵢ). -/
theorem source_measurementLoss_max {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hp : 0 < p) (c : ℝ≥0) {ν R : ℝ} (hν : 1 ≤ ν) (hR : 0 ≤ R) :
    ∃ i : Fin p, (∀ j, (c:ℝ)*d j^ν/(c+d j) ≤ (c:ℝ)*d i^ν/(c+d i)) ∧
      IsGreatest {v : ℝ | ∃ w : Feature p, ‖w‖ ≤ R ∧
        v = measurementLoss (diagonal d) c (diagonalSource d ν w)}
        (((c:ℝ)*d i^ν/(c+d i))*R^2) := by
  let g := fun i : Fin p => (c:ℝ)*d i^ν/(c+d i)
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0,hp⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image g hne
  have hmax j : g j ≤ g i := hi j (Finset.mem_univ j)
  refine ⟨i, hmax, ⟨EuclideanSpace.single i R, ?_,
    (source_measurementLoss_single d hd c hν R i).symm⟩, ?_⟩
  · simp [Real.norm_eq_abs, abs_of_nonneg hR]
  rintro v ⟨w,hw,rfl⟩
  rw [source_measurementLoss_eq_sum d hd c hν]
  have hgi : 0 ≤ g i := by dsimp [g]; positivity [hd i]
  calc
    _ ≤ ∑ j, g i*(w j)^2 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hmax j) (sq_nonneg _)
    _ = g i*‖w‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    _ ≤ g i*R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hgi

/-- Uniform source-ball upper bound, valid in every orientation and at c=0. -/
theorem measurementLoss_le_orientedSource {S : Set (Fin p → ℝ)} {D : Covariance p}
    {θ : Feature p} {ν R U : ℝ} (c : ℝ≥0) (hν : 1 ≤ ν) (hU : 0 ≤ U)
    (hcap : ∀ d ∈ S, ∀ i, d i ≤ U) (hs : InOrientedSourceBall S ν R D θ) :
    measurementLoss D c θ ≤ (U^(ν-1)*R^2)*(c:ℝ) := by
  obtain ⟨d,hmem,hd,V,w,hV,hw,rfl,rfl⟩ := hs
  rw [measurementLoss_orthogonal V hV]
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : 0 < (c:ℝ) := hc
  let θ := diagonalSource d ν w
  have hθ : ‖θ‖^2 ≤ U^(ν-1)*R^2 := by
    simpa [θ, max_eq_right hU] using sourceObserved_norm_sq_le d hd (c := 0) (hcap d hmem)
      le_rfl hν w hw
  rw [measurementLoss_diagonal_eq_sum d hd hc]
  calc
    _ ≤ ∑ i, (c:ℝ)*(θ i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hc' (hd i))).mpr
      nlinarith only [sq_nonneg (c:ℝ)]
    _ = (c:ℝ)*‖θ‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    _ ≤ (c:ℝ)*(U^(ν-1)*R^2) := mul_le_mul_of_nonneg_left hθ hc.le
    _ = _ := mul_comm ..

/-- A single eigenvalue in a fixed positive interval gives a uniform lower
bound on the worst irreducible gap, including at zero measurement variance. -/
theorem exists_source_measurementLoss_ge_of_pivot {S : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    {L U ν R : ℝ} (c : ℝ≥0) (hdmem : d ∈ S) (hd : ∀ i, 0 ≤ d i) (k : Fin p)
    (hL : 0 < L) (hν : 1 ≤ ν) (hR : 0 ≤ R) (hc : (c : ℝ) ≤ 1) (hk : L ≤ d k ∧ d k ≤ U) :
    ∃ D θ, InOrientedSourceBall S ν R D θ ∧
      (R^2*L^ν/(U+1))*(c:ℝ) ≤ measurementLoss D c θ := by
  let w := EuclideanSpace.single k R
  refine ⟨diagonal d, diagonalSource d ν w, diagonal_inOrientedSourceBall hdmem hd ν _ ?_, ?_⟩
  · simp [w, Real.norm_eq_abs, abs_of_nonneg hR]
  rw [source_measurementLoss_single d hd c hν R k]
  have hD := hL.trans_le hk.1
  have hfrac : L^ν/(U+1) ≤ d k^ν/((c:ℝ)+d k) := by
    exact div_le_div₀ (Real.rpow_nonneg hD.le _) (Real.rpow_le_rpow
      hL.le hk.1 (zero_le_one.trans hν))
      (add_pos_of_nonneg_of_pos c.val_nonneg hD) (by linarith [hk.2])
  calc
    _ = (R^2*(c:ℝ))*(L^ν/(U+1)) := by ring
    _ ≤ (R^2*(c:ℝ))*(d k^ν/((c:ℝ)+d k)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by ring

/-- Every nonempty polynomial class contains a covariance and a source signal
whose gap is bounded below by a fixed multiple of the measurement variance. -/
theorem polynomial_exists_source_measurementLoss_ge {S : Set (Fin p → ℝ)} {a L U ν R : ℝ}
    (c : ℝ≥0) (hp : 0 < p) (hL : 0 < L)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hc : (c : ℝ) ≤ 1) (hne : S.Nonempty)
    (hs : ∀ d ∈ S, HasPolynomialSpectrum d a L U) :
    ∃ D θ, InOrientedSourceBall S ν R D θ ∧
      (R^2*L^ν/(U+1))*(c:ℝ) ≤ measurementLoss D c θ := by
  obtain ⟨d,hdmem⟩ := hne
  have hall := hs d hdmem
  have hd (i) : 0 ≤ d i := (show 0 ≤ L*(((i.val+1 : ℕ):ℝ)^(-a)) by positivity).trans (hall i).1
  let k : Fin p := ⟨0,hp⟩
  have hk : L ≤ d k ∧ d k ≤ U := by simpa [k] using hall k
  exact exists_source_measurementLoss_ge_of_pivot c hdmem hd k hL hν hR hc hk

end Papers.arxiv_2612_42617
