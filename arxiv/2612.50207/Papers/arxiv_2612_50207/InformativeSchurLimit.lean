/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PlantedSchurMatrix
public import Papers.arxiv_2612_50207.InformativeOverlapExistence
public import Papers.arxiv_2612_50207.InformativeOverlapUnique
public import Papers.arxiv_2612_50207.PosteriorSchurSeparation
import Mathlib.Tactic

/-! # The informative overlap solution and its signal Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Filter MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- An interior solution exists exactly on the strict informative side of the threshold.
The all-zero solution of the rational equations is excluded by the open intervals. -/
theorem interior_overlaps_iff_above_threshold {γx γy r : ℝ}
    (ha : 0 < γx) (hb : 0 < γy) (hr : 0 < r) (hr₁ : r < 1) :
    (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Set.Ioo (0 : ℝ) 1, oracleOverlapEquations γx γy r x y) ↔
      γx * γy < r^2 := by
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    let Δ := 1 - r*x*y
    have hscale (z : ℝ) (hz : z < 1) : r*z < 1 :=
      (show r*z < r by simpa only [mul_one] using mul_lt_mul_of_pos_left hz hr).trans hr₁
    have h₁ : 1-x < Δ := by
      dsimp [Δ]
      nlinarith only [mul_lt_mul_of_pos_right (hscale y hy.2) hx.1]
    have h₂ : 1-y < Δ := by
      dsimp [Δ]
      nlinarith only [mul_lt_mul_of_pos_right (hscale x hx.2) hy.1]
    have hΔ : 0 < Δ := (sub_pos.mpr hx.2).trans h₁
    have ex : γx*x*Δ = r*y*(1-x) := (div_eq_div_iff (sub_pos.mpr hx.2).ne' hΔ.ne').mp he.1
    have ey : γy*y*Δ = r*x*(1-y) := (div_eq_div_iff (sub_pos.mpr hy.2).ne' hΔ.ne').mp he.2
    have hid : γx*γy*Δ^2 = r^2*((1-x)*(1-y)) := by
      apply mul_right_cancel₀ (mul_ne_zero hx.1.ne' hy.1.ne')
      calc
        _ = (γx*x*Δ)*(γy*y*Δ) := by ring
        _ = _ := by rw [ex, ey]; ring
    have hlt : (1-x)*(1-y) < Δ^2 := calc
      _ < Δ*(1-y) := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hy.2)
      _ < Δ*Δ := mul_lt_mul_of_pos_left h₂ hΔ
      _ = Δ^2 := by ring
    by_contra! hbad
    nlinarith only [hid, mul_le_mul_of_nonneg_right hbad (sq_nonneg Δ),
      mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hr)]
  · intro hthr
    obtain ⟨x,y,hx,hx₁,hy,hy₁,he⟩ := exists_informative_overlaps γx γy r ha hb hr hr₁ hthr
    exact ⟨x,⟨hx,hx₁⟩,y,⟨hy,hy₁⟩,he⟩

/-- Above the detection threshold there is a unique interior overlap pair. Its Schur
matrix is positive semidefinite of rank one, and its kernel is the overlap line. -/
theorem existsUnique_overlap_schur_above_threshold {γx γy r : ℝ}
    (ha : 0 < γx) (hb : 0 < γy) (hr : 0 < r) (hr₁ : r < 1) (hthr : γx*γy < r^2) :
    ∃! θ : ℝ × ℝ, θ.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ θ.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      oracleOverlapEquations γx γy r θ.1 θ.2 ∧
      let M := oraclePlantedSchur γx γy r θ.1 θ.2
      0 < M.trace ∧ M.PosSemidef ∧ M.rank = 1 ∧
        LinearMap.ker M.mulVecLin = Submodule.span ℝ {![θ.1, θ.2]} := by
  obtain ⟨x,hx,y,hy,he⟩ := (interior_overlaps_iff_above_threshold ha hb hr hr₁).2 hthr
  refine ⟨(x,y), ⟨hx,hy,he,oraclePlantedSchur_of_interior_overlaps ha hb hr hr₁ hx hy he⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,huv,_⟩
  obtain ⟨h₁,h₂⟩ := informative_overlaps_unique γx γy r u v x y ha hb hr hr₁
    hu.1 hu.2 hv.1 hv.2 hx.1 hx.2 hy.1 hy.2 huv he
  exact Prod.ext h₁ h₂

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I[" p "," q "]" => (Fin (p+1) ⊕ Fin (q+1))

/-- Specialization of the posterior eigengap comparison to the explicit overlap
matrix, with squared signal strength r=ρ². The probabilistic inputs are the four
Schur entry limits and the joint bulk and coupling bounds. -/
theorem spherical_posterior_gap_of_overlap_equations (p q : ℕ → ℕ) (ρ : ℝ)
    {γx γy x y : ℝ} (ha : 0 < γx) (hb : 0 < γy) (hr : 0 < ρ^2) (hr₁ : ρ^2 < 1)
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (he : oracleOverlapEquations γx γy (ρ^2) x y)
    (P : ∀ n, Measure (Ω n)) (data : ∀ n, Ω n → SphericalSample n (p n) (q n))
    (U : ∀ n, Ω n → Matrix I[p n,q n] I[p n,q n] ℝ) (hU : ∀ n ω, (U n ω)ᵀ * U n ω = 1)
    {b C : ℝ} (hbulk : 0 < b) (hC : 0 ≤ C) :
    let M := oraclePlantedSchur γx γy (ρ^2) x y
    let B := fun n ω ↦ sphericalPosteriorSignalBlocks n (p n) (q n) ρ (data n ω) (U n ω)
    let κ := fun n ω ↦ sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data n ω)
    (∀ i j, TendsToZeroInProbability P
      (fun n ω ↦ signalSchurComplement (B n ω) i j - M i j)) →
    Tendsto (fun n ↦ P n {ω | b • 1 ≤ (B n ω).toBlocks₂₂ ∧ ‖(B n ω).toBlocks₁₂‖ ≤ C}ᶜ)
      atTop (𝓝 0) →
    let m := min b M.trace / (1 + C / b)^2
    0 < m ∧ TendsToZeroInProbability P (fun n ω ↦ (κ n ω).1) ∧
      ∀ g < m, Tendsto (fun n ↦ P n {ω | (κ n ω).2 - (κ n ω).1 < g}) atTop (𝓝 0) := by
  obtain ⟨_,hM,hrank,_⟩ := oraclePlantedSchur_of_interior_overlaps ha hb hr hr₁ hx hy he
  exact spherical_posterior_gap_of_rankOne_schur p q ρ P data U hU _ hM hrank hbulk hC

end Papers.arxiv_2612_50207
