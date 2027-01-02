/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedTraceConcentration
public import Papers.arxiv_2612_50207.PenaltyTraceLipschitz
import Mathlib.Tactic

/-! # A finite net bound for the centered smoothed trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix Real

variable {n p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "J" => Fin p ⊕ Fin q

/-- A radius-`r` net bounds the probability of a large centered trace entry anywhere
in the penalty set. Moving from a point to the net changes both the observed entry
and its expectation. The outer probability bound does not require measurability of
the penalty set. -/
theorem gaussian_smoothedRidgeTraceMatrix_finiteNet_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → EuclideanSpace ℝ J) (m : EuclideanSpace ℝ J) (S : Matrix J J ℝ)
    (hS : S.PosSemidef) (hi : iIndepFun R P) (hlaw : ∀ k, HasLaw (R k) (multivariateGaussian m S) P)
    (hn : 0 < n) (dim : 2 ≤ Fintype.card J) {ℓ η D M r : ℝ}
    (hℓ : 0 < ℓ) (hη : 0 < η) (hη' : η ≤ 1) (hD : ((p:ℝ)+q)/n ≤ D)
    (hM : 0 < M) (hSM : Matrix.instL2OpNormedAddCommGroup.norm S ≤ M)
    (c : Bool) (i j : Fin 2) (K : Set (ℝ × ℝ)) (hK : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2)
    (N : Finset (ℝ × ℝ)) (hNK : ∀ z ∈ N, z ∈ K)
    (hcover : ∀ z ∈ K, ∃ z' ∈ N, dist z z' ≤ r) (t : ℝ) (ht : 0 ≤ t) :
    let G := fun (z : ℝ × ℝ) (ω : Ω) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows R m c ω)) dim z.1 z.2 η i j
    P.real {ω | ∃ z ∈ K, t + (8*D/(ℓ*η^2))*r ≤ |G z ω - ∫ w, G z w ∂P|} ≤
      2*(N.card:ℝ)*exp (-(ℓ/(18*π^2*D^2*M))*n*η^4*t^2) := by
  classical
  intro G
  let E (z : ℝ × ℝ) := ∫ ω, G z ω ∂P
  let L := 4*D/(ℓ*η^2)
  let B := 2*exp (-(ℓ/(18*π^2*D^2*M))*n*η^4*t^2)
  let bad (z : ℝ × ℝ) := {ω | t ≤ |G z ω - E z|}
  have single (z : ℝ × ℝ) (hz : z ∈ K) := gaussian_smoothedRidgeTraceMatrix_entry_tail
    P R m S hS hi hlaw hn dim hℓ (hK z hz).1 (hK z hz).2 hη hη' hD hM hSM c i j
  have hiG : ∀ z ∈ K, Integrable (G z) P := fun z hz ↦ (single z hz).1
  have hE := expected_smoothedRidgeTraceMatrix_penalty_lipschitzOnWith
    P R m c dim hℓ hη hD K hK i j hiG
  have hL : 0 ≤ L := by
    have hD₀ : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
    dsimp only [L]
    positivity
  have net_subset : {ω | ∃ z ∈ K, t + (8*D/(ℓ*η^2))*r ≤ |G z ω - E z|} ⊆
      ⋃ z ∈ N, bad z := by
    rintro ω ⟨z,hz,hex⟩
    obtain ⟨u,hu,hzu⟩ := hcover z hz
    have huK := hNK u hu
    refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
    have hobs := (smoothedRidgeTraceMatrix_penalty_lipschitzOnWith R m c ω dim hℓ hη hD K hK i j
      ).dist_le_mul z hz u huK
    have hmean := hE.dist_le_mul z hz u huK
    change dist (G z ω) (G u ω) ≤ (Real.toNNReal L : ℝ) * dist z u at hobs
    change dist (E z) (E u) ≤ (Real.toNNReal L : ℝ) * dist z u at hmean
    have obs : |G z ω - G u ω| ≤ L*r :=
      (by simpa only [Real.dist_eq, Real.coe_toNNReal _ hL] using hobs :
        |G z ω - G u ω| ≤ L * dist z u).trans (mul_le_mul_of_nonneg_left hzu hL)
    have mean : |E z-E u| ≤ L*r :=
      (by simpa only [Real.dist_eq, Real.coe_toNNReal _ hL] using hmean :
        |E z-E u| ≤ L * dist z u).trans (mul_le_mul_of_nonneg_left hzu hL)
    have decomp : G z ω - E z = (G z ω - G u ω) - (E z - E u) + (G u ω - E u) := by ring
    have bound := (abs_add_le ((G z ω-G u ω)-(E z-E u)) (G u ω-E u)).trans
      (add_le_add_left (abs_sub _ _) _)
    rw [decomp] at hex
    have scale : 8*D/(ℓ*η^2) = L+L := by dsimp only [L]; ring
    rw [scale, add_mul] at hex
    change t ≤ |G u ω - E u|
    linarith only [hex, bound, obs, mean]
  calc
    _ ≤ P.real (⋃ z ∈ N, bad z) := measureReal_mono (μ := P) net_subset (measure_ne_top P _)
    _ ≤ ∑ z ∈ N, P.real (bad z) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ N, B := Finset.sum_le_sum fun z hz ↦ (single z (hNK z hz)).2 t ht
    _ = _ := by simp [B]; ring

end Papers.arxiv_2612_50207
