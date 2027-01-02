/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PositiveSchurFloor
public import Papers.arxiv_2612_50207.PosteriorSchurSeparation
import Mathlib.Tactic

/-! # A positive Schur limit bounds the least posterior eigenvalue away from zero -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Filter MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I[" p "," q "]" => Fin (p+1) ⊕ Fin (q+1)

private theorem least_posterior_of_positive_schur {n p q : ℕ} (ρ : ℝ)
    (data : SphericalSample n p q) (U : Matrix I[p,q] I[p,q] ℝ) (hU : Uᵀ * U = 1)
    (M : Two) {b d C : ℝ} (hb : 0 < b) (hd : 0 < d) (hM : d • 1 ≤ M) :
    let B := sphericalPosteriorSignalBlocks n p q ρ data U
    b • 1 ≤ B.toBlocks₂₂ → ‖B.toBlocks₁₂‖ ≤ C →
    min b d / (1+C/b)^2 - ‖signalSchurComplement B - M‖ ≤
      (sphericalPosteriorLowEigenvalues n p q ρ data).1 := by
  intro B hB hC
  let Z := fun i ↦ (data i).ofLp
  let S := empiricalGram Z
  let γx := ((p+1 : ℕ) : ℝ)/n
  let γy := ((q+1 : ℕ) : ℝ)/n
  let K := posteriorOracleMatrix S γx γy ρ
  let hK := posteriorOracleMatrix_isHermitian S (empiricalGram_posSemidef Z).isHermitian γx γy ρ
  let e := SphericalDesign.order p q
  let hT := orthogonalCoordinates_isHermitian K U hK e
  let N := Fintype.card I[p,q]
  let N' := Fintype.card (Fin 2 ⊕ (Fin p ⊕ Fin q))
  have hc : N' = N := Fintype.card_congr e
  have hn : 2 ≤ N' := by simp [N']
  let i : Fin N' := ⟨N'-1, by omega⟩
  let j : Fin N := ⟨N-1, by omega⟩
  have he := eigenvalues₀_orthogonalCoordinates K U hK hU e i j (by dsimp [i,j]; omega)
  exact (eigenvalues_of_positive_schur B hT M hb hd hB hM hC i).trans he.le

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- If the bulk and the limiting Schur complement have positive lower bounds and
the coupling is bounded with high probability, the least eigenvalue of the original
posterior matrix exceeds every threshold strictly below the congruence bound. -/
theorem spherical_posterior_floor_of_positive_schur (p q : ℕ → ℕ) (ρ : ℝ)
    (P : ∀ n, Measure (Ω n)) (data : ∀ n, Ω n → SphericalSample n (p n) (q n))
    (U : ∀ n, Ω n → Matrix I[p n,q n] I[p n,q n] ℝ)
    (hU : ∀ n ω, (U n ω)ᵀ * U n ω = 1)
    (M : Two) {b d C : ℝ} (hb : 0 < b) (hd : 0 < d) (hM : d • 1 ≤ M) :
    let B := fun n ω ↦ sphericalPosteriorSignalBlocks n (p n) (q n) ρ (data n ω) (U n ω)
    let κ := fun n ω ↦ (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data n ω)).1
    TendsToZeroInProbability P (fun n ω ↦ ‖signalSchurComplement (B n ω) - M‖) →
    Tendsto (fun n ↦ P n {ω | b • 1 ≤ (B n ω).toBlocks₂₂}ᶜ) atTop (𝓝 0) →
    Tendsto (fun n ↦ P n {ω | C < ‖(B n ω).toBlocks₁₂‖}) atTop (𝓝 0) →
    ∀ s < min b d / (1+C/b)^2, Tendsto (fun n ↦ P n {ω | κ n ω ≤ s}) atTop (𝓝 0) := by
  intro B κ hschur hbulk hcoupling s hs
  let m := min b d / (1+C/b)^2
  let err := fun n (ω : Ω n) ↦ ‖signalSchurComplement (B n ω) - M‖
  let E := fun n ↦ {ω | b • 1 ≤ (B n ω).toBlocks₂₂}ᶜ
  let F := fun n ↦ {ω | C < ‖(B n ω).toBlocks₁₂‖}
  let G := fun n ↦ {ω | m-s ≤ |err n ω|}
  have hu := (hbulk.add hcoupling).add (hschur (m-s) (sub_pos.mpr hs))
  simp only [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := (E n ∪ F n) ∪ G n) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hκ
  by_cases hB : b • 1 ≤ (B n ω).toBlocks₂₂
  · by_cases hC : ‖(B n ω).toBlocks₁₂‖ ≤ C
    · right
      change m-s ≤ |err n ω|
      rw [abs_of_nonneg (norm_nonneg _)]
      have hcomp : m - err n ω ≤ κ n ω :=
        least_posterior_of_positive_schur ρ (data n ω) (U n ω) (hU n ω) M hb hd hM hB hC
      change κ n ω ≤ s at hκ
      linarith only [hcomp, hκ]
    · exact Or.inl (Or.inr (lt_of_not_ge hC))
  · exact Or.inl (Or.inl hB)

end Papers.arxiv_2612_50207
