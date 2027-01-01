/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperAuditJointMoment
public import Papers.quantum_learning_and_measurement.ResetBridgeSimulation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite experiment that matches the full derivative
-/

noncomputable section
namespace QuantumLearning.Several

open StopBridge Reset.Precision Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Procedures E} {F : E → ℝ}
    {K : Set (E →L[ℝ] ℝ)} {g : E →L[ℝ] ℝ}
    {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ} {Y : Ω → ℝ}

variable [FiniteDimensional ℝ E]

/-- The strict margin gives an exact finite lottery even if the measured
response set is not closed at null records. -/
theorem finite_program (hs : ∀ v, ∃ z ∈ attainable B, √(F v) ≤ z v)
    {c b : ℝ} (hc : 0 < c) (hc' : c < 1) (hb : 0 ≤ b)
    (hg : ∀ v, g v ^ 2 ≤ c ^ 2 * b * F v) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
      Draw B Ω P ∧ Law P ∧ Reports P Y g b := by
  let z := (√(c^2*b))⁻¹ • g
  have h₀ : 0 ≤ c^2*b := by positivity
  have hz (v : E) : z v ≤ √(F v) := by
    change (√(c^2*b))⁻¹ * g v ≤ _
    rcases h₀.eq_or_lt with hp|hp
    · rw [← hp,Real.sqrt_zero,_root_.inv_zero,zero_mul]
      exact Real.sqrt_nonneg _
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hp),← Real.sqrt_mul h₀]
    exact Real.le_sqrt_of_sq_le (hg v)
  have he : √b • (c • z) = g := by
    have hr : √b * c = √(c^2*b) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le,mul_comm]
    rw [smul_smul, hr]
    rcases h₀.eq_or_lt with hp|hp
    · ext v
      have hv := hg v
      rw [← hp,zero_mul] at hv
      change √(c^2*b) * z v = g v
      rw [← hp,Real.sqrt_zero,zero_mul]
      nlinarith only [hv]
    · unfold z
      rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',one_smul]
  obtain ⟨x,hx,_⟩ := hs 0
  have hn : (convexHull ℝ (attainable B)).Nonempty := ⟨x,subset_convexHull ℝ _ hx⟩
  have hm := contract (convex_convexHull ℝ (attainable B)) hn
    (symmetric_hull (symmetric B)) (separating_limit hs hz) hc hc'
  obtain ⟨Ω,_,P,Y,hd,hl,hy⟩ := barycenter hm
  exact ⟨_,_,_,_,hd,hl,rescale_report hl hb hy he⟩

theorem simulate (hs : ∀ v, ∃ z ∈ attainable B, √(F v) ≤ z v)
    (hn : ∀ v, 0 ≤ F v)
    (hp : LawBound P (fun v => 8.982 * F v)) : Simulation P B 9 := by
  refine ⟨hp.toLaw, by norm_num, ?_⟩
  intro Y g hy
  have hr := hp.risk_nonnegative Y
  apply finite_program hs (c := 999/1000) (by norm_num) (by norm_num) (by positivity)
  intro v
  linarith only [hp.score hy v, mul_nonneg hr (hn v)]

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
