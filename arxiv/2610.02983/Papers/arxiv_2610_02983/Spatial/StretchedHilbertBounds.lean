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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertNorms

/-! Uniform N1, N2 and N5 bounds on the physical Hilbert state and regional control. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ}

private theorem sq_bound {a b c k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ k)
    (h : a ≤ c * b) : a ^ 2 ≤ k ^ 2 * b ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ ha (h.trans (mul_le_mul_of_nonneg_right hc hb)) 2

/-- A mesh-independent constant bounds the weighted mass in both directions, the
moment right inverse and the regional observation, on the actual Hilbert spaces. -/
theorem hilbert_numerical_bounds (F : ChartFamily d) {L : ℝ} (hL : 0 ≤ L)
    (ω₀ ω : Set (SpatialCoordinates d)) (hω₀ : MeasurableSet ω₀)
    (hcompact : IsCompact (closure ω₀)) (hω : IsOpen ω) (hinc : closure ω₀ ⊆ ω) :
    ∃ h₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h → h ≤ h₀ →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y) →
      ∀ (w : TimeWeight) (t : ℝ), h * w.q t ≤ 1 →
      let σ := ρ.multiplier w 0 t
      ∀ z : G.HilbertState,
        (σ.seminorm (G.hilbertReconstruction.RH z)) ^ 2 ≤ C * (G.hilbertStateSeminorm σ.value z)^2 ∧
        (G.hilbertStateSeminorm σ.value z)^2 ≤ C * (σ.seminorm (G.hilbertReconstruction.RH z))^2 ∧
        (σ.seminorm (G.hilbertLoadInterface.lift z))^2 ≤ C * (G.hilbertStateSeminorm σ.value z)^2 ∧
        (σ.observation ω₀ hω₀ (G.hilbertReconstruction.RH z))^2 ≤
          C * (G.hilbertControlSeminorm ω σ.value (G.hilbertObserve ω z))^2 := by
  obtain ⟨D, hD, HD⟩ := F.physical_mass_comparison hL
  obtain ⟨E, _, HE⟩ := F.physical_load_right_inverse hL
  obtain ⟨h₀, hh₀, B, _, HB⟩ := F.physical_observation hL ω₀ ω hω₀ hcompact hω hinc
  let K := max D (max E B)
  have hDK : D ≤ K := le_max_left _ _
  have hEK : E ≤ K := (le_max_left E B).trans (le_max_right _ _)
  have hBK : B ≤ K := (le_max_right E B).trans (le_max_right _ _)
  have hone : 1 ≤ K^2 := one_le_pow₀ (hD.trans hDK)
  refine ⟨h₀, hh₀, K^2, hone, ?_⟩
  intro N h hh hu hmesh G ρ hρ w t hm σ z
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective z
  rw [G.hilbertReconstruction_RH, G.hilbertStateSeminorm_encode, G.hilbertObserve_encode,
    G.hilbertControlSeminorm_encode]
  have hm' := HD N h hh hmesh ρ hρ w 0 t 1 (by norm_num) hm f
  have hl := (HE N h hh hmesh ρ hρ w 0 t 1 (by norm_num) hm f).2
  have ho := HB N h hh hu hmesh ρ hρ w 0 t 1 (by norm_num) hm f
  simp only [SpatialProfile.scaled_one] at hm' hl ho
  have hLift : G.hilbertLoadInterface.lift (G.massCoordinates f) = G.loadLift f := by
    change G.loadLift (G.massCoordinates.symm (G.massCoordinates f)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hLift]
  have hn : 0 ≤ G.nodalNorm σ.value f := Real.sqrt_nonneg _
  have hobs : 0 ≤ G.observedNorm ω σ.value (G.observe ω f) := Real.sqrt_nonneg _
  exact ⟨sq_bound (apply_nonneg _ _) hn hDK hm'.2, sq_bound hn (apply_nonneg _ _) hDK hm'.1,
    sq_bound (apply_nonneg _ _) hn hEK hl, sq_bound (apply_nonneg _ _) hobs hBK ho⟩

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
