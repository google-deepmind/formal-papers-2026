/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneDeletedWeight
public import Papers.arxiv_2612_50207.HatRegularityNeighborhood
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! # Finite Schur edge regularity after deleting the constant direction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- When the sample size tends to infinity, replacing one eigenvalue by an arbitrary real
number preserves weak convergence of the empirical spectral measure. -/
theorem hasWeakHatLimit_update {α : Type*} {l : Filter α} {N : α → ℕ}
    {h : ∀ a, Fin (N a) → ℝ} {μ : Measure ℝ} (hw : HasWeakHatLimit l N h μ)
    (hN : Tendsto N l atTop) (j : ∀ a, Fin (N a)) (v : α → ℝ) :
    HasWeakHatLimit l N (fun a ↦ Function.update (h a) (j a) (v a)) μ := by
  intro f
  let D (a : α) := f (v a) - f (h a (j a))
  have h_inv : Tendsto (fun a ↦ (N a : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hsmall : Tendsto (fun a ↦ (N a : ℝ)⁻¹ * D a) l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun a ↦ (N a : ℝ)⁻¹ * (2 * ‖f‖))
    · intro a
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N a : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [D, dist_eq_norm] using f.dist_le_two_norm (v a) (h a (j a))
    · simpa only [zero_mul] using h_inv.mul_const (2 * ‖f‖)
  have heq (a : α) : (∑ i, (f (Function.update (h a) (j a) (v a) i) - f (h a i))) = D a := by
    rw [Finset.sum_eq_single (j a)]
    · simp [D]
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · simp
  have hp := (hw f).add hsmall
  rw [add_zero] at hp
  apply hp.congr'
  filter_upwards with a
  have ha := heq a
  rw [Finset.sum_sub_distrib] at ha
  change (N a : ℝ)⁻¹ * _ + (N a : ℝ)⁻¹ * D a = (N a : ℝ)⁻¹ * _
  rw [← mul_add, ← ha]
  ring

/-- At a level tending to an interior population edge, the effective spectrum used for
sample centering satisfies the same regularity conditions as the original hat spectrum.
All finite transforms retain divisor `N a`. -/
theorem hatSpectral_effective_regular {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (x T : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : Bool) (j : ∀ a, Fin (N a)) {γ H e u x₀ : ℝ}
    (he : 0 < e) (hH : e^2 < H) (hγ : 0 < γ) (hx₀ : 0 < x₀)
    (hu : u ∈ Ioo 0 (e/(H-e^2))) (hT : Tendsto T l (𝓝 e))
    (hmax : Tendsto (fun a ↦ ⨆ i, h a i) l (𝓝 H)) (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hratio : Tendsto (fun a ↦ (p a : ℝ)/N a) l (𝓝 γ)) (hx : Tendsto x l (𝓝 x₀))
    (hnn : ∀ᶠ a in l, ∀ i, 0 ≤ h a i) (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (hroot : hatLimitEquation μ e u = γ)
    (hN : Tendsto N l atTop) (hj : c = true → ∀ᶠ a in l, h a (j a) = 0) :
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ a in l, SchurEdgeRegularAt (p a) (x a)
      (if c then Function.update (h a) (j a) ((T a)^2) else h a) b B (T a) := by
  let k (a : α) := if c then Function.update (h a) (j a) ((T a)^2) else h a
  have hkm : Tendsto (fun a ↦ ⨆ i, k a i) l (𝓝 H) := by
    apply hmax.congr'
    cases c with
    | false => exact Eventually.of_forall fun _ ↦ rfl
    | true =>
      filter_upwards [hj rfl, (hT.pow 2).eventually_lt hmax hH] with a hja ha
      exact (finiteSpectrumMax_update_eq (h a) (j a) (hja ▸ sq_nonneg (T a)) ha.le).symm
  have hkw : HasWeakHatLimit l N k μ := by
    cases c with
    | false => exact hw
    | true => exact hasWeakHatLimit_update hw hN j (fun a ↦ (T a)^2)
  have hkn : ∀ᶠ a in l, ∀ i, 0 ≤ k a i := by
    filter_upwards [hnn] with a ha i
    cases c with
    | false => exact ha i
    | true =>
      by_cases hi : i = j a
      · simpa [k, hi] using sq_nonneg (T a)
      · simpa [k, Function.update_of_ne hi] using ha i
  obtain ⟨r, hr, b, hb, B, hB, hR⟩ := hatSpectral_regular_near_center l N p k x T μ
    he hH hγ hx₀ hu hT hkm hdim hratio hx hkn hs hkw hroot
  refine ⟨b, hb, B, hB, ?_⟩
  filter_upwards [hR] with a ha
  exact ha (T a) (by simpa only [sub_self, abs_zero] using hr.le)

end Papers.arxiv_2612_50207
