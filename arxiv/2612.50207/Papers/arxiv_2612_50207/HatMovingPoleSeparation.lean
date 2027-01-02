/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeBranch
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # Separation of the moving parameter from the poles of the signed weights -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- A common lower bound for the finite denominators and both conventions for the
distance to a pole, expressed in terms of the limiting parameters. -/
noncomputable def hatPoleMargin (H t u γ : ℝ) : ℝ :=
  (1+u*(t-H/t))/2/(1+t+H/t)/(1+γ)

/-- Uniform separation from all poles of nonzero signed weights, before and after
dividing the parameter by the aspect ratio. Zero weights satisfy the denominator
bound as well. -/
theorem hatSpectral_moving_pole_separation {α : Type*} (l : Filter α) (N : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T U Γ : α → ℝ) {H t u γ : ℝ}
    (hT : Tendsto T l (𝓝 t)) (hU : Tendsto U l (𝓝 u)) (hΓ : Tendsto Γ l (𝓝 γ))
    (ht : 0 < t) (hH : t^2 < H) (hu : u ∈ Ioo 0 (t/(H-t^2))) (hγ : 0 < γ)
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H)) (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) :
    let c := hatPoleMargin H t u γ
    0 < c ∧ ∀ᶠ a in l, ∀ j,
      let r := finiteSchurWeights (h a) (T a) j
      c ≤ 1+U a*r ∧ (r ≠ 0 → c ≤ |U a+1/r| ∧ c ≤ |U a/Γ a+1/(Γ a*r)|) := by
  intro c
  let d := (1+u*(t-H/t))/2
  let B := 1+t+H/t
  let G := 1+γ
  have hd₀ := hatDen_pos ht hH hu (le_refl H)
  have hd : 0 < d := half_pos hd₀
  have hB₁ : 1 ≤ B := by
    dsimp [B]
    linarith only [ht,div_nonneg ((sq_nonneg t).trans hH.le) ht.le]
  have hB := zero_lt_one.trans_le hB₁
  have hG₁ : 1 ≤ G := by dsimp [G]; linarith
  have hG := zero_lt_one.trans_le hG₁
  have hc : 0 < c := div_pos (div_pos hd hB) hG
  have hc' : c ≤ d/B := div_le_self (div_nonneg hd.le hB.le) hG₁
  have hcd : c ≤ d := hc'.trans (div_le_self hd.le hB₁)
  let Hn (a : α) := ⨆ j, h a j
  have hlow : Tendsto (fun a ↦ 1+U a*(T a-Hn a/T a)) l (𝓝 (1+u*(t-H/t))) :=
    tendsto_const_nhds.add (hU.mul (hT.sub (hmax.div hT ht.ne')))
  have hhigh : Tendsto (fun a ↦ T a+Hn a/T a) l (𝓝 (t+H/t)) := hT.add (hmax.div hT ht.ne')
  refine ⟨hc,?_⟩
  filter_upwards [hnn,hT.eventually_const_lt ht,hU.eventually_const_lt hu.1,
    hΓ.eventually_const_lt hγ,hΓ.eventually_lt_const (show γ<G by dsimp [G]; linarith),
    hlow.eventually_const_lt (half_lt_self hd₀),
    hhigh.eventually_lt_const (show t+H/t < B by dsimp [B]; linarith)]
    with a ha hta hua hga hGa hda hBa j
  let r := finiteSchurWeights (h a) (T a) j
  have hj : h a j/T a ≤ Hn a/T a :=
    div_le_div_of_nonneg_right (le_ciSup (finite_range (h a)).bddAbove j) hta.le
  have hr : |r| ≤ B := by
    apply le_trans _ hBa.le
    apply abs_le.mpr
    change -(T a + Hn a/T a) ≤ T a-h a j/T a ∧ T a-h a j/T a ≤ T a+Hn a/T a
    constructor <;> linarith only [hta,hj,div_nonneg (ha j) hta.le]
  have hD : d ≤ 1+U a*r := hda.le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hj (T a)) hua.le) 1)
  refine ⟨hcd.trans hD, ?_⟩
  intro hr₀
  change r ≠ 0 at hr₀
  have hdpos : 0 < 1+U a*r := hd.trans_le hD
  have hprod : (U a+1/r)*r = 1+U a*r := by rw [add_mul, div_mul_cancel₀ _ hr₀, add_comm]
  have hraw : d/B ≤ |U a+1/r| := by
    apply (div_le_iff₀ hB).mpr
    calc
      d ≤ |1+U a*r| := (abs_of_pos hdpos).symm ▸ hD
      _ = |U a+1/r| * |r| := by rw [← abs_mul,hprod]
      _ ≤ |U a+1/r| * B := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  refine ⟨hc'.trans hraw, ?_⟩
  change d/B/G ≤ _
  apply (div_le_iff₀ hG).mpr
  have heq : (U a/Γ a+1/(Γ a*r))*Γ a = U a+1/r := by field_simp [hga.ne',hr₀]
  calc
    d/B ≤ |U a+1/r| := hraw
    _ = |U a/Γ a+1/(Γ a*r)| * Γ a := by rw [← heq,abs_mul,abs_of_pos hga]
    _ ≤ |U a/Γ a+1/(Γ a*r)| * G := mul_le_mul_of_nonneg_left hGa.le (abs_nonneg _)

end Papers.arxiv_2612_50207
