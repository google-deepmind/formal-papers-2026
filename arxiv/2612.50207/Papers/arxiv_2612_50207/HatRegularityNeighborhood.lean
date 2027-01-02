/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurEdgeRegularAt
public import Papers.arxiv_2612_50207.SchurRegularityNeighborhood
public import Papers.arxiv_2612_50207.HatMovingPoleSeparation
public import Papers.arxiv_2612_50207.HatMovingShiftedSlope
public import Papers.arxiv_2612_50207.HatMovingCurvature
public import Papers.arxiv_2612_50207.HatMovingCriticalPoint
import Mathlib.Tactic

/-! # Uniform regularity near a convergent sequence of centers -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- If the center tends to an interior population level, the critical point, pole
distances, curvature and slope satisfy quantitative bounds on an entire interval of
fixed radius. The empirical spectrum and the center may vary together along the filter. -/
theorem hatSpectral_regular_near_center {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (x E : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ H e u x₀ : ℝ} (he : 0 < e) (hH : e^2 < H) (hγ : 0 < γ) (hx₀ : 0 < x₀)
    (hu : u ∈ Ioo 0 (e/(H-e^2))) (hE : Tendsto E l (𝓝 e))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H)) (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hratio : Tendsto (fun a ↦ (p a : ℝ)/N a) l (𝓝 γ)) (hx : Tendsto x l (𝓝 x₀))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (hroot : hatLimitEquation μ e u = γ) :
    ∃ r > (0 : ℝ), ∃ b > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ a in l,
      ∀ t : ℝ, |t-E a| ≤ r → SchurEdgeRegularAt (p a) (x a) (h a) b B t := by
  let F := l ×ˢ 𝓝 e
  let π : α × ℝ → α := Prod.fst
  let T : α × ℝ → ℝ := Prod.snd
  let k (z : α × ℝ) := h z.1
  let U (z : α × ℝ) := finiteSchurCriticalPoint (p z.1) (k z) z.2
  let G (z : α × ℝ) := (p z.1 : ℝ)/N z.1
  have hπ : Tendsto π F l := tendsto_fst
  have ht : Tendsto T F (𝓝 e) := tendsto_snd
  have hm : Tendsto (fun z ↦ ⨆ j, k z j) F (𝓝 H) := hmax.comp hπ
  have hg : Tendsto G F (𝓝 γ) := hratio.comp hπ
  have hW : HasWeakHatLimit F (N ∘ π) k μ := fun f ↦ (hw f).comp hπ
  have hN : ∀ᶠ z in F, 0 < N z.1 ∧ 0 < p z.1 := hπ.eventually hdim
  have hK : ∀ᶠ z in F, ∀ j, 0 ≤ k z j := hπ.eventually hnn
  have hU : Tendsto U F (𝓝 u) := finiteSchurCriticalPoint_tendsto_moving F
    (N ∘ π) (p ∘ π) k T μ he hH hγ hu ht hm hN hg hK hs hW hroot
  let d := e/(H-e^2)-u
  have hd : 0 < d := sub_pos.mpr hu.2
  have hD := (finiteSchurFirstPole_tendsto (N := N ∘ π) k ht hm hH).sub hU
  let κ := deriv (deriv (hatLimitMap μ γ e)) u
  obtain ⟨hcurv,hneg⟩ := hatSpectral_selected_curvature_tendsto F (N ∘ π) (p ∘ π) k T
    μ ht hU he hH hγ hu hm hN hK hs hW hroot
  let s := hatShiftedSlope μ x₀ e u
  have hsl := hatSpectral_moving_shiftedSlope_tendsto F (N ∘ π) (p ∘ π) k T (x ∘ π) μ
    he hH hγ hu ht hm hN hg (hx.comp hπ) hK hs hW hroot
  have hspos : 0 < s := hx₀.trans_le (hatShiftedSlope_bounds μ x₀ hs he hH hu).1
  obtain ⟨hpole,hpoles⟩ := hatSpectral_moving_pole_separation F (N ∘ π) k T U G
    ht hU hg he hH hu hγ hm hK
  let m := min (hatPoleMargin H e u γ) (min u (min d (min (-κ) s)))
  have hmpos : 0 < m := lt_min hpole (lt_min hu.1 (lt_min hd (lt_min (neg_pos.mpr hneg) hspos)))
  let b := m/2
  let B := max u (max (-κ) s) + 1
  have hbp : b ≤ hatPoleMargin H e u γ := (half_lt_self hmpos).le.trans (min_le_left ..)
  have hb : b < min u (min d (min (-κ) s)) := (half_lt_self hmpos).trans_le (min_le_right ..)
  obtain ⟨hbu,hbd,hbc,hbs⟩ := (show b < u ∧ b < d ∧ b < -κ ∧ b < s by
    simpa only [lt_min_iff] using hb)
  have hB : max u (max (-κ) s) < B := lt_add_one _
  have huB := (le_max_left u (max (-κ) s)).trans_lt hB
  have hrest := (le_max_right u (max (-κ) s)).trans_lt hB
  have hcB := (le_max_left (-κ) s).trans_lt hrest
  have hsB := (le_max_right (-κ) s).trans_lt hrest
  have hgood : ∀ᶠ z : α × ℝ in F, SchurEdgeRegularAt (p z.1) (x z.1) (k z) b B z.2 := by
    filter_upwards [ht.eventually_const_lt he,(ht.pow 2).eventually_lt hm hH,
      hU.eventually_const_lt hbu,hU.eventually_lt_const huB,hD.eventually_const_lt hbd,
      hcurv.neg.eventually_const_lt hbc,hcurv.neg.eventually_lt_const hcB,
      hsl.eventually_const_lt hbs,hsl.eventually_lt_const hsB,hpoles] with
      z htz htop huz hub hdz hcz hcb hsz hsb hz
    refine ⟨⟨htz,(Real.lt_sqrt htz.le).mpr htop⟩,⟨huz.le,hub.le⟩,hdz.le,
      ⟨hcz.le,hcb.le⟩,⟨hsz.le,hsb.le⟩,?_⟩
    intro j
    exact ⟨hbp.trans (hz j).1,fun hj ↦ ⟨hbp.trans ((hz j).2 hj).1,hbp.trans ((hz j).2 hj).2⟩⟩
  obtain ⟨r,hr,hrange⟩ := exists_radius_around_moving_center
    (Good := fun a t ↦ SchurEdgeRegularAt (p a) (x a) (h a) b B t) hgood hE
  exact ⟨r,hr,b,half_pos hmpos,B,hu.1.trans huB,hrange⟩

end Papers.arxiv_2612_50207
