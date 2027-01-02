/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSubunitSchurLimit
import Mathlib.Tactic

/-! # A fixed-penalty gap from two exterior Schur determinants -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- Strict negativity at one exterior threshold persists at a larger threshold. The sample
Schur root count at both thresholds separates the two leading roots of each fit by a common
positive constant, with probability tending to one. -/
theorem positive_gap_of_exterior_schur_neg (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (Z : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ)
    {U : ∀ n, Matrix (J n) (J n) ℝ} {e : ∀ n, Fin 2 ⊕ κ n ≃ J n}
    (hU : ∀ n, IsUnit (U n)) (dim : ∀ n, 2 ≤ Fintype.card (J n))
    {g k x y ρ t : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : (candidateEdgeValues g k (x,y)).1 < t)
    (hneg : let z := exteriorTracePair g k x y t
      (schurFromTraces x y t ρ (dysonTraceMatrix t z.1 z.2)).det < 0)
    (hlim : ∀ s > (candidateEdgeValues g k (x,y)).1, ∀ c : Bool,
      let z := exteriorTracePair g k x y s
      let b := -ρ * exteriorScalarInverse g k (x,y) s / (z.1*z.2)
      HasExteriorSchurLimit P (Z c) U e x y s !![g/z.1,b; b,k/z.2]) :
    ∃ a > 0, ∀ c : Bool, Tendsto (fun n ↦ (P n).real {ω |
      leadingRidgeGap (dim n) x y (empiricalGram (Z c n ω)) < a}) atTop (𝓝 0) := by
  let z := exteriorTracePair g k x y
  let w := exteriorScalarInverse g k (x,y)
  let b (s : ℝ) := -ρ*w s / ((z s).1*(z s).2)
  let M (s : ℝ) := !![g/(z s).1,b s; b s,k/(z s).2]
  have htneg : (M t).det < 0 := by
    rw [← show schurFromTraces x y t ρ (dysonTraceMatrix t (z t).1 (z t).2) = M t from
      exteriorSchur_eq hg hk hx hy ht ρ]
    exact hneg
  have hz : ContinuousAt z t := (exteriorTracePair_analyticAt hg hk hx hy ht).continuousAt
  have hw : ContinuousAt w t := (exteriorScalarInverse_analyticAt hg hk hx hy ht).continuousAt
  have hu : 0 < (z t).1 := (exteriorTracePair_dyson_spec hg hk hx hy ht).1
  have hv : 0 < (z t).2 := (exteriorTracePair_dyson_spec hg hk hx hy ht).2.1
  have hb : ContinuousAt b t :=
    (continuousAt_const.mul hw).div (hz.fst.mul hz.snd) (mul_pos hu hv).ne'
  have hdet : ContinuousAt (fun s ↦ (M s).det) t := by
    simpa [M, Matrix.det_fin_two, Pi.sub_def, Pi.mul_def, Pi.div_def] using
      (((continuousAt_const (y := g)).div hz.fst hu.ne').mul
      ((continuousAt_const (y := k)).div hz.snd hv.ne')).sub (hb.mul hb)
  have hnear : ∀ᶠ s in 𝓝[>] t, (M s).det < 0 :=
    (hdet.tendsto.eventually_lt_const htneg).filter_mono nhdsWithin_le_nhds
  obtain ⟨v,hvneg,htv⟩ := (hnear.and self_mem_nhdsWithin).exists
  refine ⟨v-t,sub_pos.mpr htv,?_⟩
  intro c
  let r n (ω : Ω n) (i : Fin (Fintype.card (J n))) :=
    selectedRidgeRoot x y i (empiricalGram (Z c n ω))
  let first n := (0 : Fin 2).castLE (dim n)
  let second n := (1 : Fin 2).castLE (dim n)
  have tails (s : ℝ) (hs : (candidateEdgeValues g k (x,y)).1 < s) (hM : (M s).det < 0) :
      Tendsto (fun n ↦ (P n).real {ω | r n ω (first n) ≤ s ∨ s ≤ r n ω (second n)})
        atTop (𝓝 0) :=
    ((hlim s hs c).root_count hM hU hx hy dim).2
  have hsum := (tails t ht htneg).add (tails v (ht.trans htv) hvneg)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg)
  intro n
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  change r n ω (first n) - r n ω (second n) < v-t at hω
  simp only [mem_union, mem_ofPred_eq]
  by_contra! h
  linarith only [h.1.2, h.2.1, hω]

end Papers.arxiv_2612_50207.SphericalDesign
