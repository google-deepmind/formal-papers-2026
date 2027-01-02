/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Simultaneous local-law bounds on growing finite grids -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Filter Set
open scoped Topology

/-- All grid estimates hold on the typical event except on a set whose probability is bounded
by the probability of its complement plus one error probability per grid point. -/
theorem finiteGridLocalLaw_failure_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Set Ω) (bad : J → Set Ω)
    (δ : ℝ) (htail : ∀ j, P.real (bad j) ≤ δ) :
    P.real (G \ ⋃ j, bad j)ᶜ ≤ P.real Gᶜ + Fintype.card J * δ := by
  have hcover : (G \ ⋃ j, bad j)ᶜ ⊆ Gᶜ ∪ ⋃ j, bad j := by
    intro ω hω
    by_cases hG : ω ∈ G
    · exact Or.inr (by_contra fun h ↦ hω ⟨hG, h⟩)
    · exact Or.inl hG
  apply (measureReal_mono hcover).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right
  apply (measureReal_iUnion_fintype_le bad).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ htail j))

/-- Uniform cubic tails at individual grid points suffice for simultaneous control on any
sequence of finite grids with at most n+1 points eventually. -/
theorem finiteGridLocalLaw_highProbability {Ω J : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (J n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n, Set (Ω n)) (bad : ∀ n, J n → Set (Ω n))
    (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    (hcard : ∀ᶠ n in atTop, Fintype.card (J n) ≤ n+1)
    (htail : ∀ᶠ n in atTop, ∀ j, (P n).real (bad n j) ≤ (n:ℝ)^(-3:ℝ)) :
    let good := fun n ↦ G n \ ⋃ j, bad n j
    Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (good n)) atTop (𝓝 1) := by
  intro good
  have decay (k : ℝ) (hk : 0 < k) :
      Tendsto (fun n : ℕ ↦ (n:ℝ)^(-k)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hk).comp tendsto_natCast_atTop_atTop
  have hupper := (hG.add (decay 2 (by norm_num))).add (decay 3 (by norm_num))
  simp only [add_zero] at hupper
  have hfail : Tendsto (fun n ↦ (P n).real (good n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun _ ↦ measureReal_nonneg)
    filter_upwards [hcard, htail, eventually_gt_atTop (0 : ℕ)] with n hsize hbad hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hsize' : (Fintype.card (J n):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hsize
    have hfactor : (n:ℝ) * (n:ℝ)^(-3:ℝ) = (n:ℝ)^(-2:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn']
      norm_num
    calc
      (P n).real (good n)ᶜ ≤ _ := finiteGridLocalLaw_failure_le (P n) (G n) (bad n) _ hbad
      _ ≤ (P n).real (G n)ᶜ + ((n:ℝ)+1)*(n:ℝ)^(-3:ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hsize' (by positivity)) _
      _ = _ := by rw [add_mul, one_mul, hfactor, add_assoc]
  refine ⟨hfail, ?_⟩
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub hfail
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have hcover := measureReal_union_le (μ := P n) (good n) (good n)ᶜ
  rw [union_compl_self, probReal_univ] at hcover
  change 1 - _ ≤ (P n).real (good n)
  linarith only [hcover]

end Papers.arxiv_2612_50207
