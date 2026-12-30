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

public import Papers.quantum_learning_and_measurement.StopBridgeBayes

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


theorem angular_value (x : ℝ) : angular x = (Real.arccos (Real.cos x))^2 := by
  have he := Real.arccos_cos (abs_nonneg _) (wrap_abs x)
  rw [Real.cos_abs,wrap_cos] at he
  rw [he,sq_abs]
  rfl

theorem angular_continuous : Continuous angular := by
  rw [show angular = fun x => (Real.arccos (Real.cos x))^2 from funext angular_value]
  fun_prop

theorem same_angle (h : (x : Real.Angle) = (y : Real.Angle)) : angular x = angular y := by
  simp only [angular,wrap,h]

theorem angular_chord (t : ℝ) : angular t ≤ (π/2)^2 * chord t := by
  have he := Real.mul_le_sin (by positivity : 0 ≤ |wrap t|/2)
    (div_le_div_of_nonneg_right (wrap_abs t) (by norm_num))
  have ht : |wrap t| ≤ π * Real.sin (|wrap t|/2) := by
    rw [div_mul_eq_mul_div,div_le_iff₀' Real.pi_pos] at he
    linarith only [he]
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hy : Real.sin (|wrap t|/2)^2 = chord t / 4 := by
    have hx := chord_formula |wrap t|
    rw [chord,Real.cos_abs,wrap_cos] at hx
    rw [chord,hx]
    ring
  rw [sq_abs,mul_pow,hy] at h
  rw [angular]
  linarith only [h]

theorem chord_move (a b θ : ℝ) :
    chord (a-θ) ≤ chord (b-θ) + 2 * |wrap (a-b)| := by
  have he : Real.cos (a-θ) = Real.cos (wrap (a-b) + (b-θ)) := by
    rw [Real.cos_add,wrap_cos,wrap_sin,← Real.cos_add]
    ring_nf
  have hh := Real.abs_cos_sub_cos_le (b-θ) (wrap (a-b) + (b-θ))
  rw [show b - θ - (wrap (a-b) + (b-θ)) = -wrap (a-b) by ring,abs_neg,← he] at hh
  rw [chord,chord]
  linarith only [(abs_le.mp hh).2]

/-- Fields of `Bins` for the companion construction: `index`, `measurable`. -/
structure Bins (Ω : Type) where
  /-- `Bins.index` has type `ℝ → Ω`. -/
  index : ℝ → Ω
  /-- `Bins.measurable` has type `∀ i, MeasurableSet {x | index x = i}`. -/
  measurable : ∀ i, MeasurableSet {x | index x = i}

omit [Fintype Ω] in
theorem select [Finite Ω] (U : Ω → Set ℝ) [LinearOrder Ω] (h : ∀ i, MeasurableSet (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ q : Bins Ω, ∀ x, x ∈ U (q.index x) := by
  let _ := Fintype.ofFinite Ω
  classical
  let s (x : ℝ) := univ.filter (fun i => x ∈ U i)
  have hn (x : ℝ) : (s x).Nonempty := by
    obtain ⟨i,hi⟩ := hc x
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let idx (x : ℝ) := (s x).min' (hn x)
  have hm (x : ℝ) : x ∈ U (idx x) := (mem_filter.mp (min'_mem _ (hn x))).2
  have hl (x : ℝ) (i : Ω) (hi : x ∈ U i) : idx x ≤ i :=
    min'_le (s x) i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  refine ⟨⟨idx,fun i => ?_⟩,hm⟩
  have he : {x | idx x = i} = U i ∩ ⋂ j : Ω, ⋂ _ : j < i, (U j)ᶜ := by
    ext x
    constructor
    · intro hx
      change idx x = i at hx
      subst i
      exact ⟨hm x,Set.mem_iInter₂.mpr (fun j hj hj' => hj.not_ge (hl x j hj'))⟩
    · rintro ⟨hi,hj⟩
      exact (hl x i hi).antisymm (le_of_not_gt fun hc' =>
        Set.mem_iInter₂.mp hj _ hc' (hm _))
  rw [he]
  exact (h i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (h j).compl)

theorem quantize {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Bins Ω) (g : Ω → ℝ),
      ∀ x θ, chord (g (q.index x) - θ) ≤ chord (x-θ) + ε := by
  let U (y : ℝ) := {x : ℝ | angular (y-x) < (ε/2)^2}
  have ho (y : ℝ) : IsOpen (U y) :=
    isOpen_lt (angular_continuous.comp (continuous_const.sub continuous_id')) continuous_const
  have hc : Set.Icc (-π) π ⊆ ⋃ y : ℝ, U y := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change angular (x-x) < _
    rw [sub_self,angular_value,Real.cos_zero,Real.arccos_one,zero_pow (by decide : 2 ≠ 0)]
    exact pow_pos (half_pos hε) 2
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  have ht (x : ℝ) : ∃ y : ↥s, x ∈ U y := by
    obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (hs (show wrap x ∈ Set.Icc (-π) π from
      abs_le.mp (wrap_abs _)))
    refine ⟨⟨y,hy⟩,?_⟩
    change angular (y-x) < _
    rw [same_angle (y := y-wrap x) (by simp only [Real.Angle.coe_sub,wrap_coe])]
    exact h
  obtain ⟨q,hq⟩ := select (fun y : ↥s => U y) (fun y => (ho y).measurableSet) ht
  refine ⟨↥s,inferInstance,q,Subtype.val,fun x θ => (chord_move (q.index x).val x θ).trans ?_⟩
  have ha := sq_le_sq.mp (show wrap ((q.index x).val-x)^2 ≤ (ε/2)^2 from le_of_lt (hq x))
  rw [abs_of_pos (half_pos hε)] at ha
  linarith only [ha]

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
