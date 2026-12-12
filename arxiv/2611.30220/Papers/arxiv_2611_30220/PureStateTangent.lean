/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CurveTangent
public import Papers.arxiv_2611_30220.PosteriorErrorCurve

/-!
# Lemma 9: comparison with the tangent at a pure state

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ClassicalCurve

open Matrix MeasureTheory Set Representations Measurement
open scoped BigOperators ComplexOrder MatrixOrder

open Filter
open scoped Topology

/-- The tangent bound relative to a selected coordinate is strict except at that vertex. -/
theorem pointMass_tangent_bound {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X)) (i : X) :
    classicalSubentropy p ≤ 1 - p i ∧
      (classicalSubentropy p = 1 - p i ↔ p = pointMass i) := by
  obtain ⟨hpNonneg, hpSum⟩ := mem_simplexWeights.mp hp
  by_cases h : p = pointMass i
  · have hz := (classical_zero p hp).2.mpr ⟨i, h⟩
    rw [hz, (eq_pointMass_iff_probability_one p hp i).mp h, sub_self]
    exact ⟨le_rfl, iff_of_true rfl h⟩
  have hi : p i ≠ 1 := fun he ↦ h ((eq_pointMass_iff_probability_one p hp i).2 he)
  have hcard : 2 ≤ Fintype.card X := by
    by_contra! hsmall
    have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hi (by
      rw [← hpSum]
      exact (Finset.sum_eq_single i (fun j _ hji ↦ (hji (Subsingleton.elim j i)).elim)
        (fun hn ↦ (hn (Finset.mem_univ i)).elim)).symm)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 2 := ⟨Fintype.card X - 2, by omega⟩
  have hle : p i ≤ 1 := hpSum ▸ Finset.single_le_sum (fun j _ ↦ hpNonneg j) (Finset.mem_univ i)
  have hstrict := (classical_coordinate_bound_finite m hm p hp i).trans_lt
    (phi_lt_error m (sub_pos.mpr (lt_of_le_of_ne hle hi))
      (sub_le_self _ (hpNonneg i)))
  exact ⟨hstrict.le, iff_of_false hstrict.ne h⟩

private theorem tangent_bound_at_max {X : Type*} [Fintype X] [DecidableEq X] (b : X → ℝ)
    (hb : b ∈ Set.range (simplexCoordinates X)) :
    classicalSubentropy b ≤ mapError b ∧
      (classicalSubentropy b = mapError b ↔ ∃ i, b = pointMass i) ∧
      (classicalSubentropy b < mapError b ↔ ¬ ∃ i, b = pointMass i) := by
  obtain ⟨hbNonneg, hbSum⟩ := mem_simplexWeights.mp hb
  have : Nonempty X := by
    by_contra! he
    have : IsEmpty X := he
    have hs := hbSum
    simp at hs
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hg : IsGreatest (range b) (b i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi j (Finset.mem_univ j)
  rw [mapError, hg.csSup_eq]
  obtain ⟨hle, heq⟩ := pointMass_tangent_bound b hb i
  have he : classicalSubentropy b = 1 - b i ↔ ∃ j, b = pointMass j := by
    refine ⟨fun h ↦ ⟨i, heq.mp h⟩, ?_⟩
    rintro ⟨j, hj⟩
    have hj' : b j = 1 := (eq_pointMass_iff_probability_one b hb j).mp hj
    have hi' : b i ≤ 1 := hbSum ▸ Finset.single_le_sum (fun x _ ↦ hbNonneg x) (Finset.mem_univ i)
    exact heq.mpr ((eq_pointMass_iff_probability_one b hb i).mpr
      (le_antisymm hi' (hj' ▸ hi j (Finset.mem_univ j))))
  exact ⟨hle, he, ⟨fun h hp ↦ h.ne (he.mpr hp), fun h ↦ lt_of_le_of_ne hle (he.not.mpr h)⟩⟩

/-- In every dimension at least two, any smaller coefficient fails at arbitrarily small
positive MAP error. The witnesses have one distinguished mass and equal remaining masses. -/
theorem coefficient_one_sharp (m : ℕ) (c : ℝ) (hc : c < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b ∈ Set.range (simplexCoordinates (Option (Fin (m + 1)))),
      mapError b ∈ Ioo (0 : ℝ) δ ∧ c * mapError b < classicalSubentropy b := by
  have hnear : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0 : ℝ) (min δ (1 / 2)) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, lt_min hδ (by norm_num)⟩
  have hquot : ∀ᶠ e : ℝ in 𝓝[>] 0, c < phi m e / e :=
    (phi_div_error_tendsto_one m).eventually (Ioi_mem_nhds hc)
  obtain ⟨e, he, hratio⟩ := (hnear.and hquot).exists
  have heδ := lt_of_lt_of_le he.2 (min_le_left _ _)
  have hehalf := lt_of_lt_of_le he.2 (min_le_right _ _)
  have hmax : IsGreatest (range (extremalVector m e)) (1 - e) := by
    refine ⟨⟨none, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact le_rfl
    | some j =>
      change e / ((m + 1 : ℕ) : ℝ) ≤ 1 - e
      exact (div_le_self he.1.le (by exact_mod_cast Nat.succ_pos m)).trans (by linarith)
  have herr : mapError (extremalVector m e) = e := by rw [mapError, hmax.csSup_eq]; ring
  refine ⟨extremalVector m e, extremal_probability m ⟨he.1.le, by linarith⟩, ?_⟩
  rw [herr]
  exact ⟨⟨he.1, heδ⟩, (lt_div_iff₀ he.1).mp hratio⟩

/-- Lemma 9. The pure-state tangent majorizes subentropy, with equality exactly at the vertices.
The right derivative of the error curve is one, and no smaller coefficient works locally. -/
theorem lemma_nine {X : Type*} [Fintype X] [DecidableEq X] (b : X → ℝ)
    (hb : b ∈ Set.range (simplexCoordinates X)) :
    (classicalSubentropy b ≤ mapError b ∧
      (classicalSubentropy b = mapError b ↔ ∃ i, b = pointMass i) ∧
      (classicalSubentropy b < mapError b ↔ ¬ ∃ i, b = pointMass i)) ∧
    ∀ m : ℕ, HasDerivWithinAt (phi m) 1 (Icc 0 1) 0 ∧
      Tendsto (fun e ↦ phi m e / e) (𝓝[>] 0) (𝓝 1) ∧
      ∀ c < (1 : ℝ), ∀ δ > (0 : ℝ), ∃ p ∈ Set.range (simplexCoordinates (Option (Fin (m + 1)))),
        mapError p ∈ Ioo (0 : ℝ) δ ∧ c * mapError p < classicalSubentropy p := by
  refine ⟨tangent_bound_at_max b hb, fun m ↦ ⟨?_, phi_div_error_tendsto_one m,
    coefficient_one_sharp m⟩⟩
  exact (phi_hasDerivWithinAt_zero m).Ici_of_Ioi.mono (fun _ hx ↦ hx.1)

end Papers.arxiv_2611_30220.ClassicalCurve
