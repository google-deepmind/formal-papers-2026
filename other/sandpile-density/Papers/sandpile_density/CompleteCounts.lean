module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.InnerBox
public import Papers.sandpile_density.ErgodicCounts

/-!
# Frequency of complete translated attachments

Each occurrence is counted at a root. Its defining event can depend on
arbitrarily distant bonds. The finite set S specifies which other vertices
must also lie inside the observation window. An inner box accounts for
the roots lost at the boundary, uniformly in the source.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

private theorem finite_in_window {J : Set (Space d)} (hJ : IsCompact J)
    {n : ℕ} (hn : 0 < n) (o : Site d) :
    {x : Site d | scaledPosition d o n x ∈ J}.Finite := by
  obtain ⟨T, hT⟩ := exists_test_finset (compact_support_indic hJ) (scale_pos d hn) (toEuclidean o)
  refine T.finite_toSet.subset fun x hx => hT x ?_
  rw [Set.indicator_of_mem (show (scale d n)⁻¹ • (toEuclidean x - toEuclidean o) ∈ J from hx)]
  exact one_ne_zero

private theorem sandwich_count {B D E : Set (Site d)} (hBD : B ⊆ D) (hDE : D ⊆ E)
    (hE : E.Finite) {t a v v' δ : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hv : v - δ ≤ v') (hl : |t * B.ncard - a * v'| ≤ δ)
    (hu : |t * E.ncard - a * v| ≤ δ) :
    |t * D.ncard - a * v| ≤ δ + a * δ := by
  have hb : (B.ncard : ℝ) ≤ D.ncard := by
    exact_mod_cast Set.ncard_le_ncard hBD (hE.subset hDE)
  have he : (D.ncard : ℝ) ≤ E.ncard := by
    exact_mod_cast Set.ncard_le_ncard hDE hE
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left hv ha,
      (abs_le.mp hl).1]
  · linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg ha hδ, (abs_le.mp hu).2]

/-- At scale n^(1/d) the number of complete occurrences per unit volume
converges to the probability of the event at the origin. One probability-one
set works for all positive-volume boxes, all finite patterns and all source
sequences of the indicated growth. -/
theorem ae_complete_box_count (hd : d ≠ 0) (p : unitInterval)
    {A : Set (Config d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ S : Finset (Site d), ∀ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ o : Site d, ‖toEuclidean o‖ ≤ C * scale d n →
          |({x : Site d | shiftConfig x ω ∈ A ∧ scaledPosition d o n x ∈ axisBox a b ∧
              ∀ y ∈ S, scaledPosition d o n (x + y) ∈ axisBox a b}.ncard : ℝ) /
            (n * volume.real (axisBox a b)) - (percolation d p).real A| ≤ ε := by
  filter_upwards [ae_window_count p hA] with ω hw
  intro a b hab S C ε hε
  let v := volume.real (axisBox a b)
  let q := (percolation d p).real A
  have hv : 0 < v := volume_real_box_pos a b hab
  have hq : 0 ≤ q := measureReal_nonneg
  let δ := ε * v / (q + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδq : δ + q * δ = ε * v := by
    unfold δ
    field_simp
    ring
  obtain ⟨a', b', hvol, hfit⟩ := exists_inner_box hd a b S hδ
  obtain ⟨hJ, hfr⟩ := compact_real_box a b
  obtain ⟨hK, hfr'⟩ := compact_real_box a' b'
  have hu := hw (axisBox a b) hJ hfr C δ hδ
  have hl := hw (axisBox a' b') hK hfr' C δ hδ
  filter_upwards [(tendsto_scale_atTop hd).eventually hu,
    (tendsto_scale_atTop hd).eventually hl, hfit, eventually_gt_atTop (0 : ℕ)]
    with n he hb hf hn o ho
  let B := {x : Site d | shiftConfig x ω ∈ A ∧ scaledPosition d o n x ∈ axisBox a' b'}
  let D := {x : Site d | shiftConfig x ω ∈ A ∧ scaledPosition d o n x ∈ axisBox a b ∧
    ∀ y ∈ S, scaledPosition d o n (x + y) ∈ axisBox a b}
  let E := {x : Site d | shiftConfig x ω ∈ A ∧ scaledPosition d o n x ∈ axisBox a b}
  have hBD : B ⊆ D := fun x hx => ⟨hx.1, hf o x hx.2⟩
  have hDE : D ⊆ E := fun _ hx => ⟨hx.1, hx.2.1⟩
  have hE : E.Finite := (finite_in_window hJ hn o).subset (fun _ hx => hx.2)
  have ht : 0 ≤ scale d n ^ (-(d : ℝ)) := Real.rpow_nonneg (scale_nonneg d n) _
  have h := sandwich_count hBD hDE hE ht hq hvol (hb (toEuclidean o) ho) (he (toEuclidean o) ho)
  rw [hδq, Real.rpow_neg (scale_nonneg d n), scale_rpow hd, inv_mul_eq_div] at h
  change |(D.ncard : ℝ) / (n * v) - q| ≤ ε
  have e : (D.ncard : ℝ) / (n * v) - q = ((D.ncard : ℝ) / n - q * v) / v := by
    rw [sub_div, mul_div_cancel_right₀ _ hv.ne', div_div]
  rw [e, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  exact h

end SandpileIntegration

end

end Papers.sandpile_density
