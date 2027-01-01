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

public import Papers.sandpile_density.RealBox
public import Papers.sandpile_density.Foundations.PercolationBasic
public import Papers.sandpile_density.Foundations.SandpileLeastAction

/-!
# Keeping a finite attachment inside a box

Moving each face in by the same small amount changes the volume by
arbitrarily little. At large scales the margin accommodates every site
of a prescribed finite pattern, uniformly in the source.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

/-- A closed box in the coordinates of the rescaled lattice. -/
def axisBox {d : ℕ} (a b : Fin d → ℝ) : Set (Space d) :=
  {x : Space d | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- The inner box is chosen before the source and the pile size.
The pattern need not contain its root. -/
theorem exists_inner_box {d : ℕ} (hd : d ≠ 0) (a b : Fin d → ℝ) (S : Finset (Site d))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' b' : Fin d → ℝ, volume.real (axisBox a b) - δ ≤ volume.real (axisBox a' b') ∧
      ∀ᶠ n : ℕ in atTop, ∀ o x : Site d, scaledPosition d o n x ∈ axisBox a' b' →
        scaledPosition d o n x ∈ axisBox a b ∧
          ∀ y ∈ S, scaledPosition d o n (x + y) ∈ axisBox a b := by
  let V (t : ℝ) := ∏ i, max ((b i - t) - (a i + t)) 0
  have hc : Continuous V := continuous_finsetProd _ fun _ _ => by fun_prop
  obtain ⟨r, hr, hvol⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) δ hδ
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have hclose : dist (V t) (V 0) < δ :=
    hvol (show dist t 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hr)
  refine ⟨fun i => a i + t, fun i => b i - t, ?_, ?_⟩
  · have he : V 0 = volume.real (axisBox a b) := by
      simp only [axisBox, volume_real_box, V, sub_zero, add_zero]
    rw [← he, axisBox, volume_real_box]
    rw [Real.dist_eq, abs_lt] at hclose
    change V 0 - δ ≤ V t
    linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ y ∈ S, ∀ i, |(scale d n)⁻¹ * toEuclidean y i| < t := by
    refine (eventually_all_finset S).2 fun y _ => eventually_all.2 fun i => ?_
    have h := (tendsto_inv_atTop_zero.comp (tendsto_scale_atTop hd)).mul_const (toEuclidean y i)
    rw [zero_mul] at h
    simpa only [Real.dist_eq, sub_zero, Function.comp_apply] using Metric.tendsto_nhds.mp h t ht
  filter_upwards [hsmall] with n hn o x hx
  constructor
  · intro i
    obtain ⟨hl, hu⟩ := hx i
    constructor <;> linarith
  · intro y hy i
    have he : scaledPosition d o n (x + y) =
        scaledPosition d o n x + (scale d n)⁻¹ • toEuclidean y := by
      rw [scaledPosition, scaledPosition, toEuclidean_add, add_sub_right_comm, smul_add]
    rw [he, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨hl, hu⟩ := hx i
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hn y hy i)
    constructor <;> linarith

end SandpileIntegration

end

end Papers.sandpile_density
