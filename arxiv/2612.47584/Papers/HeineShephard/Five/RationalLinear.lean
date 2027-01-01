/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rational approximation preserving linear relations

A pointwise approximation of the identity by rational-valued ℚ-linear
maps preserves any finite list of homogeneous rational relations exactly.
Strict inequalities persist eventually. We will apply the same map to
the coordinates of several Minkowski summands.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials Module Filter
open scoped Topology Pointwise

variable {d : ℕ}

/-- A sequence of rational approximations that preserves rational linear
relations. No continuity of the individual maps is asserted. -/
theorem rational_approximations :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x) := by
  let B := Module.Free.chooseBasis ℚ ℝ
  choose q _ _ hq using fun i => Real.exists_seq_rat_strictMono_tendsto (B i)
  let f (n : ℕ) := B.constr ℚ (fun i => q i n)
  refine ⟨f, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℚ (Set.range B) := by
    rw [B.span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa only [f, Basis.constr_basis] using hq i
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add, Rat.cast_add] using hx.add hy
  | smul a x _ hx =>
    simp only [map_smul, smul_eq_mul, Rat.cast_mul]
    rw [Rat.smul_def]
    exact hx.const_mul _

/-- Rationality is always with respect to the given coordinates. -/
def RationalVector (x : Space d) : Prop := ∀ i, ∃ q : ℚ, x i = q

theorem RationalVector.zero : RationalVector (0 : Space d) :=
  fun _ => ⟨0, by simp⟩

theorem RationalVector.neg {x : Space d} (hx : RationalVector x) : RationalVector (-x) := by
  intro i
  obtain ⟨q, hq⟩ := hx i
  exact ⟨-q, by simp [hq]⟩

theorem RationalVector.add {x y : Space d} (hx : RationalVector x) (hy : RationalVector y) :
    RationalVector (x + y) := by
  intro i
  obtain ⟨q, hq⟩ := hx i
  obtain ⟨r, hr⟩ := hy i
  exact ⟨q + r, by simp [hq, hr]⟩

theorem RationalVector.smul {x : Space d} (hx : RationalVector x) (q : ℚ) :
    RationalVector ((q : ℝ) • x) := by
  intro i
  obtain ⟨r, hr⟩ := hx i
  exact ⟨q * r, by simp [hr]⟩

/-- Apply f to each coordinate. -/
def specialize (f : ℝ →ₗ[ℚ] ℚ) : Space d →+ Space d where
  toFun x i := (f (x i) : ℝ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem specialize_rational (f : ℝ →ₗ[ℚ] ℚ) (x : Space d) :
    RationalVector (specialize f x) := fun i => ⟨f (x i), rfl⟩

theorem specialize_smul (f : ℝ →ₗ[ℚ] ℚ) {x : Space d} (hx : RationalVector x) (r : ℝ) :
    specialize f (r • x) = (f r : ℝ) • x := by
  ext i
  obtain ⟨q, hq⟩ := hx i
  change (f (r * x i) : ℝ) = (f r : ℝ) * x i
  rw [hq, mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, Rat.cast_mul, mul_comm]

theorem specialize_tendsto {f : ℕ → ℝ →ₗ[ℚ] ℚ}
    (h : ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x)) (x : Space d) :
    Tendsto (fun n => specialize (f n) x) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i => h (x i)

theorem eventually_nonnegative {f : ℕ → ℝ →ₗ[ℚ] ℚ}
    (h : ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x))
    {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ n in atTop, 0 ≤ (f n x : ℝ) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp
  · exact ((h x).eventually (lt_mem_nhds hp)).mono fun _ hn => le_of_lt hn

end Papers.HeineShephard.Comparison

end
