module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Manji-Jung, "The real roots of the
   Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France",
   arXiv:2612.15830 (v1), https://arxiv.org/abs/2612.15830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Auxiliary tools: simple roots through a parametrization, and counting zeros of `sin ∘ f`

* `derivative_eval_ne_zero_of_param`: if `p(y(v)) m(v) = F(v)` near `v₀`, `p(y(v₀)) = 0` and
  `F'(v₀) ≠ 0`, then `p'(y(v₀)) ≠ 0`.
* `rootMultiplicity_eq_one`: a root with nonvanishing derivative is simple.
* `encard_sin_eq_zero`: counting the zeros of `sin ∘ f` on an interval where `f` is injective
  with an open interval as image.
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial Filter Topology

/-- Simple roots through a smooth parametrization. -/
lemma derivative_eval_ne_zero_of_param {p : ℝ[X]} {y m F : ℝ → ℝ} {v₀ y' m' F' : ℝ}
    (hEq : (fun v => p.eval (y v) * m v) =ᶠ[𝓝 v₀] F) (hy : HasDerivAt y y' v₀)
    (hm : HasDerivAt m m' v₀) (hF : HasDerivAt F F' v₀) (hroot : p.eval (y v₀) = 0)
    (hF' : F' ≠ 0) : p.derivative.eval (y v₀) ≠ 0 := by
  intro h
  have h1 : HasDerivAt (fun v => p.eval (y v) * m v)
      (p.derivative.eval (y v₀) * y' * m v₀ + p.eval (y v₀) * m') v₀ :=
    HasDerivAt.mul (HasDerivAt.comp v₀ (p.hasDerivAt (y v₀)) hy) hm
  have h2 := h1.unique (hF.congr_of_eventuallyEq hEq)
  rw [h, hroot] at h2
  apply hF'
  rw [← h2]
  ring

/-- A root at which the derivative does not vanish is simple. -/
lemma rootMultiplicity_eq_one {p : ℝ[X]} {y : ℝ} (hp : p ≠ 0) (hroot : p.IsRoot y)
    (hd : p.derivative.eval y ≠ 0) : rootMultiplicity y p = 1 := by
  have h0 : 0 < rootMultiplicity y p := (rootMultiplicity_pos hp).mpr hroot
  have h1 : ¬ 1 < rootMultiplicity y p := fun h =>
    hd ((one_lt_rootMultiplicity_iff_isRoot hp).mp h).right
  omega

/-- Counting the zeros of `sin ∘ f` on `(a, b)` when `f` is injective there with image
`(lo, hi)`: they correspond to the integers `k` with `lo < kπ < hi`. -/
lemma encard_sin_eq_zero {f : ℝ → ℝ} {a b lo hi : ℝ} (hinj : Set.InjOn f (Set.Ioo a b))
    (himg : f '' Set.Ioo a b = Set.Ioo lo hi) :
    {φ | φ ∈ Set.Ioo a b ∧ Real.sin (f φ) = 0}.encard =
      {k : ℤ | lo < k * Real.pi ∧ k * Real.pi < hi}.encard := by
  have h1 : f '' {φ | φ ∈ Set.Ioo a b ∧ Real.sin (f φ) = 0} =
      (fun k : ℤ => (k : ℝ) * Real.pi) '' {k : ℤ | lo < k * Real.pi ∧ k * Real.pi < hi} := by
    ext x
    constructor
    · rintro ⟨φ, ⟨hφ, hs⟩, rfl⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      have hmem : f φ ∈ Set.Ioo lo hi := himg ▸ Set.mem_image_of_mem f hφ
      obtain ⟨hlo, hhi⟩ := hmem
      exact ⟨k, ⟨hk ▸ hlo, hk ▸ hhi⟩, hk⟩
    · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
      have hmem : (k : ℝ) * Real.pi ∈ f '' Set.Ioo a b := himg ▸ ⟨hlo, hhi⟩
      obtain ⟨φ, hφ, hfφ⟩ := hmem
      exact ⟨φ, ⟨hφ, by rw [hfφ]; exact Real.sin_int_mul_pi k⟩, hfφ⟩
  have hinj2 : Set.InjOn (fun k : ℤ => (k : ℝ) * Real.pi)
      {k : ℤ | lo < k * Real.pi ∧ k * Real.pi < hi} := fun k₁ _ k₂ _ h => by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h
  have hsub : {φ | φ ∈ Set.Ioo a b ∧ Real.sin (f φ) = 0} ⊆ Set.Ioo a b := fun _ hφ => hφ.left
  rw [← (hinj.mono hsub).encard_image, h1, hinj2.encard_image]

/-- Image of an open interval under a continuous strictly monotone map. -/
lemma image_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hf : StrictMonoOn f (Set.Icc a b)) :
    f '' Set.Ioo a b = Set.Ioo (f a) (f b) := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Ioo hab hc)
  rintro _ ⟨x, ⟨hxa, hxb⟩, rfl⟩
  exact ⟨hf ⟨le_rfl, hab⟩ ⟨hxa.le, hxb.le⟩ hxa, hf ⟨hxa.le, hxb.le⟩ ⟨hab, le_rfl⟩ hxb⟩

/-- Image of an open interval under a continuous strictly antitone map. -/
lemma image_Ioo_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hf : StrictAntiOn f (Set.Icc a b)) :
    f '' Set.Ioo a b = Set.Ioo (f b) (f a) := by
  refine Set.Subset.antisymm ?_ (intermediate_value_Ioo' hab hc)
  rintro _ ⟨x, ⟨hxa, hxb⟩, rfl⟩
  exact ⟨hf ⟨hxa.le, hxb.le⟩ ⟨hab, le_rfl⟩ hxb, hf ⟨le_rfl, hab⟩ ⟨hxa.le, hxb.le⟩ hxa⟩

/-- Transport of a counting problem along an injective map. -/
lemma encard_image_filter {f : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn f I) (p : ℝ → Prop) :
    {y | y ∈ f '' I ∧ p y}.encard = {x | x ∈ I ∧ p (f x)}.encard := by
  have h : {y | y ∈ f '' I ∧ p y} = f '' {x | x ∈ I ∧ p (f x)} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hp⟩
      exact ⟨x, ⟨hx, hp⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hp⟩
  have hsub : {x | x ∈ I ∧ p (f x)} ⊆ I := fun _ hx => hx.left
  rw [h, (hinj.mono hsub).encard_image]

/-- `(k : ℝ) π < m π / 4 ↔ 4 k < m` for integers. -/
lemma int_mul_pi_lt_iff (k m : ℤ) : (k : ℝ) * Real.pi < m * Real.pi / 4 ↔ 4 * k < m := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    have h' : ((4 * k : ℤ) : ℝ) < m := by
      push_cast
      nlinarith
    exact_mod_cast h'
  · intro h
    have h' : ((4 * k : ℤ) : ℝ) < m := by exact_mod_cast h
    push_cast at h'
    nlinarith

/-- `m π / 4 < (k : ℝ) π ↔ m < 4 k` for integers. -/
lemma lt_int_mul_pi_iff (k m : ℤ) : (m : ℝ) * Real.pi / 4 < k * Real.pi ↔ m < 4 * k := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    have h' : (m : ℝ) < ((4 * k : ℤ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h'
  · intro h
    have h' : (m : ℝ) < ((4 * k : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith

end Papers.arxiv_2612_15830
