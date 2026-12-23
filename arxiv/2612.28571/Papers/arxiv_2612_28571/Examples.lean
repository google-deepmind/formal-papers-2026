/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Asgharzadeh, Elham Mahdavi,
   "Eggert's formula", arXiv:2612.28571 (v1), https://arxiv.org/abs/2612.28571. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_28571.Main
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Polynomial.Div

/-!
# Non-vacuity witnesses

In `R₃ = 𝔽₂[x]/(x³)` the ideal `N = (x)` is a finite-dimensional nilpotent (non-unital)
subalgebra with `F(N) = span {xᵖ : x ∈ N} ≠ 0`, and `R₃ = 𝔽₂ + N`. So the hypotheses of
Theorem 1.1 (both forms) and Corollary 1.5 are satisfiable in a nondegenerate situation.
-/

public section

namespace Papers.arxiv_2612_28571.Examples

open Module Polynomial

/-- The ring `𝔽₂[x]/(x³)`. -/
abbrev R₃ : Type := AdjoinRoot (X ^ 3 : (ZMod 2)[X])

/-- The class of `x` in `R₃`. -/
noncomputable abbrev x₃ : R₃ := AdjoinRoot.root (X ^ 3 : (ZMod 2)[X])

theorem finiteDimensional_R₃ : FiniteDimensional (ZMod 2) R₃ :=
  (AdjoinRoot.powerBasis' (monic_X_pow 3)).finite

theorem x₃_pow_three : x₃ ^ 3 = 0 := by
  rw [x₃, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem x₃_sq_ne_zero : x₃ ^ 2 ≠ 0 := by
  rw [x₃, ← AdjoinRoot.mk_X, ← map_pow, Ne, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff, not_forall]
  refine ⟨2, ?_⟩
  rw [coeff_X_pow_self]
  exact fun h => one_ne_zero (h (by norm_num))

/-- The ideal `(x)` of `R₃`. -/
noncomputable abbrev A₃ : Ideal R₃ := Ideal.span {x₃}

/-- The ideal `(x)` as a non-unital subalgebra of `R₃`. -/
@[expose] noncomputable def N₃ : NonUnitalSubalgebra (ZMod 2) R₃ :=
  { A₃.restrictScalars (ZMod 2) with
    mul_mem' := fun {_ _} _ hy => A₃.mul_mem_left _ hy }

theorem mem_N₃ {r : R₃} : r ∈ N₃ ↔ r ∈ A₃ :=
  Iff.rfl

theorem isNilpotent_of_mem_A₃ {r : R₃} (hr : r ∈ A₃) : IsNilpotent r := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨3, by rw [mul_pow, x₃_pow_three, zero_mul]⟩

theorem exists_sub_algebraMap_mem_A₃ (r : R₃) :
    ∃ c : ZMod 2, r - algebraMap (ZMod 2) R₃ c ∈ A₃ := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := g)
  refine ⟨g.coeff 0, Ideal.mem_span_singleton.mpr ⟨AdjoinRoot.mk _ q, ?_⟩⟩
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_sub, hq, map_mul, AdjoinRoot.mk_X]

/-- The hypotheses of Theorem 1.1 and Corollary 1.5 hold for `N = (x) ⊆ 𝔽₂[x]/(x³)`, and
`F(N) ≠ 0`. -/
theorem N₃_hypotheses :
    FiniteDimensional (ZMod 2) N₃.toSubmodule ∧ (∀ r ∈ N₃, IsNilpotent r) ∧
      frobSpan 2 N₃.toSubmodule ≠ ⊥ := by
  have := finiteDimensional_R₃
  refine ⟨inferInstance, fun r hr => isNilpotent_of_mem_A₃ (mem_N₃.mp hr), fun h => ?_⟩
  have hx : x₃ ^ 2 ∈ frobSpan 2 N₃.toSubmodule :=
    pow_mem_frobSpan 2 (mem_N₃.mpr (Ideal.mem_span_singleton_self x₃))
  rw [h, Submodule.mem_bot] at hx
  exact x₃_sq_ne_zero hx

/-- Theorem 1.1 applied to `N = (x) ⊆ 𝔽₂[x]/(x³)`. -/
example :
    2 * finrank (ZMod 2) (frobSpan 2 N₃.toSubmodule) ≤ finrank (ZMod 2) N₃.toSubmodule := by
  obtain ⟨hfin, hnil, -⟩ := N₃_hypotheses
  exact theorem_1_1 2 N₃ hnil

/-- Corollary 1.5 applied to `N = (x) ⊆ 𝔽₂[x]/(x³)` with `q = 2`. -/
example :
    2 ^ 1 * finrank (ZMod 2) (frobSpan (2 ^ 1) N₃.toSubmodule) ≤
      finrank (ZMod 2) N₃.toSubmodule := by
  obtain ⟨hfin, hnil, -⟩ := N₃_hypotheses
  exact corollary_1_5 2 N₃ hnil 1

/-- The ideal form of Theorem 1.1 applied to `A = (x) ⊆ 𝔽₂[x]/(x³)`; all of its hypotheses
(`R = 𝔽₂ + A`, `A` nil, `R` finite-dimensional) are discharged. -/
example :
    2 * finrank (ZMod 2) (frobSpan 2 (A₃.restrictScalars (ZMod 2))) ≤
      finrank (ZMod 2) (A₃.restrictScalars (ZMod 2)) := by
  have := finiteDimensional_R₃
  exact theorem_1_1_ideal 2 A₃ exists_sub_algebraMap_mem_A₃ fun _ ha => isNilpotent_of_mem_A₃ ha

end Papers.arxiv_2612_28571.Examples
