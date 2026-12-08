/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

public section

/-! A nonempty product of conjugates omitting one conjugate of a Pisot
algebraic integer cannot be rational. Indices may repeat a root. -/

namespace Papers.pisot.Pisot.Algebra

open Polynomial
open scoped BigOperators

theorem conjugateProduct_ne_rat_of_omitted
    {K I : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Normal ℚ K]
    (emb : K →ₐ[ℚ] ℂ) {β omitted : K} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0)
    (hcontract : ∀ x : K, aeval x (minpoly ℚ β) = 0 → x ≠ β → ‖emb x‖ < 1)
    (homitted : aeval omitted (minpoly ℚ β) = 0)
    (s : Finset I) (hs : s.Nonempty) (r : I → K)
    (hr : ∀ i ∈ s, aeval (r i) (minpoly ℚ β) = 0)
    (hmiss : ∀ i ∈ s, r i ≠ omitted) (q : ℚ) :
    (∏ i ∈ s, r i) ≠ (q : K) := by
  classical
  have hβalg : IsAlgebraic ℚ β := (hβ.tower_top (A := ℚ)).isAlgebraic
  have hconj (i : I) (hi : i ∈ s) : ∃ g : K ≃ₐ[ℚ] K, g β = r i :=
    minpoly.exists_algEquiv_of_root' hβalg (hr i hi)
  have hint : IsIntegral ℤ (∏ i ∈ s, r i) := by
    apply IsIntegral.prod
    intro i hi
    obtain ⟨g, hg⟩ := hconj i hi
    rw [← hg]
    exact map_isIntegral_int g hβ
  have hnz : (∏ i ∈ s, r i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    obtain ⟨g, hg⟩ := hconj i hi
    rw [← hg]
    exact fun he ↦ hβ0 (g.injective (he.trans (map_zero g).symm))
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root hβalg homitted
  have hsmall (i : I) (hi : i ∈ s) : ‖emb (σ (r i))‖ < 1 := by
    apply hcontract
    · rw [aeval_algHom_apply, hr i hi, map_zero]
    · rw [← hσ]
      exact fun heq ↦ hmiss i hi (σ.injective heq)
  obtain ⟨a, ha⟩ := hs
  have hrest : (∏ i ∈ s.erase a, ‖emb (σ (r i))‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      (fun i hi ↦ (hsmall i (Finset.mem_of_mem_erase hi)).le)
  have hprod : (∏ i ∈ s, ‖emb (σ (r i))‖) < 1 := by
    rw [← Finset.mul_prod_erase s _ ha]
    calc
      _ ≤ ‖emb (σ (r a))‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ < 1 := by simpa using hsmall a ha
  intro hq
  obtain ⟨z, hz⟩ := hint.mem_range_ratCast_iff.mp ⟨q, hq.symm⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hnz (by simpa using hz.symm)
  have hnorm : ‖(z : ℂ)‖ < 1 := by
    have h := congrArg (fun x : K ↦ emb (σ x)) hz.symm
    have hsmall' : ‖emb (σ (∏ i ∈ s, r i))‖ < 1 := by simpa using hprod
    rw [h] at hsmall'
    simpa using hsmall'
  have hzabs : (1 : ℕ) ≤ z.natAbs := Int.natAbs_pos.mpr hz0
  have hle : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
    simpa using (show (1 : ℝ) ≤ (z.natAbs : ℝ) by exact_mod_cast hzabs)
  exact (not_lt_of_ge hle) hnorm

end Papers.pisot.Pisot.Algebra
