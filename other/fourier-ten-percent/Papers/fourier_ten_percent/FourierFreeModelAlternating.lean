/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelConditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The two-factor alternating series for a scalar resolvent. A centered
color function multiplies the Hilbert norm of a vector supported off its
factor by its marginal standard deviation. Thus the series converges in the
vacuum representation even if the operator norm of that function exceeds one. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI Matrix
open scoped InnerProductSpace ComplexConjugate

section OffHead
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

/-- The vector vanishes on all words beginning in factor `s`. -/
def Away (s : S) (x : Hilbert (Word G)) : Prop :=
  ∀ w, w.fstIdx = some s → x w = 0

private theorem block_away_entry (s : S) (A : Matrix (G s) (G s) ℂ)
    (x : Hilbert (Word G)) (hx : Away s x) (w : Word G) (hw : w.fstIdx ≠ some s) :
    block (splitWord s) A x w = A 1 1 * x w := by
  let t : Tail G s := ⟨w,hw⟩
  have he : splitWord s w = (1,t) :=
    (splitWord s).eq_symm_apply.mp (attach_one s t).symm
  rw [block_apply,he,Finset.sum_eq_single 1]
  · simp only [attach_one]; rfl
  · intro j _ hj
    have ha : ((splitWord s).symm (j,t)).fstIdx = some s := by
      change (Word.rcons ⟨j,w,hw⟩).fstIdx = _
      simp [Word.rcons,hj]
    simp [hx _ ha]
  · simp

theorem inner_block_away (s : S) (A : Matrix (G s) (G s) ℂ)
    (x y : Hilbert (Word G)) (hx : Away s x) (hy : Away s y) :
    ⟪x,block (splitWord s) A y⟫_ℂ = A 1 1 * ⟪x,y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_mul_left]
  apply tsum_congr
  intro w
  by_cases hw : w.fstIdx = some s
  · simp [hx _ hw]
  · rw [block_away_entry s A y hy w hw]
    simp [RCLike.inner_apply,mul_assoc]

theorem norm_color_away (p : ∀ s, Mass (G s)) (s : S) (f : G s → ℂ)
    (x : Hilbert (Word G)) (hx : Away s x) (q : ℝ) (hq : 0 ≤ q)
    (variance : colorMatrix (p s) (star f * f) 1 1 = (q : ℂ) ^ 2) :
    ‖colorOperator p s f x‖ = q * ‖x‖ := by
  have h := inner_block_away s (colorMatrix (p s) (star f * f)) x x hx hx
  rw [variance,inner_self_eq_norm_sq_to_K] at h
  change ⟪x,(colorOperator p s (star f * f)) x⟫_ℂ = _ at h
  rw [colorOperator_mul, ←colorOperator_star] at h
  change ⟪x,(colorOperator p s f).adjoint (colorOperator p s f x)⟫_ℂ = _ at h
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K] at h
  have eq : ‖colorOperator p s f x‖ ^ 2 = (q * ‖x‖)^2 := by
    rw [mul_pow]
    apply Complex.ofReal_injective
    push_cast
    exact h
  nlinarith [norm_nonneg (colorOperator p s f x),mul_nonneg hq (norm_nonneg x)]

end OffHead

section Two
variable {I : Type*} [Monoid I] [Fintype I] [DecidableEq I]

/-- The constant two-factor family with index type `I` in each factor. -/
abbrev Family (I : Type*) := fun _ : Bool => I
/-- Reduced words in the two copies of `I`. -/
abbrev BinaryWord (I : Type*) [Monoid I] := Word (Family I)
/-- The same marginal measure in each of the two factors. -/
abbrev repeatedMass (p : Mass I) := fun _ : Bool => p

/-- A length-`n` list of copies of `f` alternating between the factors starting at `s`. -/
@[expose] def alternatingColors (f : I → ℂ) (s : Bool) : ℕ → List (Color (Family I))
  | 0 => []
  | n+1 => ⟨s,f⟩ :: alternatingColors f (!s) n

theorem alternating_reduced (p : Mass I) (f : I → ℂ)
    (hc : colorMatrix p f 1 1 = 0) (s : Bool) (n : ℕ) :
    Reduced (colorLetters (repeatedMass p) (alternatingColors f s n)) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    refine ⟨hc,?_,ih (!s)⟩
    cases n <;> cases s <;> simp [alternatingColors]

/-- The alternating color word of length `n` applied to the vacuum. -/
@[expose] def alternatingVector (p : Mass I) (f : I → ℂ) (s : Bool) (n : ℕ) :
    Hilbert (BinaryWord I) :=
  colorWord (repeatedMass p) (alternatingColors f s n) vacuum

@[simp] theorem alternatingVector_zero (p : Mass I) (f : I → ℂ) (s : Bool) :
    alternatingVector p f s 0 = vacuum := rfl

theorem alternatingVector_succ (p : Mass I) (f : I → ℂ) (s : Bool) (n : ℕ) :
    alternatingVector p f s (n+1) = colorOperator (repeatedMass p) s f
      (alternatingVector p f (!s) n) := rfl

theorem alternatingVector_away (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (s : Bool) (n : ℕ) : Away (!s) (alternatingVector p f s n) := by
  intro w hw
  change colorWord _ _ vacuum w = _
  rw [← wordOperator_colorLetters]
  apply reduced_word_support _ (alternating_reduced p f hc s n)
  intro he
  have hh := congrArg List.head? he
  have hfirst : (tags w).head? = some (!s) := by
    simpa [tags,Word.fstIdx,List.head?_map] using hw
  rw [hfirst] at hh
  cases n <;> cases s <;> simp [colorLetters,alternatingColors] at hh

theorem alternatingVector_norm (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (q : ℝ) (hq : 0 ≤ q) (var : colorMatrix p (star f * f) 1 1 = (q : ℂ) ^ 2)
    (s : Bool) (n : ℕ) : ‖alternatingVector p f s n‖ = q^n := by
  induction n generalizing s with
  | zero => classical simp [vacuum,lp.norm_single]
  | succ n ih =>
    rw [alternatingVector_succ,norm_color_away _ _ _ _ _ q hq var,ih,pow_succ']
    simpa using alternatingVector_away p f hc (!s) n

/-- The contribution starting in a fixed factor, including the empty word. -/
@[expose] def alternatingSum (p : Mass I) (f : I → ℂ) (s : Bool) : Hilbert (BinaryWord I) :=
  ∑' n, alternatingVector p f s n

theorem alternating_summable (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (var : colorMatrix p (star f * f) 1 1 = (q : ℂ) ^ 2)
    (s : Bool) : Summable (alternatingVector p f s) := by
  apply Summable.of_norm
  simpa only [alternatingVector_norm p f hc q hq var] using summable_geometric_of_lt_one hq hq'

theorem alternatingSum_eq (p : Mass I) (f : I → ℂ) (hc : colorMatrix p f 1 1 = 0)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (var : colorMatrix p (star f * f) 1 1 = (q : ℂ) ^ 2)
    (s : Bool) :
    alternatingSum p f s = vacuum +
        colorOperator (repeatedMass p) s f (alternatingSum p f (!s)) := by
  let C := colorOperator (repeatedMass p) s f
  have h := alternating_summable p f hc q hq hq' var (!s)
  have hs := alternating_summable p f hc q hq hq' var s
  unfold alternatingSum
  rw [hs.tsum_eq_zero_add,alternatingVector_zero]
  congr 1
  exact (C.hasSum h.hasSum).tsum_eq

end Two
end FourierFreeModel

end

end Papers.fourier_ten_percent
