/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/relT_fhat_add.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.RelTDefs

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- `fhat` is additive, subtractive, and the `B`-sum of the difference of two functions is the
difference of the `B`-sums. -/
theorem relT_fhat_add :
    (∀ (p : ℕ) [NeZero p] {a b c : Fin 3} (z : ZMod p × ZMod p)
       (h1 h2 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) → ℂ)
       (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)),
      fhat p a b c z (h1 + h2) g = fhat p a b c z h1 g + fhat p a b c z h2 g)
  ∧ (∀ (p : ℕ) [NeZero p] {a b c : Fin 3} (z : ZMod p × ZMod p)
       (h1 h2 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) → ℂ)
       (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)),
      fhat p a b c z (h1 - h2) g = fhat p a b c z h1 g - fhat p a b c z h2 g)
  ∧ (∀ (p : ℕ) [NeZero p] {a b c : Fin 3} (B : Finset (ZMod p × ZMod p))
       (h1 h2 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) → ℂ),
      (fun g => ∑ z ∈ B, fhat p a b c z (h1 - h2) g)
        = (fun g => ∑ z ∈ B, fhat p a b c z h1 g) - (fun g => ∑ z ∈ B, fhat p a b c z h2 g)) := by
  have hsub : ∀ (p : ℕ) [NeZero p] {a b c : Fin 3} (z : ZMod p × ZMod p)
      (h1 h2 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) → ℂ)
      (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)),
      fhat p a b c z (h1 - h2) g = fhat p a b c z h1 g - fhat p a b c z h2 g := by
    intro p _ a b c z h1 h2 g
    simp [fhat, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]
  refine ⟨?_, hsub, ?_⟩
  · intro p _ a b c z h1 h2 g
    simp [fhat, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  · intro p _ a b c B h1 h2
    funext g
    simp only [Pi.sub_apply, hsub]
    rw [Finset.sum_sub_distrib]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
