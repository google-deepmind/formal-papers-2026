module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.LocalCutoff

/-!
# Independent bits and adjoining a root to a product law
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n l a : ℕ} {u : ℝ}

/-- A Bernoulli law with a default for parameters outside the unit interval. -/
@[expose] def coin (p : ℝ) :=
  if h : p ∈ Set.Icc (0 : ℝ) 1 then bern p h else fair

theorem coin_mem (h : u ∈ Set.Icc (0 : ℝ) 1) : coin u = bern u h := by
  rw [coin, dite_eq_left h]

theorem coin_wt (h : u ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : (coin u).wt b = signed u b := by
  rw [coin_mem h]
  rfl

/-- The product distribution of a vector of Bernoulli parameters. -/
@[expose] def independentBits (p : Fin l → ℝ) : Law l := CoreLaw.draw fun i ↦ coin (p i)

theorem independent_eq {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (I : Fin l → Fin n) : independentBits (p ∘ I) = productBits hp I := by
  unfold independentBits productBits
  exact congrArg CoreLaw.draw (funext fun i ↦ coin_mem (hp (I i)))

theorem independent_cons (p : Fin l → ℝ) (a : ℝ) (z : Assignment (l + 1)) :
    (independentBits (Fin.cons a p)).wt z =
      (coin a).wt (z 0) * (independentBits p).wt (Fin.tail z) := by
  simp only [independentBits, CoreLaw.draw, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail]

theorem independent_append (p : Fin l → ℝ) (q : Fin a → ℝ) (x : Assignment l)
    (y : Assignment a) :
    (independentBits (Fin.append p q)).wt (Fin.append x y) =
      (independentBits p).wt x * (independentBits q).wt y := by
  simp only [independentBits, CoreLaw.draw, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Add an independent bit before a tuple with a given law. -/
@[expose] def withHead (p : ℝ) (P : Law l) : Law (l + 1) where
  wt z := (coin p).wt (z 0) * P.wt (Fin.tail z)
  pos z := mul_nonneg ((coin p).pos _) (P.pos _)
  total := by
    rw [sum_cons]
    simp only [Fin.cons_zero, Fin.tail_cons, ← mul_sum, P.total, mul_one, CoreLaw.Dist.total]

theorem withHead_bits (a : ℝ) (p : Fin l → ℝ) :
    withHead a (independentBits p) = independentBits (Fin.cons a p) :=
  dist_eq fun z ↦ (independent_cons p a z).symm

/-- Concatenate two independently sampled tuples. -/
@[expose] def followed (P : Law l) (Q : Law a) : Law (l + a) :=
  imageLaw (pair P Q) fun z ↦ Fin.append z.1 z.2

theorem followed_bits (p : Fin l → ℝ) (q : Fin a → ℝ) :
    followed (independentBits p) (independentBits q) = independentBits (Fin.append p q) := by
  have he (f : Assignment (l + a) → ℝ) :
      E (followed (independentBits p) (independentBits q)) f =
        E (independentBits (Fin.append p q)) f := by
    rw [followed, E_image, E_pair, E, E, ← Equiv.sum_comp (Fin.appendEquiv l a),
      Fintype.sum_prod_type]
    simp only [E, mul_sum, ← mul_assoc]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    exact congrArg (· * f (Fin.append x y)) (independent_append p q x y).symm
  refine dist_eq fun x ↦ ?_
  simpa [E] using he (fun y ↦ if y = x then 1 else 0)

end

end

end Papers.arxiv_2611_05981.LocalLaw
