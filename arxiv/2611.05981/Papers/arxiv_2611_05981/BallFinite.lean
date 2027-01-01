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


public import Papers.arxiv_2611_05981.BallConvergence

/-!
# Finite model identities for observables of the entire vector of balls
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

open Filter Pinning
open scoped NNReal

variable {n m d : ℕ}

/-- One observation at every root, before applying the test. -/
@[expose] def observations (r : ℕ) (π : Kind → Kind) (G : Instance n (d + 1))
    (y : Assignment n) : Fin n → Kind := fun v ↦ π (readBall r v G y)

/-- Truth-marked neighborhoods in a signed formula for a fixed assignment. -/
@[expose] def truthBalls (r : ℕ) (x : Assignment n) (G : Instance n (d + 1)) : Fin n → Kind :=
  observations r (relabel (fun _ ↦ false) id) (signedBag x G) (off n)

/-- Joint neighborhoods with the literal signs and the assignment. -/
@[expose] def signedBalls (r : ℕ) (x : Assignment n) (G : Instance n (d + 1)) : Fin n → Kind :=
  observations r asSigns (signedBag x G) x

theorem signed_twice (x : Assignment n) (G : Instance n (d + 1)) :
    signedBag x (signedBag x G) = G := by
  rw [signedBag, signedBag, Multiset.map_map, show recode x ∘ recode x =
    (id : RandomClause n (d + 1) → _) from funext (recode_twice x), Multiset.map_id]

theorem truthBalls_draw (r : ℕ) (x : Assignment n) (F : FormulaDraw n (d + 1) m) (v : Fin n) :
    truthBalls r x (bag F) v = kind (formulaBall (drawFormula F) (off n)
      (fun j u ↦ decide (u ∈ sat (drawClause (F j)) x)) r v) := by
  have h := read_truth r v (recode x ∘ F) x (off n)
  rw [← map_bag, ← Function.comp_assoc, show recode x ∘ recode x =
    (id : RandomClause n (d + 1) → _) from funext (recode_twice x), Function.id_comp] at h
  simpa only [truthBalls, observations, signedBag, Function.comp_apply, recode_twice] using h

theorem signedBalls_draw (r : ℕ) (x : Assignment n) (F : FormulaDraw n (d + 1) m) (v : Fin n) :
    signedBalls r x (bag F) v = kind (formulaBall (drawFormula F) x
      (fun j ↦ (drawClause (F j)).sign) r v) := by
  have h := read_signed r v (recode x ∘ F) x
  rw [← map_bag, ← Function.comp_assoc, show recode x ∘ recode x =
    (id : RandomClause n (d + 1) → _) from funext (recode_twice x), Function.id_comp] at h
  simpa only [signedBalls, observations, signedBag, Function.comp_apply, recode_twice] using h

theorem truthBalls_recode (r : ℕ) (x y : Assignment n) (G : Instance n (d + 1)) :
    truthBalls r x (signedBag x G) = observations r (relabel (fun _ ↦ false) id) G y := by
  rw [truthBalls, signed_twice, ← Spread.bag_indexed G]
  exact funext fun v ↦ (read_truth r v _ x (off n)).trans (read_truth r v _ x y).symm

/-- The ordinary draw has no auxiliary spins in the observed vector. -/
theorem ordinary_observations (d : ℕ) (i : GraphLaw.Index) (r : ℕ)
    (g : (Vertex d i → Kind) → ℝ) :
    finite (ordinary d) i (fun G y ↦ g (observations r (relabel (fun _ ↦ false) Bool.not) G y)) =
      ∑ F : FormulaDraw (size d i.1) (d + 1) i.2, drawMass (fits d i.1) F *
        g (fun v ↦ kind (formulaBall (drawFormula F) (off _) (fun j ↦ (drawClause (F j)).sign)
          r v)) := by
  rw [finite, ordinary_fixed]
  refine sum_congr rfl fun F _ ↦ ?_
  have he (y : Assignment (size d i.1)) :
      observations r (relabel (fun _ ↦ false) Bool.not) (bag F) y =
        fun v ↦ kind (formulaBall (drawFormula F) (off _) (fun j ↦ (drawClause (F j)).sign)
          r v) := funext fun v ↦ read_ordinary r v F y
  simp only [he, E_const]

/-- Conditioning on any fixed plant gives exactly the same truth-marked law. -/
theorem planted_observations (d : ℕ) (i : GraphLaw.Index) (r : ℕ)
    (x : Assignment (size d i.1)) (g : (Vertex d i → Kind) → ℝ) :
    finite (planted d) i (fun G y ↦ g (observations r (relabel (fun _ ↦ false) id) G y)) =
      (∑ F : FormulaDraw (size d i.1) (d + 1) i.2 with x ∈ drawSolutions F,
        drawMass (fits d i.1) F * g (truthBalls r x (bag F))) /
      (∑ F : FormulaDraw (size d i.1) (d + 1) i.2 with x ∈ drawSolutions F,
        drawMass (fits d i.1) F) := by
  rw [← planted_fixed (fits d i.1) i.2 x (fun G ↦ g (truthBalls r x G)), finite]
  refine congrArg (formula _ _ _) (funext fun G ↦ ?_)
  simp only [← truthBalls_recode r x _ G, E_const]

/-- Uniform plant and the signs of the conditioned formula, including the plant itself. -/
theorem joint_observations (d : ℕ) (i : GraphLaw.Index) (r : ℕ)
    (g : (Vertex d i → Kind) → ℝ) :
    finite (planted d) i (fun G y ↦ g (observations r asSigns G y)) =
      (∑ x : Assignment (size d i.1),
        (∑ F : FormulaDraw (size d i.1) (d + 1) i.2 with x ∈ drawSolutions F,
          drawMass (fits d i.1) F * g (signedBalls r x (bag F))) /
        (∑ F : FormulaDraw (size d i.1) (d + 1) i.2 with x ∈ drawSolutions F,
          drawMass (fits d i.1) F)) / 2 ^ size d i.1 := by
  simpa only [signedBalls, signed_twice] using
    planted_joint d i (fun G x ↦ g (signedBalls r x G))

open scoped Classical in
/-- The one-true experiment of Definition 2.2, for any event of the observed vector. -/
theorem support_observations (d t r : ℕ) (a : ℝ≥0) (x : Assignment (size d t))
    (Q : (Fin (size d t) → Kind) → Prop) :
    (PoissonSupport.law (fits d t) a).real
      {ω | Q (truthBalls r x (bag (PoissonSupport.realized x ω)))} =
      poisson (one d) t (size d t * (a : ℝ)) (fun G y ↦
        if Q (observations r (relabel (fun _ ↦ false) id) G y) then 1 else 0) := by
  rw [support_signed (fits d t) a x (fun G ↦ Q (truthBalls r x G))]
  simp only [poisson, finite, ← truthBalls_recode r x, E_const]
  rfl

open scoped Classical in
/-- Lemma 2.4(iii) for the actual Poisson support law. The error bound holds
simultaneously for all assignments, distinct roots, and events of the two balls. -/
theorem support_joint (d r : ℕ) (a : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (x : Assignment (size d t)) (v w : Fin (size d t)), v ≠ w →
      ∀ Q : Kind → Kind → Prop,
        |(PoissonSupport.law (fits d t) a).real {ω |
          let obs := truthBalls r x (bag (PoissonSupport.realized x ω))
          Q (obs v) (obs w)} -
          oneMean d a r (fun b ↦ oneMean d a r (fun c ↦ if Q b c then 1 else 0))| < ε := by
  have hh := (one_balls d a).poissonized _
    (fun t ↦ mul_nonneg (Nat.cast_nonneg (size d t)) a.coe_nonneg)
    (support_density d a) r 1 ε zero_le_one hε
  filter_upwards [hh] with t ht x v w hv Q
  rw [support_observations d t r a x (fun f ↦ Q (f v) (f w))]
  exact ht v w hv (fun b c ↦ if Q b c then 1 else 0) (fun _ _ ↦ by split <;> norm_num)

/-- Empirical convergence for the support model, uniformly in the fixed assignment. -/
theorem support_average (d r : ℕ) (a : ℝ≥0) {C δ ε : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (x : Assignment (size d t)) (g : Kind → ℝ), (∀ b, |g b| ≤ C) →
      (PoissonSupport.law (fits d t) a).real {ω |
        δ ≤ |(∑ v, g (truthBalls r x (bag (PoissonSupport.realized x ω)) v)) /
          size d t - oneMean d a r g|} < ε := by
  have hh := (one_balls d a).empirical_poisson _
    (fun t ↦ mul_nonneg (Nat.cast_nonneg (size d t)) a.coe_nonneg)
    (support_density d a) r C δ ε hC hδ hε
  filter_upwards [hh] with t ht x g hg
  rw [support_observations d t r a x
    (fun f ↦ δ ≤ |(∑ v, g (f v)) / size d t - oneMean d a r g|)]
  exact ht g hg

end

end

end Papers.arxiv_2611_05981.BallLimit
