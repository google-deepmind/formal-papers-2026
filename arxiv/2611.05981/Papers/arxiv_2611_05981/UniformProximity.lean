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

public import Papers.arxiv_2611_05981.ScheduleTail
public import Papers.arxiv_2611_05981.LocalSparsity

/-!
# Proximity simultaneously over all subformulas

The law of the scopes determines any test of the indexed scopes. In particular the
event controlling all coupled walks in Lemma 7.7(i) has the same probability for
every choice of literal signs.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset ConnectEvents

variable {n k m : ℕ} {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {F : Ω → Formula n m}

/-- Expectations of all functions of the scopes are the same as in the full
random formula law, even if the signs depend on the scopes. -/
theorem IndependentUniformScopes.scope_average_eq
    (h : IndependentUniformScopes μ F k) (hkn : k ≤ n)
    (g : (Fin m → Finset (Fin n)) → ℝ) :
    ∑ ω, μ ω * g (fun j ↦ (F ω j).vars) =
      ∑ d : FormulaDraw n k m, drawMass hkn d * g (fun j ↦ (drawFormula d j).vars) := by
  let S := Fin m → Finset (Fin n)
  let test (s : S) (j : Fin m) (u : Finset (Fin n)) := if u = s j then (1 : ℝ) else 0
  have hsplit (w : ℝ) (A : Formula n m) :
      w * g (fun j ↦ (A j).vars) = ∑ s : S, (w * ∏ j, test s j (A j).vars) * g s := by
    have eq (s : S) : (∏ j, test s j (A j).vars) =
        if (fun j ↦ (A j).vars) = s then (1 : ℝ) else 0 := by
      simp only [test, Fintype.prod_boole, funext_iff]
      split <;> simp_all only
    simp only [eq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
  simp_rw [hsplit]
  rw [sum_comm, sum_comm (s := (univ : Finset (FormulaDraw n k m)))]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_mul, ← sum_mul, h.independent (test s),
    (drawMass_independentUniformScopes hkn).independent (test s)]

namespace Spread

/-- All signings of the given scopes, all shared proposal bits, subformulas
and endpoint pairs differing only inside the prescribed initial set. -/
@[expose] def UniformProximity (k : ℕ) (s : Fin m → Finset (Fin n))
    (B : Finset (Fin n)) (r : ℝ) (vs : List (Fin n)) : Prop :=
  ∀ d : FormulaDraw n k m, (∀ j, (drawFormula d j).vars = s j) →
    ∀ us : List (Fin n × Bool), us.map Prod.fst = vs →
    ∀ (J : Finset (Fin m)) (z z' : Assignment n), delta z z' ⊆ B →
      (hammingDist (glauberWalk (submask d J z) z us)
        (glauberWalk (submask d J z') z' us) : ℝ) ≤ r

theorem uniform_of_not_hit {d : FormulaDraw n k m} {vs : List (Fin n)}
    {B : Finset (Fin n)} {r : ℝ} (hh : ((explored d B r vs).card : ℝ) < r) :
    UniformProximity k (fun j ↦ (drawFormula d j).vars) B r vs := by
  intro d' hs us hus J z z' hz
  refine (coupled_distance ?_ J hz).le
  rw [hus, foldl_congr (F := drawFormula d) (G := drawFormula d') (us := vs)
    (r := r) (B := B) rfl (fun j ↦ Or.inl (hs j).symm)]
  exact hh

/-- Lemma 7.7(i), the simultaneous uniform-scope guarantee. The failure
probability is written as an average over formulas of the schedule probability. -/
theorem uniform_proximity (h : IndependentUniformScopes μ F k)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) (B : Finset (Fin n)) (t : ℕ)
    {r : ℝ} (_hr : 0 < r) (hr : r ≤ n / 4) :
    (∑ ω, μ ω * scheduleRate (fun us : Schedule n t ↦
      ¬ UniformProximity k (fun j ↦ (F ω j).vars) B r ((List.ofFn us).map Prod.fst))) ≤
      Real.exp ((B.card : ℝ) - r / (scale k * Real.exp (scale k * t / n))) := by
  classical
  rw [h.scope_average_eq hkn (fun s ↦ scheduleRate (fun us : Schedule n t ↦
    ¬ UniformProximity k s B r ((List.ofFn us).map Prod.fst)))]
  refine le_trans ?_ (exploration_tail hk hkn hm hr B t)
  refine sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn d).le
  unfold scheduleRate
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (by positivity)
  split
  next hbad =>
    have he := le_of_not_gt fun ht ↦ hbad (uniform_of_not_hit (d := d) ht)
    exact (ite_eq_left he).symm.le
  next => exact ite_nonneg zero_le_one le_rfl

end Spread

end

end Papers.arxiv_2611_05981
