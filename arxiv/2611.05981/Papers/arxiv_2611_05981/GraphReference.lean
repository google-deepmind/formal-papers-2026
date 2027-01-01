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

public import Papers.arxiv_2611_05981.GraphFactor

/-!
# Free reference messages with a deterministic degree cutoff
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n k d m N K t : ℕ}

/-- Normalize the likelihoods, using the symmetric value for a null event. -/
@[expose] def normalize (f : Bool → ℝ) :=
  if f false + f true = 0 then 1 / 2 else f true / (f false + f true)

/-- Delete the root and all clauses through it at each step. At degrees at least
`K`, use the degree-zero prior. -/
@[expose] def prior (K : ℕ) : ℕ → Instance n k → Fin n → ℝ
  | 0, _, _ => 1 / 2
  | t + 1, F, v =>
    if (incident F v).card < K then normalize (likelihood F (prior K t (rest F v)) v)
    else 1 / 2

theorem prior_promote (K t : ℕ) (v : Fin (n + 1)) (F : Instance n k) :
    prior K t (promote v F) ∘ skip v = prior K t F := by
  induction t generalizing F with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [Function.comp_apply, prior, prior, rest_promote, incident_promote]
    have he : (promote v (incident F i)).card = (incident F i).card :=
      Multiset.card_map _ _
    have hh (b : Bool) := likelihood_promote v F (prior K t (promote v (rest F i))) i b
    simp only [he, normalize, hh, ih]

theorem incident_size (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Spoke n d) : (incident (restore v y x) v).card = N := by
  rw [restore_incident]
  simp [added, bag, Multiset.card_sum]

theorem prior_restore (K t : ℕ) (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) :
    prior K (t + 1) (restore v y (Prod.snd ∘ x)) v =
      if N < K then
        posterior (matrix (prior K t (bag y)) (partners x)) (pattern ∘ x)
      else 1 / 2 := by
  rw [prior, incident_size, restore_rest]
  simp only [normalize, likelihood_restore, prior_promote, posterior, normalizer]
  rfl

theorem bag_cons {A : Type} (g : A → RandomClause n k) (c : A) (x : Fin m → A) :
    bag (g ∘ Fin.cons c x) = {g c} + bag (g ∘ x) := by
  rw [bag, Fin.sum_univ_succ, bag]
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]

/-- Every rooted formula has the representation used in the probabilistic split. -/
theorem represent (v : Fin (n + 1)) (F : Instance (n + 1) (d + 1)) :
    ∃ (m N : ℕ) (y : FormulaDraw n (d + 1) m) (x : Fin N → Ordered n d),
      F = restore v y (Prod.snd ∘ x) := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp [restore, bag]⟩
  | @cons c F ih =>
    obtain ⟨m, N, y, x, rfl⟩ := ih
    obtain ⟨a|a, rfl⟩ := (splitClause v d).surjective c
    · refine ⟨m + 1, N, Fin.cons a y, x, ?_⟩
      change lift v a ::ₘ _ = _
      rw [restore, restore, bag_cons, add_assoc, Multiset.singleton_add]
    refine ⟨m, N + 1, y, Fin.cons (Equiv.refl _, a) x, ?_⟩
    change join v a.1 a.2 ::ₘ _ = _
    rw [restore, restore, Ordinary.map_cons, bag_cons, add_left_comm, Multiset.singleton_add]

theorem prior_inside (hd : 0 < d) (K t : ℕ) (F : Instance n (d + 1)) (v : Fin n) :
    Inside (floorAt K t) (prior K t F v) := by
  induction t generalizing n with
  | zero => exact floorAt_half K 0
  | succ t ih =>
    cases n with
    | zero => exact Fin.elim0 v
    | succ n =>
      obtain ⟨m, N, y, x, rfl⟩ := represent v F
      rw [prior_restore]
      split
      · next h => exact inside_posterior hd h.le (fun _ _ ↦ ih (bag y) _) _
      exact floorAt_half K (t + 1)

end

end

end Papers.arxiv_2611_05981.GraphLaw
