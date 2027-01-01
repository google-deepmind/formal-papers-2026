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

public import Papers.arxiv_2611_05981.TimeClause
public import Papers.arxiv_2611_05981.FindPath

/-!
# Trace of greedy routing and path lengths on all successes
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open BooleanFunction

variable {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)} {d : ℕ}
  {z t : Assignment n} {w : List (Fin n)}

/-- One forward step of greedy routing, accumulating the path in output order. -/
@[expose] def routeStep (F : Formula n m) (I : Finset (Fin m)) (t : Assignment n)
    (o : Option (Assignment n × List (Fin n))) :=
  o.bind fun a ↦
    if h : (candidates F I a.1 t).Nonempty then
      let v := (candidates F I a.1 t).min' h
      some (flipCoord v a.1, a.2 ++ [v])
    else none

/-- The supplied fuel may be arbitrary, so also check the endpoint. -/
@[expose] def endRoute (t : Assignment n) (o : Option (Assignment n × List (Fin n))) :=
  o.bind fun a ↦ if a.1 = t then some a.2 else none

theorem route_eq (F : Formula n m) (I : Finset (Fin m)) (t z : Assignment n) (d : ℕ)
    (w : List (Fin n)) :
    endRoute t ((routeStep F I t)^[d] (some (z, w))) =
      (greedyRoute F I t d z).map (w ++ ·) := by
  induction d generalizing z w with
  | zero => simp [endRoute, greedyRoute]
  | succ d ih =>
    rw [Function.iterate_succ_apply, greedyRoute]
    have he := Function.iterate_fixed (show routeStep F I t none = none from rfl) d
    by_cases h : (candidates F I z t).Nonempty
    · simp only [dite_eq_left h, routeStep, Option.bind_some]
      rw [ih]
      simp [Function.comp_def]
    · rw [show routeStep F I t (some (z, w)) = none by simp [routeStep, h], he]
      simp [endRoute, h]

theorem route_length (d : ℕ) (o : Assignment n × List (Fin n))
    (h : (routeStep F I t)^[d] (some (z, [])) = some o) : o.2.length ≤ d := by
  induction d generalizing o with
  | zero =>
    obtain rfl := Option.some.inj h
    exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at h
    cases he : (routeStep F I t)^[d] (some (z, [])) with
    | none => rw [he] at h; contradiction
    | some a =>
      rw [he, routeStep, Option.bind_some] at h
      split at h
      · obtain rfl := Option.some.inj h
        simpa using ih a he
      · contradiction

theorem greedy_length (h : greedyRoute F I t d z = some w) : w.length = d := by
  induction d generalizing z w with
  | zero =>
    rw [greedyRoute] at h
    split at h <;> simp_all
  | succ d ih =>
    rw [greedyRoute] at h
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.length_cons, ih hv]
    · contradiction

theorem path_length {y : Assignment n} (h : findPath F I z y t = some w) :
    w.length ≤ 2 * n := by
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, he, hf⟩ := Option.bind_eq_some_iff.mp hb
  obtain rfl := Option.some.inj hf
  rw [List.length_append, List.length_reverse, greedy_length ha, greedy_length he,
    ← card_delta, ← card_delta, two_mul]
  exact Nat.add_le_add ((card_le_univ _).trans (card_fin n).le)
    ((card_le_univ _).trans (card_fin n).le)

end

end

end Papers.arxiv_2611_05981.Time
