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

public import Papers.arxiv_2611_05981.TimeLists
public import Papers.arxiv_2611_05981.ConnectAlgorithm

/-!
# Verification of every assignment and the destination
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open BooleanFunction

section

variable {n m : ℕ} {F : Formula n m} {x y : Assignment n}

/-- Reject the first invalid assignment and otherwise make the indicated flip. -/
@[expose] def checkStep (F : Formula n m) (o : Option (Assignment n)) (v : Fin n) :=
  o.bind fun z ↦ if Satisfies F univ z then some (flipCoord v z) else none

theorem check_failed (F : Formula n m) (w : List (Fin n)) :
    w.foldl (checkStep F) none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem check_iff (w : List (Fin n)) :
    w.foldl (checkStep F) (some x) = some y ∧ Satisfies F univ y ↔
      SatisfyingPath F univ x y w := by
  induction w generalizing x with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact .nil h
    · intro h
      cases h with
      | nil hx => exact ⟨rfl, hx⟩
  | cons v w ih =>
    rw [List.foldl_cons, checkStep, Option.bind_some]
    by_cases hx : Satisfies F univ x
    · rw [ite_eq_left hx, ih]
      constructor
      · exact .cons v hx
      · intro h
        cases h with
        | cons _ _ h => exact h
    · rw [ite_eq_right hx, check_failed]
      exact ⟨fun h ↦ (by cases h.1), fun h ↦ (hx h.start).elim⟩

end

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {o : ∀ i, Option (Assignment (n i))} {w : ∀ i, List (Fin (n i))}

theorem Fast.checkStep (hF : Fast Γ F) (ho : Fast Γ o) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ Time.checkStep (F i) (o i) (v i)) := by
  unfold Time.checkStep
  exact ho.bindOption _ fun ρ _ hy _ ↦
    ((hF.along ρ).fullSat hy).ite ((hv.along ρ).flip hy).some (Fast.none _ _)

theorem Fast.verify (hF : Fast Γ F) (hx : Fast Γ x) (hz : Fast Γ z) (hw : Fast Γ w) :
    Test Γ (fun i ↦ verifyPath (F i) (z i) (x i) (w i) = true) := by
  have hc := hw.foldl hx.some (fun i ↦ Time.checkStep (F i)) ?_
    (fun ρ _ _ ho hv ↦ (hF.along ρ).checkStep ho hv)
  · exact ((hc.eq hz.some).and (hF.fullSat hz)).congr fun _ ↦
      (check_iff _).trans verifyPath_iff.symm
  · intro Δ ρ r _
    exact Fits.option fun σ a _ ↦ (hx.dim.small.along (ρ.comp σ)).assignment a

end

end

end Papers.arxiv_2611_05981.Time
