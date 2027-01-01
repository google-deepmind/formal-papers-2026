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

public import Papers.arxiv_2611_05981.TreeCountReplace
public import Papers.arxiv_2611_05981.TreeFlowGain

/-!
# Interpreting free messages by conditional support counts
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

open TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {m₀ : Message} {z : Mark}

/-- A message agrees with the reveal transcript. When the vertex is
free, the field specifies both marginals in planted coordinates. -/
@[expose] def Records (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (U R : Finset (Fin n)) (v : Fin n) : Message → Prop
  | none => U ⊆ R
  | some z => v ∉ R ∧ (U \ R).card = z.2 ∧ ∀ c : Bool,
      probAt F I x U R v c = if x v = c then q z.1 else q (-z.1)

theorem Records.pins (h : Records F I x U R v m₀) (hp : Pins U R P) (hv : v ∈ U) :
    Records F I x U P v m₀ := by
  cases m₀ with
  | none => exact fun i hi ↦ (hp i hi).mp (h hi)
  | some z =>
    rw [Records] at h ⊢
    exact ⟨mt (hp v hv).mpr h.1, (congrArg card hp.diff.symm).trans h.2.1,
      fun c ↦ (probAt_congr hp.symm c).trans (h.2.2 c)⟩

theorem prob_pinned (hx : Satisfies F I x) (hv : v ∈ U) (hp : v ∈ R) (c : Bool) :
    probAt F I x U R v c = if x v = c then 1 else 0 := by
  have hc (y) (hy : y ∈ supportAt F I x U R) : y v = x v := (mem_supportAt.mp hy).2 _ hv hp
  rw [probAt_eq hx]
  split
  · rename_i h
    have he : (supportAt F I x U R).filter (fun y ↦ y v = c) = supportAt F I x U R :=
      filter_true_of_mem fun y hy ↦ (hc y hy).trans h
    have hi : 0 < (supportAt F I x U R).card := card_pos.mpr ⟨x, extensions_self F I hx _ _⟩
    rw [he, div_self (Nat.cast_pos.mpr hi).ne']
  · rename_i h
    rw [filter_false_of_mem (fun y hy e ↦ h ((hc y hy).symm.trans e))]
    simp

theorem Records.positive (h : Records F I x U R v m₀) (hx : Satisfies F I x)
    (hv : v ∈ U) (c : Bool) :
    0 < probAt F I x U R v c ↔ m₀ ≠ none ∨ x v = c := by
  cases m₀ with
  | none =>
    rw [prob_pinned hx hv (h hv)]
    by_cases e : x v = c <;> simp [e]
  | some z =>
    rw [Records] at h
    rw [h.2.2]
    split <;> simp [q_pos]

/-- The field change when exactly one free child survives. -/
@[expose] def signedJump (F : Formula n m) (x : Assignment n) (v : Fin n)
    (j : Fin m) (a : ℝ) : ℝ :=
  if x v = (F j).sign v then SoftField.a a else -SoftField.a a

/-- Interpretation of a clause mark after all the tests of its siblings.
A blocking clause pins the parent, a neutral clause is already satisfied,
and a jump leaves only one possibly satisfying child. -/
inductive EffectAt (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (t r : ℕ)
    (v : Fin n) (x : Assignment n) (R : Finset (Fin n)) (j : Fin m) : Message → Prop
  | block (hit : x v = (F j).sign v)
      (closed : ∀ u ∈ (F j).vars.erase v, u ∈ R ∧ x u ≠ (F j).sign u) :
      EffectAt F I o t r v x R j none
  | neutral (bound : children F I o t r v j ⊆ R)
      (hit : ∃ u ∈ (F j).vars.erase v, x u = (F j).sign u) :
      EffectAt F I o t r v x R j (some 0)
  | jump (u : Fin n) (a : ℝ) (s : ℕ) (hu : u ∈ (F j).vars.erase v)
      (closed : ∀ w ∈ (F j).vars.erase v, w ≠ u → w ∈ R ∧ x w ≠ (F j).sign w)
      (marg : probAt F I x (below F I o t (r + 1) u) R u ((F j).sign u) = q a)
      (size : (children F I o t r v j \ R).card = s) :
      EffectAt F I o t r v x R j (some (signedJump F x v j a, s))

end

end

end Papers.arxiv_2611_05981.Reveal
