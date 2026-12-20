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
public import Papers.arxiv_2611_05981.TimeDraw

/-!
# Assembling the augmented multiset with multiplicities
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open Augmentation

section

variable {n k m : ℕ} {C : Type}

theorem bag_eq (d : Fin m → C) : bag d = (List.ofFn d : Multiset C) := by
  induction m with
  | zero => simp [bag]
  | succ m ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ← ih]
    unfold bag
    exact Fin.sum_univ_succ _

theorem retained_eq (p : C → Prop) [DecidablePred p] (d : Fin m → C) :
    Augmentation.retained p d = (List.ofFn d |>.filter fun c ↦ decide (¬p c) : List C) := by
  induction m with
  | zero => simp [Augmentation.retained]
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons]
    have he : Augmentation.retained p d =
        (if p (d 0) then 0 else {d 0}) + Augmentation.retained p (fun i ↦ d i.succ) :=
      Fin.sum_univ_succ _
    rw [he, ih]
    by_cases h : p (d 0)
    · simp [h]
    · simp [h]

end

variable {Γ : World} {n k m : Γ → ℕ}
  {d a : ∀ i, FormulaDraw (n i) (k i) (m i)} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, RandomClause (n i) (k i)} {S : ∀ i, Multiset (RandomClause (n i) (k i))}

theorem Fast.augmented (hx : Fast Γ x) (hz : Fast Γ z) (hd : Fast Γ d) (ha : Fast Γ a) :
    Fast Γ (fun i ↦ Augmentation.augmented (x i) (z i) (d i) (a i)) := by
  have hr := ha.ofFn.filter (fun i c ↦ decide (¬both (x i) (z i) c)) fun ρ _ hc _ ↦
    ((hx.along ρ).bothClauses (hz.along ρ) hc).not.decide
  exact (hd.ofFn.append hr).bag.congr fun _ ↦ by
    rw [Augmentation.augmented, bag_eq, retained_eq, Multiset.coe_add]

end

end

end Papers.arxiv_2611_05981.Time
