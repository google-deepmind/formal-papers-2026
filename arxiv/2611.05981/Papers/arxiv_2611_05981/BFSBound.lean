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

public import Papers.arxiv_2611_05981.BFSFlood

/-!
# Amortizing the scans of incoming arcs across all layers
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}
  {z : Queue A} {g : B → List A}

theorem arcs_le [Fintype B] (g : B → List A) (hi : Set.InjOn f ↑I) (hl : l.Nodup) :
    (arcs g I f l).length ≤ ∑ v, (g v).length := by
  rw [arcs, List.length_flatMap, ← List.sum_toFinset _ hl]
  let K := l.toFinset.filter fun a ↦ a ∈ I
  have hk : K ⊆ I := fun _ h ↦ (mem_filter.mp h).2
  calc
    _ = ∑ a ∈ K, (g (f a)).length := by
      unfold K
      rw [sum_filter]
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases h : a ∈ I <;> simp [h]
    _ = ∑ v ∈ K.image f, (g v).length := by rw [sum_image (hi.mono hk)]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

omit [LinearOrder B] in
theorem flood_cost (hz : z.earlier = []) (g : B → List A) (I : Finset A) (f : A → B)
    (d : ℕ) :
    let u := flood g I f z d
    u.2 = 1 + 8 * d + 6 * u.1.earlier.flatten.length +
      10 * (arcs g I f u.1.earlier.flatten).length := by
  induction d with
  | zero => simp [flood, hz, arcs]
  | succ d ih =>
    have he (a b : List A) : arcs g I f (a ++ b) = arcs g I f a ++ arcs g I f b :=
      List.flatMap_append
    simp only [flood, Queue.history, List.flatten_cons, he, List.length_append]
    omega

omit [LinearOrder B] in
theorem layers_length (hz : z.earlier = []) (g : B → List A) (I : Finset A) (f : A → B)
    (d : ℕ) : (flood g I f z d).1.history.length = d + 1 := by
  induction d with
  | zero => simp [flood, Queue.history, hz]
  | succ d ih =>
    rw [flood_succ]
    exact congrArg Nat.succ ih

theorem flood_le [Fintype A] [Finite B] (hl : l.Nodup) (hw : ∀ a, (E a).card ≤ t)
    (hi : Set.InjOn f ↑I) (U : Finset B) :
    (flood (table E l) I f (start E U l) I.card).2 ≤
      1 + 14 * Fintype.card A + 10 * (Fintype.card A * t) := by
  let _ := Fintype.ofFinite B
  have hd := (Distinct.start hl E U).flood (table E l) I f I.card
  have hh := hd.nodup
  rw [Queue.history, List.flatten_cons] at hh
  have hn := (List.nodup_append.mp hh).2.1
  have ha := (arcs_le _ hi hn).trans
    ((table_le hw l).trans (Nat.mul_le_mul_right _ hl.length_le_card))
  rw [flood_cost (show (start E U l).earlier = [] from rfl)]
  have := card_le_univ I
  have := hn.length_le_card
  omega

end

end

end Papers.arxiv_2611_05981.RepairBFS
