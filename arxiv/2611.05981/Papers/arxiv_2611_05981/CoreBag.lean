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

public import Papers.arxiv_2611_05981.CoreSize
public import Papers.arxiv_2611_05981.SupportIndexed
public import Papers.arxiv_2611_05981.RepairForcingBag
public import Papers.arxiv_2611_05981.Rigidity

/-!
# Recovering the star core and its flippable sets from the clause bag
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport LocalRepair Augmentation

variable {n d k m : ℕ} {x : Assignment n} {a : FormulaDraw n k m}
  {U S : Finset (Fin n)} {v : Fin n}

/-- A forcing occurrence whose other variables all lie in the specified set. -/
@[expose] def Within (x : Assignment n) (v : Fin n) (U : Finset (Fin n))
    (c : RandomClause n k) := Forces (drawClause c) x v ∧ (drawClause c).vars.erase v ⊆ U

instance (x : Assignment n) (v : Fin n) (U : Finset (Fin n))
    (c : RandomClause n k) : Decidable (Within x v U c) := by
  unfold Within
  infer_instance

/-- The partner counts, with duplicates, extracted from an arbitrary signed clause bag. -/
@[expose] def bagRows (x : Assignment n) (b : Multiset (RandomClause n k)) (v : Fin n) :
    Row n where
  degree U := cap (b.countP (Within x v U))
  mono := by
    intro U V h
    change min (b.countP (Within x v U)) 2 ≤ min (b.countP (Within x v V)) 2
    refine min_le_min ?_ le_rfl
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    apply Multiset.card_le_card
    have he : (b.filter (Within x v V)).filter (Within x v U) = b.filter (Within x v U) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun _ _ ↦ ⟨And.left, fun e ↦ ⟨e, e.1, e.2.trans h⟩⟩
    rw [← he]
    exact Multiset.filter_le _ _

theorem row_ext {y z : Row n} (h : ∀ U, y.degree U = z.degree U) : y = z := by
  cases y
  cases z
  congr
  exact funext h

theorem bagRows_filter (b : Multiset (RandomClause n k))
    {P : RandomClause n k → Prop} [DecidablePred P]
    (h : ∀ c v, Forces (drawClause c) x v → P c) :
    bagRows x (b.filter P) = bagRows x b := by
  funext v
  apply row_ext
  intro U
  simp only [bagRows, Multiset.countP_filter]
  exact congrArg cap (Multiset.countP_congr rfl fun c _ ↦
    propext ⟨And.left, fun e ↦ ⟨e, h c v e.1⟩⟩)

theorem erase_sub (hv : v ∈ U) (T : Finset (Fin n)) :
    T.erase v ⊆ U.erase v ↔ T ⊆ U :=
  ⟨fun h ↦ (erase_subset_iff_of_mem hv).mp (h.trans (erase_subset _ _)),
    erase_subset_erase _⟩

theorem bag_count (x : Assignment n) (a : FormulaDraw n k m) (hv : v ∈ U) :
    (actual n).count U v (bagRows x (bag a) v) =
      cap ((retained (drawFormula a) U).filter (fun j ↦ Forces (drawFormula a j) x v)).card := by
  change cap ((bag a).countP (Within x v (U.erase v))) = _
  rw [countP_bag]
  apply congrArg cap
  apply congrArg Finset.card
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_retained, Within, erase_sub hv]
  exact and_comm

theorem bag_alive (x : Assignment n) (a : FormulaDraw n k m) (U : Finset (Fin n)) :
    Alive (actual n) (bagRows x (bag a)) ∅ U ↔ SelfSupporting (drawFormula a) x U := by
  rw [Alive, sdiff_empty, SelfSupporting]
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  rw [bag_count x a hv]
  simp only [cap, Fin.lt_def, Fin.val_zero, lt_min_iff, show 0 < 2 by decide, and_true,
    card_pos, Finset.Nonempty, mem_filter, Supported]

theorem bag_core (x : Assignment n) (a : FormulaDraw n k m) :
    core (actual n) (bagRows x (bag a)) = starCore (drawFormula a) x := by
  ext v
  simp only [core, mem_pinned, mem_starCore, bag_alive]

/-- Members of the core supported by a single retained occurrence. -/
@[expose] def singles (F : Formula n m) (x : Assignment n) :=
  (starCore F x).filter fun v ↦
    ((retained F (starCore F x)).filter (fun j ↦ Forces (F j) x v)).card = 1

theorem bag_single (x : Assignment n) (a : FormulaDraw n k m) :
    single (actual n) (bagRows x (bag a)) = singles (drawFormula a) x := by
  rw [single, bag_core, singles]
  exact filter_congr fun _ hv ↦ by rw [bag_count x a hv, cap_one]

theorem bag_flips (hs : StarFlippable (drawFormula a) x S) :
    Flips (starCore (drawFormula a) x) (bagRows x (bag a)) S := by
  refine ⟨hs.1, fun v hv ↦ ?_⟩
  simp only [Meets, bagRows, cap_zero, countP_bag, card_eq_zero, filter_eq_empty_iff]
  rintro i _ ⟨hf, hi⟩
  have hs' := (erase_sub (hs.1 hv) _).mp (hi.trans sdiff_subset)
  obtain ⟨w, hw, hn, ht⟩ := hs.2 v hv i (mem_retained.mpr hs') hf
  exact (mem_sdiff.mp (hi (mem_erase.mpr ⟨hn, hw⟩))).2 ht

theorem bag_sound (h : Sound k (bagRows x (bag a))) :
    Bounds k (starCore (drawFormula a) x) (singles (drawFormula a) x) ∧
      FlippableGap (drawFormula a) x ((n : ℝ) / k ^ 13) := by
  rw [Sound, bag_core, bag_single] at h
  refine ⟨h.1, fun S hs hS ↦ lt_of_not_ge fun hle ↦ ?_⟩
  rw [← mul_div_assoc] at hS
  exact h.2 ⟨S, bag_flips hs, hle, hS⟩

end

end

end Papers.arxiv_2611_05981.CoreLaw
