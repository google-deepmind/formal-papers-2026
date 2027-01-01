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

public import Papers.arxiv_2611_05981.CoreBag

/-!
# Agreement between the signed Poisson draw and independent partner profiles
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport LocalRepair Augmentation

variable {n d k m : ℕ} {x : Assignment n} {a : FormulaDraw n k m}
  {U S : Finset (Fin n)} {v : Fin n}
open SoftField Neighborhood
open scoped NNReal

theorem partner_test (x : Assignment n) (v : Fin n) (U : Finset (Fin n)) (s : Partners d v) :
    Within x v U (signed x ⟨v, s⟩) ↔ s.val ⊆ U := by
  have hv : v ∉ s.val := notMem_mono (mem_powersetCard.mp s.property).1 (notMem_erase _ _)
  rw [Within, and_iff_right (signed_forces x ⟨v, s⟩), signed_vars]
  exact (congrArg (· ⊆ U) (erase_insert hv)).to_iff

theorem other_row (x : Assignment n) (v : Fin n) (U : Finset (Fin n))
    {w : Fin n} (hw : w ≠ v) (s : Partners d w) : ¬Within x v U (signed x ⟨w, s⟩) := by
  intro ht
  exact hw (Finset.singleton_inj.mp ((signed_forces x ⟨w, s⟩).symm.trans ht.1))

theorem read_profiles (x : Assignment n) (r : Rows n d) (v : Fin n) (U : Finset (Fin n)) :
    (collect (mark x) univ r).countP (Within x v U) = (inside U (bag (r v).2)).card := by
  let g (w : Fin n) (i : Fin (r w).1) := signed x ⟨w, (r w).2 i⟩
  change Multiset.countPAddMonoidHom (Within x v U) (∑ w, bag (g w)) = _
  rw [map_sum, sum_eq_single v]
  · change (bag (g v)).countP (Within x v U) = _
    rw [inside, ← Multiset.countP_eq_card_filter, countP_bag, countP_bag]
    exact congrArg Finset.card (filter_congr fun i _ ↦ partner_test x v U ((r v).2 i))
  · intro w _ hw
    change (bag (g w)).countP (Within x v U) = 0
    rw [countP_bag, card_eq_zero, filter_eq_empty_iff]
    exact fun i _ ↦ other_row x v U hw ((r w).2 i)
  · exact fun hn ↦ False.elim (hn (mem_univ _))

theorem profile_equiv (x : Assignment n) (ω : Sample n d) :
    bagRows x (collect (mark x) univ (rows ω)) = profiles ω := by
  funext v
  exact row_ext fun U ↦ congrArg cap (read_profiles x (rows ω) v U)

/-- Failure of the size or flippability test on a signed clause bag. -/
@[expose] def Bad (x : Assignment n) (b : Multiset (RandomClause n k)) :=
  ¬Sound k (bagRows x b)

theorem bad_filter (b : Multiset (RandomClause n k))
    {P : RandomClause n k → Prop} [DecidablePred P]
    (h : ∀ c v, Forces (drawClause c) x v → P c) :
    Bad x (b.filter P) = Bad x b := by
  rw [Bad, bagRows_filter b h, Bad]

theorem bad_cloud (h : d + 1 ≤ n) (a : ℝ≥0) (x : Assignment n) :
    (law h a).real {ω | ¬Sound (d + 1) (profiles ω)} =
      avg (weight (fun c ↦ (fullMean n (d + 1) a : ℝ) * clauseWeight h c))
        (fun t ↦ hit (Bad x) (bag t.2)) := by
  have hf (c : RandomClause n (d + 1)) v (ht : Forces (drawClause c) x v) :
      one x c := by rw [one, ht, card_singleton]
  have hh := law_thin h a x (Bad x)
  have he (ω : Sample n d) :
      Bad x (collect (mark x) univ (rows ω)) = (¬Sound (d + 1) (profiles ω)) := by
    rw [Bad, profile_equiv]
  simp only [he] at hh
  refine hh.trans (congrArg _ (funext fun t ↦ ?_))
  classical
  exact if_congr (bad_filter _ hf).to_iff rfl rfl

end

end

end Papers.arxiv_2611_05981.CoreLaw
