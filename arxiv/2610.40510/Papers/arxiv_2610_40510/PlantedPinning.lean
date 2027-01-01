module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningEntropy

import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite-Sample Pinning Lemma and Appendix E.1–E.2 Entry Point (Lemma E.4)

Formalization of **Lemma E.4 (`lem:rsb-finite-pinning`)** and its uniform-size and Bernoulli-`s`
pinning corollaries from Appendix E.2 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2), together with re-exports of Appendix E.1 (`PlantedPinningConc`, Lemma E.1)
and Appendix E.2 (`PlantedPinningProfiles`, Lemmas E.2–E.3, and `PlantedPinningEntropy`):

1. Permutation-symmetry averaging, unpinned site-entropy monotonicity, telescoping, and
   **Lemma E.4** (`lemma_E4_finite_pinning`).
2. Uniform `J ∈ {0, …, T - 1}` corollary (`lemma_E4_finite_pinning_uniform`), elementary
   binomial maximum point-mass bound (`binomial_max_pmf_le`), and Bernoulli-`s` pinning
   corollary (`lemma_E4_finite_pinning_bernoulli`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Permutation-symmetry averaging, telescoping, and Lemma E.4 -/

section LemmaE4

private lemma exists_perm_map_finset {α : Type*} [Finite α]
    {s t : Finset α} (hcard : #s = #t) :
    ∃ π : Equiv.Perm α, s.map π.toEmbedding = t := by
  let := Fintype.ofFinite α
  classical
  have e1 : {x : α // x ∈ s} ≃ {x : α // x ∈ t} := Fintype.equivOfCardEq (by simp [hcard])
  have e2 : {x : α // x ∉ s} ≃ {x : α // x ∉ t} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard])
  let π : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨π, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun hy => ?_⟩
  · subst hxy
    simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨x, hx⟩).2
  · refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    simp [π, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]

private lemma exists_perm_map_pair {n : ℕ} {W₁ W₂ : Finset (Fin n)} {v₁ v₂ : Fin n}
    (hcard : #W₁ = #W₂) (hv₁ : v₁ ∉ W₁) (hv₂ : v₂ ∉ W₂) :
    ∃ π : Equiv.Perm (Fin n), W₁.map π.toEmbedding = W₂ ∧ π v₁ = v₂ := by
  let π₀ : Equiv.Perm (Fin n) := Equiv.swap v₁ v₂
  let W₁' : Finset (Fin n) := W₁.map π₀.toEmbedding
  have hcard' : #W₁' = #W₂ := by simp [W₁', hcard]
  have hv₂' : v₂ ∉ W₁' := by
    intro h; rcases Finset.mem_map.mp h with ⟨x, hx, hx2⟩
    have : x = v₁ := by simpa [π₀] using congrArg π₀ hx2
    exact hv₁ (this ▸ hx)
  let s₁ : Finset {x : Fin n // x ≠ v₂} := Finset.univ.filter fun x => x.1 ∈ W₁'
  let s₂ : Finset {x : Fin n // x ≠ v₂} := Finset.univ.filter fun x => x.1 ∈ W₂
  have hs_card : ∀ (W : Finset (Fin n)), v₂ ∉ W →
      #(Finset.univ.filter fun x : {x : Fin n // x ≠ v₂} => x.1 ∈ W) = #W := fun W hW =>
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) fun y hy =>
        ⟨⟨y, fun h => hW (h ▸ hy)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hcard_s : #s₁ = #s₂ := (hs_card W₁' hv₂').trans (hcard'.trans (hs_card W₂ hv₂).symm)
  obtain ⟨τ, hτ⟩ := exists_perm_map_finset hcard_s
  let p : Fin n → Prop := fun x => x ≠ v₂
  let π₁ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr τ (Equiv.refl _)).trans (Equiv.sumCompl p))
  have hπ₁_v₂ : π₁ v₂ = v₂ := by
    have hneg : ¬ p v₂ := not_not.mpr rfl
    change (Equiv.sumCompl p) ((Equiv.sumCongr τ (Equiv.refl _)) ((Equiv.sumCompl p).symm v₂)) = v₂
    rw [Equiv.sumCompl_symm_apply_of_neg (p := p) hneg]; rfl
  have hπ₁_ne : ∀ (x : Fin n) (hx : x ≠ v₂), π₁ x = (τ ⟨x, hx⟩).1 := fun x hx => by
    have hpos : p x := hx
    change (Equiv.sumCompl p) ((Equiv.sumCongr τ (Equiv.refl _)) ((Equiv.sumCompl p).symm x)) = _
    rw [Equiv.sumCompl_symm_apply_of_pos (p := p) hpos]; rfl
  refine ⟨π₀.trans π₁, ?_, by simp [π₀, hπ₁_v₂]⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun hy => ?_⟩
  · have hx' : π₀ x ∈ W₁' := Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hne : π₀ x ≠ v₂ := fun h => hv₂' (h ▸ hx')
    rw [hπ₁_ne (π₀ x) hne] at hxy
    have hmem : τ ⟨π₀ x, hne⟩ ∈ s₂ := hτ ▸ Finset.mem_map.mpr
      ⟨⟨π₀ x, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    exact hxy ▸ (Finset.mem_filter.mp hmem).2
  · have hne : y ≠ v₂ := fun h => hv₂ (h ▸ hy)
    have hmem : τ.symm ⟨y, hne⟩ ∈ s₁ := by
      have hy2 : ⟨y, hne⟩ ∈ s₁.map τ.toEmbedding :=
        hτ.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      rcases Finset.mem_map.mp hy2 with ⟨z, hz, hz2⟩
      have hzeq : z = τ.symm ⟨y, hne⟩ := ((Equiv.symm_apply_eq τ).mpr hz2.symm).symm
      exact hzeq ▸ hz
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hmem).2 with ⟨x, hx, hx'⟩
    refine ⟨x, hx, ?_⟩
    have hxne : π₀ x ≠ v₂ := hx' ▸ (τ.symm ⟨y, hne⟩).2
    rw [hπ₁_ne (π₀ x) hxne]
    have hsub : (⟨π₀ x, hxne⟩ : {x : Fin n // x ≠ v₂}) = τ.symm ⟨y, hne⟩ := Subtype.ext hx'
    rw [hsub, Equiv.apply_symm_apply]

private lemma sum_comp_eq_of_const_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (hf : ∀ x ∈ S, f x ∈ T)
    (hconst : ∀ y₁ ∈ T, ∀ y₂ ∈ T, #(S.filter fun x => f x = y₁) = #(S.filter fun x => f x = y₂))
    (g : β → ℝ) :
    (#T : ℝ) * ∑ x ∈ S, g (f x) = (#S : ℝ) * ∑ y ∈ T, g y := by
  by_cases hT : T.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hT
    set c : ℕ := #(S.filter fun x => f x = y₀)
    have hfib : ∑ x ∈ S, g (f x) = (c : ℝ) * ∑ y ∈ T, g y := by
      rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
        Finset.sum_const, nsmul_eq_mul, hconst y hy y₀ hy₀]
    have hcard : (#S : ℝ) = (#T : ℝ) * (c : ℝ) := by
      have hnat : #S = ∑ y ∈ T, #(S.filter fun x => f x = y) :=
        Finset.card_eq_sum_card_fiberwise hf
      rw [Finset.sum_congr rfl fun y hy => hconst y hy y₀ hy₀, Finset.sum_const,
        smul_eq_mul] at hnat
      exact_mod_cast hnat
    rw [hfib, hcard]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Finset.notMem_empty (f x) (hT ▸ hf x hx)
    simp [hT, hS]

private def pairSet (n j : ℕ) : Finset (Finset (Fin n) × Fin n) :=
  ((Finset.univ : Finset (Fin n)).powersetCard j).product Finset.univ |>.filter fun p => p.2 ∉ p.1

private lemma mem_pairSet {n j : ℕ} {p : Finset (Fin n) × Fin n} :
    p ∈ pairSet n j ↔ #p.1 = j ∧ p.2 ∉ p.1 := by
  simp [pairSet, Finset.mem_powersetCard]

private lemma card_pairSet {n j : ℕ} : #(pairSet n j) = Nat.choose n j * (n - j) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := pairSet n j)
    (t := (Finset.univ : Finset (Fin n)).powersetCard j) (f := Prod.fst)
    (fun p hp => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_pairSet.mp hp).1⟩)
  rw [hfib]
  have heach : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      #((pairSet n j).filter fun p => p.1 = U) = n - j := fun U hU => by
    have hcard : #U = j := (Finset.mem_powersetCard.mp hU).2
    have hbij : #((pairSet n j).filter fun p => p.1 = U) = #(Finset.univ \ U) :=
      Finset.card_bij (fun p _ => p.2)
        (fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp1.2 ▸ (mem_pairSet.mp hp1.1).2⟩)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
        (fun v hv => ⟨(U, v), Finset.mem_filter.mpr
          ⟨mem_pairSet.mpr ⟨hcard, (Finset.mem_sdiff.mp hv).2⟩, rfl⟩, rfl⟩)
    rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private noncomputable def avgUnpinnedEntropy {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : (Fin n → Ω) → ℝ) (j : ℕ) : ℝ :=
  if j < n then
    (1 / (#(pairSet n j) : ℝ)) * ∑ p ∈ pairSet n j, condSiteEntropy μ p.1 p.2
  else 0

private lemma avgUnpinnedEntropy_nonneg {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (j : ℕ) : 0 ≤ avgUnpinnedEntropy μ j := by
  dsimp only [avgUnpinnedEntropy]
  split_ifs
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ => condSiteEntropy_nonneg hμ p.1 p.2)
  · exact le_rfl

private lemma avgUnpinnedEntropy_le_log_card {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (j : ℕ) :
    avgUnpinnedEntropy μ j ≤ Real.log (Fintype.card Ω : ℝ) := by
  dsimp only [avgUnpinnedEntropy]
  split_ifs with hjn
  · have hpos : (0 : ℝ) < (#(pairSet n j) : ℝ) := by
      rw [card_pairSet]; exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hjn.le) (by omega))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
      condSiteEntropy_le_log_card hμ p.1 p.2) (by positivity)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hpos.ne'])
  · exact Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)

private lemma avgUnpinnedEntropy_succ_le {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (j : ℕ) :
    avgUnpinnedEntropy μ (j + 1) ≤ avgUnpinnedEntropy μ j := by
  by_cases hjn : j + 1 < n
  · have hj : j < n := by omega
    let Triples : Finset (Finset (Fin n) × Fin n × Fin n) :=
      (((Finset.univ : Finset (Fin n)).powersetCard j).product
        (Finset.univ.product Finset.univ)).filter fun t =>
          t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ t.2.1 ≠ t.2.2
    have hmemT : ∀ t : Finset (Fin n) × Fin n × Fin n,
        t ∈ Triples ↔ #t.1 = j ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ t.2.1 ≠ t.2.2 := fun t => by
      simp [Triples, Finset.mem_powersetCard]
    have hsum_le : ∑ t ∈ Triples, condSiteEntropy μ (insert t.2.1 t.1) t.2.2 ≤
        ∑ t ∈ Triples, condSiteEntropy μ t.1 t.2.2 :=
      Finset.sum_le_sum fun t _ => condSiteEntropy_insert_le hμ t.1 t.2.1 t.2.2
    have hL : (#(pairSet n (j + 1)) : ℝ) *
          ∑ t ∈ Triples, condSiteEntropy μ (insert t.2.1 t.1) t.2.2 =
        (#Triples : ℝ) * ∑ p ∈ pairSet n (j + 1), condSiteEntropy μ p.1 p.2 :=
      sum_comp_eq_of_const_fiber Triples (pairSet n (j + 1)) (fun t => (insert t.2.1 t.1, t.2.2))
        (fun t ht => by
          rcases (hmemT t).mp ht with ⟨hc, hu, hv, huv⟩
          exact mem_pairSet.mpr
            ⟨by rw [Finset.card_insert_of_notMem hu, hc], by simp [hv, huv.symm]⟩)
        (fun p₁ hp₁ p₂ hp₂ => by
          rcases mem_pairSet.mp hp₁ with ⟨hc₁, hv₁⟩
          rcases mem_pairSet.mp hp₂ with ⟨hc₂, hv₂⟩
          obtain ⟨π, hπW, hπv⟩ := exists_perm_map_pair (hc₁.trans hc₂.symm) hv₁ hv₂
          refine Finset.card_bij (fun t _ => (t.1.map π.toEmbedding, π t.2.1, π t.2.2))
            (fun t ht => ?_) (fun t₁ _ t₂ _ h => ?_) (fun t ht => ?_)
          · rcases Finset.mem_filter.mp ht with ⟨htT, htEq⟩
            rcases (hmemT t).mp htT with ⟨hc, hu, hv, huv⟩
            rcases Prod.mk.inj htEq with ⟨hins, hvEq⟩
            refine Finset.mem_filter.mpr ⟨(hmemT _).mpr ⟨by simp [hc], by simp [hu], by simp [hv],
              fun h => huv (π.injective h)⟩, Prod.ext ?_ (by rw [hvEq, hπv])⟩
            change insert (π.toEmbedding t.2.1) (t.1.map π.toEmbedding) = p₂.1
            rw [← Finset.map_insert, hins, hπW]
          · rcases Prod.mk.inj h with ⟨hU, h2⟩
            rcases Prod.mk.inj h2 with ⟨hu, hv⟩
            exact Prod.ext (by ext x; simpa using Finset.ext_iff.mp hU (π x))
              (Prod.ext (π.injective hu) (π.injective hv))
          · rcases Finset.mem_filter.mp ht with ⟨htT, htEq⟩
            rcases (hmemT t).mp htT with ⟨hc, hu, hv, huv⟩
            rcases Prod.mk.inj htEq with ⟨hins, hvEq⟩
            refine ⟨(t.1.map π.symm.toEmbedding, π.symm t.2.1, π.symm t.2.2),
              Finset.mem_filter.mpr ⟨(hmemT _).mpr ⟨by simp [hc], by simp [hu], by simp [hv],
                fun h => huv (π.symm.injective h)⟩, Prod.ext ?_ ?_⟩, ?_⟩
            · change insert (π.symm.toEmbedding t.2.1) (t.1.map π.symm.toEmbedding) = p₁.1
              rw [← Finset.map_insert, hins, ← hπW]; ext x; simp
            · rw [hvEq, ← hπv]; simp
            · exact Prod.ext (by ext x; simp) (Prod.ext (by simp) (by simp)))
        (fun p => condSiteEntropy μ p.1 p.2)
    have hR : (#(pairSet n j) : ℝ) * ∑ t ∈ Triples, condSiteEntropy μ t.1 t.2.2 =
        (#Triples : ℝ) * ∑ p ∈ pairSet n j, condSiteEntropy μ p.1 p.2 :=
      sum_comp_eq_of_const_fiber Triples (pairSet n j) (fun t => (t.1, t.2.2))
        (fun t ht => by
          rcases (hmemT t).mp ht with ⟨hc, _, hv, _⟩; exact mem_pairSet.mpr ⟨hc, hv⟩)
        (fun p₁ hp₁ p₂ hp₂ => by
          rcases mem_pairSet.mp hp₁ with ⟨hc₁, hv₁⟩
          rcases mem_pairSet.mp hp₂ with ⟨hc₂, hv₂⟩
          obtain ⟨π, hπW, hπv⟩ := exists_perm_map_pair (hc₁.trans hc₂.symm) hv₁ hv₂
          refine Finset.card_bij (fun t _ => (t.1.map π.toEmbedding, π t.2.1, π t.2.2))
            (fun t ht => ?_) (fun t₁ _ t₂ _ h => ?_) (fun t ht => ?_)
          · rcases Finset.mem_filter.mp ht with ⟨htT, htEq⟩
            rcases (hmemT t).mp htT with ⟨hc, hu, hv, huv⟩
            rcases Prod.mk.inj htEq with ⟨hU, hvEq⟩
            exact Finset.mem_filter.mpr ⟨(hmemT _).mpr ⟨by simp [hc], by simp [hu], by simp [hv],
              fun h => huv (π.injective h)⟩, Prod.ext (by rw [hU, hπW]) (by rw [hvEq, hπv])⟩
          · rcases Prod.mk.inj h with ⟨hU, h2⟩
            rcases Prod.mk.inj h2 with ⟨hu, hv⟩
            exact Prod.ext (by ext x; simpa using Finset.ext_iff.mp hU (π x))
              (Prod.ext (π.injective hu) (π.injective hv))
          · rcases Finset.mem_filter.mp ht with ⟨htT, htEq⟩
            rcases (hmemT t).mp htT with ⟨hc, hu, hv, huv⟩
            rcases Prod.mk.inj htEq with ⟨hU, hvEq⟩
            refine ⟨(t.1.map π.symm.toEmbedding, π.symm t.2.1, π.symm t.2.2),
              Finset.mem_filter.mpr ⟨(hmemT _).mpr ⟨by simp [hc], by simp [hu], by simp [hv],
                fun h => huv (π.symm.injective h)⟩, Prod.ext ?_ ?_⟩, ?_⟩
            · rw [hU, ← hπW]; ext x; simp
            · rw [hvEq, ← hπv]; simp
            · exact Prod.ext (by ext x; simp) (Prod.ext (by simp) (by simp)))
        (fun p => condSiteEntropy μ p.1 p.2)
    have hT_pos : (0 : ℝ) < (#Triples : ℝ) := by
      have hne : Triples.Nonempty := by
        obtain ⟨W, hW⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
          (n := j) (by simp; omega)
        have hcomp : 2 ≤ #(Finset.univ \ W) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hW.2]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ \ W))
        exact ⟨(W, u, v), (hmemT _).mpr ⟨hW.2, (Finset.mem_sdiff.mp hu).2,
          (Finset.mem_sdiff.mp hv).2, huv⟩⟩
      exact Nat.cast_pos.mpr hne.card_pos
    have hP1 : (0 : ℝ) < (#(pairSet n (j + 1)) : ℝ) := by
      rw [card_pairSet]; exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hjn.le) (by omega))
    have hP0 : (0 : ℝ) < (#(pairSet n j) : ℝ) := by
      rw [card_pairSet]; exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hj.le) (by omega))
    simp only [avgUnpinnedEntropy, hjn, hj, ↓reduceIte]
    have hmul : (#Triples : ℝ) * ((1 / (#(pairSet n (j + 1)) : ℝ)) *
          ∑ p ∈ pairSet n (j + 1), condSiteEntropy μ p.1 p.2) ≤
        (#Triples : ℝ) * ((1 / (#(pairSet n j) : ℝ)) *
          ∑ p ∈ pairSet n j, condSiteEntropy μ p.1 p.2) := by
      have h1 : (#Triples : ℝ) * ((1 / (#(pairSet n (j + 1)) : ℝ)) *
            ∑ p ∈ pairSet n (j + 1), condSiteEntropy μ p.1 p.2) =
          ∑ t ∈ Triples, condSiteEntropy μ (insert t.2.1 t.1) t.2.2 := by
        field_simp [hP1.ne']; linarith [hL]
      have h2 : (#Triples : ℝ) * ((1 / (#(pairSet n j) : ℝ)) *
            ∑ p ∈ pairSet n j, condSiteEntropy μ p.1 p.2) =
          ∑ t ∈ Triples, condSiteEntropy μ t.1 t.2.2 := by
        field_simp [hP0.ne']; linarith [hR]
      linarith
    exact le_of_mul_le_mul_left hmul hT_pos
  · simp only [avgUnpinnedEntropy, hjn, ↓reduceIte]
    exact avgUnpinnedEntropy_nonneg hμ j

private lemma avgUnpinnedEntropy_antitone {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) : Antitone (avgUnpinnedEntropy μ) :=
  antitone_nat_of_succ_le (avgUnpinnedEntropy_succ_le hμ)

private lemma sum_telescoping_entropy {n k : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ t ∈ Finset.range k,
        (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) ≤
      (k : ℝ) * ((k : ℝ) - 1) / 2 * Real.log (Fintype.card Ω : ℝ) := by
  rw [Finset.sum_comm]
  have heach : ∀ t : ℕ, ∑ j ∈ Finset.range (n + 1),
      (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) ≤
      (t : ℝ) * Real.log (Fintype.card Ω : ℝ) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : ∑ j ∈ Finset.range (n + 1),
            (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + (t + 1))) =
          (∑ j ∈ Finset.range (n + 1), (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t))) +
          (∑ j ∈ Finset.range (n + 1),
            (avgUnpinnedEntropy μ (j + t) - avgUnpinnedEntropy μ (j + t + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have htel : ∑ j ∈ Finset.range (n + 1),
            (avgUnpinnedEntropy μ (j + t) - avgUnpinnedEntropy μ (j + t + 1)) =
          avgUnpinnedEntropy μ t - avgUnpinnedEntropy μ (n + 1 + t) := by
        have h := Finset.sum_range_sub' (fun j => avgUnpinnedEntropy μ (j + t)) (n + 1)
        simpa [Nat.add_assoc, Nat.add_comm] using h
      have hle : avgUnpinnedEntropy μ t - avgUnpinnedEntropy μ (n + 1 + t) ≤
          Real.log (Fintype.card Ω : ℝ) := by
        linarith [avgUnpinnedEntropy_le_log_card hμ t, avgUnpinnedEntropy_nonneg hμ (n + 1 + t)]
      rw [hsplit, htel, Nat.cast_add, Nat.cast_one]; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) => heach t
  rw [← Finset.sum_mul] at hsum
  refine hsum.trans_eq ?_
  congr 1
  have htri : 2 * ∑ t ∈ Finset.range k, t = k * (k - 1) := by
    rw [mul_comm]; exact Finset.sum_range_id_mul_two k
  have htriR : 2 * ∑ t ∈ Finset.range k, (t : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    cases k with
    | zero => simp
    | succ m =>
      have hnat : 2 * ∑ t ∈ Finset.range (m + 1), t = (m + 1) * m := by simpa using htri
      have h1 : ((2 * ∑ t ∈ Finset.range (m + 1), t : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at h1 ⊢; linarith
  linarith

private lemma pinned_kl_sum_fixed_size_le {n k j : ℕ} (hjn : j ≤ n) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) :
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
        ∑ τ : Fin n → Ω, μ τ *
          discreteKL (marginalK (pinnedPMF μ U τ) vs) (prodMarginal1 (pinnedPMF μ U τ) vs) ≤
      (Nat.choose n j : ℝ) * (n : ℝ) ^ k *
        ∑ t ∈ Finset.range k, (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) := by
  let All : Finset (Finset (Fin n) × (Fin k → Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard j).product
      (Finset.univ.filter fun vs : Fin k → Fin n => Function.Injective vs)
  let unp : Finset (Fin n) × (Fin k → Fin n) → Finset (Fin k) :=
    fun p => Finset.univ.filter fun i : Fin k => p.2 i ∉ p.1
  let F : Finset (Fin n) × (Fin k → Fin n) → ℝ := fun p =>
    ∑ τ : Fin n → Ω, μ τ *
      discreteKL (marginalK (pinnedPMF μ p.1 τ) p.2) (prodMarginal1 (pinnedPMF μ p.1 τ) p.2)
  have hF_eq : ∀ p ∈ All, F p = ∑ i ∈ unp p,
      (condSiteEntropy μ p.1 (p.2 i) - condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i)) := by
    intro p hp
    have hinj : Function.Injective p.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hchain : F p = ∑ i : Fin k,
        (condSiteEntropy μ p.1 (p.2 i) - condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i)) := by
      dsimp only [F]
      simp_rw [fun τ => discreteKL_marginalK_chain_rule k (isSpinPMF_pinnedPMF hμ p.1 τ) p.2 hinj,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, sum_condSiteEntropy_pinnedPMF hμ p.1 _ (p.2 i)]
      rfl
    rw [hchain, ← Finset.sum_subset (Finset.subset_univ (unp p))]
    intro i _ hi
    have hmem : p.2 i ∈ p.1 := not_not.mp (by simpa [unp] using hi)
    rw [condSiteEntropy_of_mem hμ hmem,
      condSiteEntropy_of_mem hμ (Finset.mem_union_left _ hmem), sub_self]
  have hcell : ∀ I : Finset (Fin k),
      ∑ p ∈ All.filter (fun p => unp p = I), F p ≤
        (#(All.filter fun p => unp p = I) : ℝ) *
          ∑ t ∈ Finset.range k, (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) := by
    intro I
    let Cell := All.filter fun p => unp p = I
    have hrew : ∑ p ∈ Cell, F p = ∑ i ∈ I,
        ((∑ p ∈ Cell, condSiteEntropy μ p.1 (p.2 i)) -
          ∑ p ∈ Cell, condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i)) := by
      calc ∑ p ∈ Cell, F p
          = ∑ p ∈ Cell, ∑ i ∈ I,
              (condSiteEntropy μ p.1 (p.2 i) -
                condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i)) :=
            Finset.sum_congr rfl fun p hp => by
              rw [hF_eq p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2]
        _ = ∑ i ∈ I, ∑ p ∈ Cell,
              (condSiteEntropy μ p.1 (p.2 i) -
                condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_sub_distrib _ _
    rw [hrew]
    have hterm : ∀ i ∈ I,
        (∑ p ∈ Cell, condSiteEntropy μ p.1 (p.2 i)) -
          (∑ p ∈ Cell, condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i)) =
        (#Cell : ℝ) * (avgUnpinnedEntropy μ j -
          avgUnpinnedEntropy μ (j + #(I.filter fun t => t < i))) := fun i hi => by
      set m := #(I.filter fun t => t < i)
      by_cases hC : Cell.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hC
        have hmem_p : ∀ p ∈ Cell,
            #(p.1 ∪ prefixSet p.2 i) = j + m ∧ p.2 i ∉ p.1 ∪ prefixSet p.2 i := fun p hp => by
          have hpA := (Finset.mem_filter.mp hp).1
          have hpI : unp p = I := (Finset.mem_filter.mp hp).2
          have hU : #p.1 = j := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpA).1).2
          have hinj : Function.Injective p.2 :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hpA).2).2
          have hvi : p.2 i ∉ p.1 := by
            have hi' : i ∈ unp p := hpI.symm ▸ hi
            exact (Finset.mem_filter.mp hi').2
          have hdisj : Disjoint p.1 ((I.filter fun t => t < i).image p.2) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 => by
              rcases Finset.mem_image.mp hx2 with ⟨t, ht, rfl⟩
              have ht' : t ∈ unp p := hpI.symm ▸ (Finset.mem_filter.mp ht).1
              exact (Finset.mem_filter.mp ht').2 hx1
          have hunion : p.1 ∪ prefixSet p.2 i = p.1 ∪ (I.filter fun t => t < i).image p.2 := by
            ext x; simp only [Finset.mem_union, prefixSet, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨fun h => h.elim Or.inl fun ⟨t, ht, htx⟩ => ?_,
              fun h => h.elim Or.inl fun ⟨t, ⟨_, ht⟩, htx⟩ => Or.inr ⟨t, ht, htx⟩⟩
            by_cases hxp : x ∈ p.1
            · exact Or.inl hxp
            · have htI : t ∈ I :=
                hpI ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, htx.symm ▸ hxp⟩
              exact Or.inr ⟨t, ⟨htI, ht⟩, htx⟩
          refine ⟨?_, ?_⟩
          · rw [hunion, Finset.card_union_of_disjoint hdisj, hU,
              Finset.card_image_of_injective _ hinj]
          · simp only [Finset.mem_union, prefixSet, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, not_or, not_exists, not_and]
            exact ⟨hvi, fun t ht hEq => (ne_of_lt ht) (hinj hEq)⟩
        have hjm_lt : j + m < n := by
          obtain ⟨hc, hv⟩ := hmem_p p₀ hp₀
          have hle := Finset.card_le_card
            (Finset.subset_univ (insert (p₀.2 i) (p₀.1 ∪ prefixSet p₀.2 i)))
          rw [Finset.card_insert_of_notMem hv, hc, Finset.card_univ, Fintype.card_fin] at hle
          omega
        have hj_lt : j < n := by omega
        have hperm_act : ∀ (π : Equiv.Perm (Fin n)) (p : Finset (Fin n) × (Fin k → Fin n)),
            p ∈ Cell → (p.1.map π.toEmbedding, π ∘ p.2) ∈ Cell := fun π p hp => by
          have hpA := (Finset.mem_filter.mp hp).1
          have hpI : unp p = I := (Finset.mem_filter.mp hp).2
          have hU : #p.1 = j := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpA).1).2
          have hinj : Function.Injective p.2 :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hpA).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hU]⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective.comp hinj⟩⟩, ?_⟩
          rw [← hpI]; ext t; simp [unp]
        have hS1 : (#(pairSet n j) : ℝ) * ∑ p ∈ Cell, condSiteEntropy μ p.1 (p.2 i) =
            (#Cell : ℝ) * ∑ q ∈ pairSet n j, condSiteEntropy μ q.1 q.2 :=
          sum_comp_eq_of_const_fiber Cell (pairSet n j) (fun p => (p.1, p.2 i))
            (fun p hp => by
              have hi' : i ∈ unp p := (Finset.mem_filter.mp hp).2.symm ▸ hi
              exact mem_pairSet.mpr
                ⟨(Finset.mem_powersetCard.mp (Finset.mem_product.mp
                  (Finset.mem_filter.mp hp).1).1).2, (Finset.mem_filter.mp hi').2⟩)
            (fun q₁ hq₁ q₂ hq₂ => by
              rcases mem_pairSet.mp hq₁ with ⟨hc₁, hv₁⟩
              rcases mem_pairSet.mp hq₂ with ⟨hc₂, hv₂⟩
              obtain ⟨π, hπW, hπv⟩ := exists_perm_map_pair (hc₁.trans hc₂.symm) hv₁ hv₂
              refine Finset.card_bij (fun p _ => (p.1.map π.toEmbedding, π ∘ p.2))
                (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_) (fun p hp => ?_)
              · rcases Finset.mem_filter.mp hp with ⟨hpC, hpEq⟩
                rcases Prod.mk.inj hpEq with ⟨hU, hv⟩
                exact Finset.mem_filter.mpr ⟨hperm_act π p hpC,
                  Prod.ext (by rw [hU, hπW]) (by simp [hv, hπv])⟩
              · rcases Prod.mk.inj h with ⟨hU, hvs⟩
                exact Prod.ext (by ext x; simpa using Finset.ext_iff.mp hU (π x))
                  (funext fun t => π.injective (congrFun hvs t))
              · rcases Finset.mem_filter.mp hp with ⟨hpC, hpEq⟩
                rcases Prod.mk.inj hpEq with ⟨hU, hv⟩
                refine ⟨(p.1.map π.symm.toEmbedding, π.symm ∘ p.2),
                  Finset.mem_filter.mpr ⟨hperm_act π.symm p hpC,
                    Prod.ext (by rw [hU, ← hπW]; ext x; simp) (by simp [hv, ← hπv])⟩,
                  Prod.ext (by ext x; simp) (funext fun t => by simp)⟩)
            (fun q => condSiteEntropy μ q.1 q.2)
        have hS2 : (#(pairSet n (j + m)) : ℝ) *
              ∑ p ∈ Cell, condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i) =
            (#Cell : ℝ) * ∑ q ∈ pairSet n (j + m), condSiteEntropy μ q.1 q.2 :=
          sum_comp_eq_of_const_fiber Cell (pairSet n (j + m))
            (fun p => (p.1 ∪ prefixSet p.2 i, p.2 i))
            (fun p hp => mem_pairSet.mpr (hmem_p p hp))
            (fun q₁ hq₁ q₂ hq₂ => by
              rcases mem_pairSet.mp hq₁ with ⟨hc₁, hv₁⟩
              rcases mem_pairSet.mp hq₂ with ⟨hc₂, hv₂⟩
              obtain ⟨π, hπW, hπv⟩ := exists_perm_map_pair (hc₁.trans hc₂.symm) hv₁ hv₂
              have hmap_pref : ∀ (π' : Equiv.Perm (Fin n)) (vs : Fin k → Fin n),
                  prefixSet (π' ∘ vs) i = (prefixSet vs i).map π'.toEmbedding := fun π' vs => by
                ext x
                simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
                exact ⟨fun ⟨t, ht, htx⟩ => ⟨vs t, ⟨t, ht, rfl⟩, htx⟩,
                  fun ⟨y, ⟨t, ht, hy⟩, hyx⟩ => ⟨t, ht, hy.symm ▸ hyx⟩⟩
              refine Finset.card_bij (fun p _ => (p.1.map π.toEmbedding, π ∘ p.2))
                (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_) (fun p hp => ?_)
              · rcases Finset.mem_filter.mp hp with ⟨hpC, hpEq⟩
                rcases Prod.mk.inj hpEq with ⟨hU, hv⟩
                refine Finset.mem_filter.mpr ⟨hperm_act π p hpC,
                  Prod.ext ?_ (by simp [hv, hπv])⟩
                rw [hmap_pref, ← Finset.map_union, hU, hπW]
              · rcases Prod.mk.inj h with ⟨hU, hvs⟩
                exact Prod.ext (by ext x; simpa using Finset.ext_iff.mp hU (π x))
                  (funext fun t => π.injective (congrFun hvs t))
              · rcases Finset.mem_filter.mp hp with ⟨hpC, hpEq⟩
                rcases Prod.mk.inj hpEq with ⟨hU, hv⟩
                refine ⟨(p.1.map π.symm.toEmbedding, π.symm ∘ p.2),
                  Finset.mem_filter.mpr ⟨hperm_act π.symm p hpC,
                    Prod.ext ?_ (by simp [hv, ← hπv])⟩,
                  Prod.ext (by ext x; simp) (funext fun t => by simp)⟩
                rw [hmap_pref, ← Finset.map_union, hU, ← hπW]; ext x; simp)
            (fun q => condSiteEntropy μ q.1 q.2)
        have hP0 : (0 : ℝ) < (#(pairSet n j) : ℝ) := by
          rw [card_pairSet]
          exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hj_lt.le) (by omega))
        have hPm : (0 : ℝ) < (#(pairSet n (j + m)) : ℝ) := by
          rw [card_pairSet]
          exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hjm_lt.le) (by omega))
        simp only [avgUnpinnedEntropy, hj_lt, hjm_lt, ↓reduceIte]
        have h1 : ∑ p ∈ Cell, condSiteEntropy μ p.1 (p.2 i) =
            (#Cell : ℝ) * ((1 / (#(pairSet n j) : ℝ)) *
              ∑ q ∈ pairSet n j, condSiteEntropy μ q.1 q.2) := by
          field_simp [hP0.ne']; linarith [hS1]
        have h2 : ∑ p ∈ Cell, condSiteEntropy μ (p.1 ∪ prefixSet p.2 i) (p.2 i) =
            (#Cell : ℝ) * ((1 / (#(pairSet n (j + m)) : ℝ)) *
              ∑ q ∈ pairSet n (j + m), condSiteEntropy μ q.1 q.2) := by
          field_simp [hPm.ne']; linarith [hS2]
        rw [h1, h2]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hC; simp [hC]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hbij : ∑ i ∈ I, (avgUnpinnedEntropy μ j -
          avgUnpinnedEntropy μ (j + #(I.filter fun t => t < i))) =
        ∑ t ∈ Finset.range #I, (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) := by
      refine Finset.sum_bij (fun i _ => #(I.filter fun t => t < i))
        (fun i hi => Finset.mem_range.mpr (Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => by
            have hmem : i ∈ I.filter (fun t => t < i) := h.symm ▸ hi
            exact lt_irrefl i (Finset.mem_filter.mp hmem).2⟩)))
        (fun i₁ hi₁ i₂ hi₂ heq => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : #(I.filter fun t => t < i₁) < #(I.filter fun t => t < i₂) :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun t ht => Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp ht).1, lt_trans (Finset.mem_filter.mp ht).2 hlt⟩,
                fun h => by
                  have hmem : i₁ ∈ I.filter (fun t => t < i₁) :=
                    h.symm ▸ Finset.mem_filter.mpr ⟨hi₁, hlt⟩
                  exact lt_irrefl i₁ (Finset.mem_filter.mp hmem).2⟩)
            omega
          · have hlt' : #(I.filter fun t => t < i₂) < #(I.filter fun t => t < i₁) :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun t ht => Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp ht).1, lt_trans (Finset.mem_filter.mp ht).2 hgt⟩,
                fun h => by
                  have hmem : i₂ ∈ I.filter (fun t => t < i₂) :=
                    h.symm ▸ Finset.mem_filter.mpr ⟨hi₂, hgt⟩
                  exact lt_irrefl i₂ (Finset.mem_filter.mp hmem).2⟩)
            omega)
        (fun m hm => by
          let e := I.orderEmbOfFin rfl
          refine ⟨e ⟨m, Finset.mem_range.mp hm⟩, Finset.orderEmbOfFin_mem I rfl _, ?_⟩
          have hfilt : I.filter (fun t => t < e ⟨m, Finset.mem_range.mp hm⟩) =
              (Finset.univ.filter fun r : Fin #I => r.1 < m).image e := by
            ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hxI, hlt⟩ => ?_, fun ⟨r, hr, hrx⟩ =>
              ⟨hrx ▸ Finset.orderEmbOfFin_mem I rfl r, hrx ▸ e.strictMono hr⟩⟩
            have hxr : x ∈ Set.range e :=
              (Finset.range_orderEmbOfFin I rfl).symm ▸ (Finset.mem_coe.mpr hxI)
            obtain ⟨r, hr⟩ := hxr
            exact ⟨r, (e.strictMono.lt_iff_lt).mp (hr.symm ▸ hlt), hr⟩
          rw [hfilt, Finset.card_image_of_injective _ e.injective]
          exact (Finset.card_bij (fun r _ => r.1)
            (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
            (fun _ _ _ _ h => Fin.ext h) fun t ht =>
              ⟨⟨t, lt_trans (Finset.mem_range.mp ht) (Finset.mem_range.mp hm)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩).trans
            (Finset.card_range m))
        (fun _ _ => rfl)
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono ((Finset.card_le_univ I).trans_eq (Fintype.card_fin k)))
      fun t _ _ => sub_nonneg.mpr (avgUnpinnedEntropy_antitone hμ (Nat.le_add_right j t))
  have hpart : ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
          ∑ τ : Fin n → Ω, μ τ *
            discreteKL (marginalK (pinnedPMF μ U τ) vs) (prodMarginal1 (pinnedPMF μ U τ) vs) =
      ∑ I : Finset (Fin k), ∑ p ∈ All.filter (fun p => unp p = I), F p := by
    rw [← Finset.sum_product']
    exact (Finset.sum_fiberwise_of_maps_to (s := All) (t := Finset.univ) (g := unp)
      (fun _ _ => Finset.mem_univ _) F).symm
  rw [hpart]
  have hsum_cells : ∑ I : Finset (Fin k), (#(All.filter fun p => unp p = I) : ℝ) = (#All : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (f := unp) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hall_le : (#All : ℝ) ≤ (Nat.choose n j : ℝ) * (n : ℝ) ^ k := by
    have hnat : #All ≤ Nat.choose n j * n ^ k := by
      dsimp only [All]
      rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans_eq (by simp))
    exact_mod_cast hnat
  have htel_nn : 0 ≤ ∑ t ∈ Finset.range k,
      (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) :=
    Finset.sum_nonneg fun t _ =>
      sub_nonneg.mpr (avgUnpinnedEntropy_antitone hμ (Nat.le_add_right j t))
  exact ((Finset.sum_le_sum fun I _ => hcell I).trans_eq
    (by rw [← Finset.sum_mul, hsum_cells])).trans (mul_le_mul_of_nonneg_right hall_le htel_nn)

private lemma card_not_injective_le {n k : ℕ} (hn : 1 ≤ n) :
    (#(Finset.univ.filter fun vs : Fin k → Fin n => ¬ Function.Injective vs) : ℝ) / (n : ℝ) ^ k ≤
      (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hk : k ≤ 1
  · have hemp : Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun vs _ => not_not.mpr fun a b _ => Fin.ext (by omega)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    have h0 : k = 0 ∨ k = 1 := by omega
    rcases h0 with rfl | rfl <;> simp
  · push Not at hk
    let Pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
    have hsub : Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs) ⊆
        Pairs.biUnion fun p => Finset.univ.filter fun vs : Fin k → Fin n => vs p.1 = vs p.2 := by
      intro vs hvs
      have hni := (Finset.mem_filter.mp hvs).2
      unfold Function.Injective at hni; push Not at hni
      rcases hni with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
    have hpair_card : ∀ p ∈ Pairs,
        #(Finset.univ.filter fun vs : Fin k → Fin n => vs p.1 = vs p.2) = n ^ (k - 1) := by
      intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      have hbij : #(Finset.univ.filter fun vs : Fin k → Fin n => vs p.1 = vs p.2) =
          #(Finset.univ : Finset ({i : Fin k // i ≠ p.2} → Fin n)) :=
        Finset.card_bij (fun vs _ i => vs i.1) (fun _ _ => Finset.mem_univ _)
          (fun vs₁ h₁ vs₂ h₂ h => funext fun i => by
            by_cases hi : i = p.2
            · subst hi
              exact (Finset.mem_filter.mp h₁).2.symm.trans
                ((congrFun h ⟨p.1, hne⟩).trans (Finset.mem_filter.mp h₂).2)
            · exact congrFun h ⟨i, hi⟩)
          (fun f _ => ⟨fun i => if h : i = p.2 then f ⟨p.1, hne⟩ else f ⟨i, h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne]⟩,
            funext fun ⟨i, hi⟩ => by simp [hi]⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_eq]
    have hPairs_card : 2 * #Pairs = k * (k - 1) := by
      let OffDiag := Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2
      have hdisj : Disjoint Pairs (Pairs.image Prod.swap) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
          exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq).2
      have hunion : Pairs ∪ Pairs.image Prod.swap = OffDiag := by
        ext ⟨a, b⟩
        simp only [Pairs, OffDiag, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        exact ⟨fun h => h.elim ne_of_lt fun ⟨_, _, hlt, ha, hb⟩ => (ha ▸ hb ▸ ne_of_gt hlt),
          fun h => (lt_or_gt_of_ne h).elim Or.inl fun hgt => Or.inr ⟨b, a, hgt, rfl, rfl⟩⟩
      have h2 : #OffDiag = 2 * #Pairs := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
      have hdiag : #(Finset.univ.filter fun p : Fin k × Fin k => p.1 = p.2) = k :=
        (Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ h₁ p₂ h₂ h => Prod.ext h ((Finset.mem_filter.mp h₁).2.symm.trans
            (h.trans (Finset.mem_filter.mp h₂).2)))
          fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩).trans
          (by simp)
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k × Fin k))) (fun p => p.1 = p.2)
      rw [hdiag, show Finset.univ.filter (fun p : Fin k × Fin k => ¬ p.1 = p.2) = OffDiag by rfl,
        h2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hmul : k * k = k + k * (k - 1) := by
        cases k with | zero => omega | succ m => simp [Nat.mul_succ]; ring
      omega
    have hcard_le : #(Finset.univ.filter fun vs : Fin k → Fin n => ¬ Function.Injective vs) ≤
        #Pairs * n ^ (k - 1) :=
      (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans_eq
        (by rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, smul_eq_mul]))
    have hcard_leR : (#(Finset.univ.filter fun vs : Fin k → Fin n => ¬ Function.Injective vs) : ℝ) ≤
        (#Pairs : ℝ) * (n : ℝ) ^ (k - 1) := by exact_mod_cast hcard_le
    have hPairsR : (2 : ℝ) * (#Pairs : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h1 : (2 : ℝ) * (#Pairs : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hPairs_card
      rw [h1, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hpow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ k)]
    refine hcard_leR.trans_eq ?_
    rw [hpow]; field_simp [hnR.ne']; linarith

private lemma weighted_sum_le_sqrt_weighted_sum_sq {α : Type*} [Fintype α]
    {w f : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : α, w x ≤ 1) :
    ∑ x : α, w x * f x ≤ Real.sqrt (∑ x : α, w x * f x ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * f x)
  have h1 : ∀ x : α, Real.sqrt (w x) * (Real.sqrt (w x) * f x) = w x * f x := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw x)]
  have h2 : ∀ x : α, Real.sqrt (w x) ^ 2 = w x := fun x => Real.sq_sqrt (hw x)
  have h3 : ∀ x : α, (Real.sqrt (w x) * f x) ^ 2 = w x * f x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (hw x)]
  simp_rw [h1, h2, h3] at hcs
  have hnn : 0 ≤ ∑ x : α, w x * f x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hsq : (∑ x : α, w x * f x) ^ 2 ≤ ∑ x : α, w x * f x ^ 2 :=
    hcs.trans ((mul_le_mul_of_nonneg_right hw_sum hnn).trans_eq (one_mul _))
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt hnn]; exact hsq) (Real.sqrt_nonneg _)

/-- Expected `k`-point factorization TV error after pinning a fixed subset `U ⊆ Fin n` to a
configuration `τ ~ μ`. -/
@[expose] noncomputable def expectedPinnedKPointTV {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : (Fin n → Ω) → ℝ) (k : ℕ) (U : Finset (Fin n)) : ℝ :=
  ∑ τ : Fin n → Ω, μ τ * avgKPointTV (pinnedPMF μ U τ) k

/-- Expected `k`-point factorization TV error after pinning a uniformly random `j`-subset `U`
of `Fin n` to `τ ~ μ`. -/
@[expose] noncomputable def expectedSizePinnedKPointTV {n : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (μ : (Fin n → Ω) → ℝ) (k j : ℕ) : ℝ :=
  (1 / (#((Finset.univ : Finset (Fin n)).powersetCard j) : ℝ)) *
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j, expectedPinnedKPointTV μ k U

/-- **Lemma E.4 (`lem:rsb-finite-pinning`)**: for any spin PMF `μ` on `Fin n → Ω` (`n ≥ 1`),
any random pinning-size law `pJ` on `{0, …, n}` with `pJ j ≤ pStar` for all `j`, and
independent uniform `v₁, …, v_k ∈ Fin n`, the expected `k`-point factorization TV error of the
pinned law `μ^U` is at most `√(k(k - 1) log |Ω| pStar / 4) + k(k - 1) / (2 n)`. -/
theorem lemma_E4_finite_pinning {n k : ℕ} (hn : 1 ≤ n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ)
    {pJ : Fin (n + 1) → ℝ} (hpJ_nn : ∀ j, 0 ≤ pJ j) (hpJ_sum : ∑ j : Fin (n + 1), pJ j = 1)
    {pStar : ℝ} (hpStar : ∀ j : Fin (n + 1), pJ j ≤ pStar) :
    ∑ j : Fin (n + 1), pJ j * expectedSizePinnedKPointTV μ k j.1 ≤
      Real.sqrt ((k : ℝ) * ((k : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) * pStar / 4) +
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard_pc : ∀ j : Fin (n + 1),
      #((Finset.univ : Finset (Fin n)).powersetCard j.1) = Nat.choose n j.1 := fun j => by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch_pos : ∀ j : Fin (n + 1), (0 : ℝ) < (Nat.choose n j.1 : ℝ) := fun j =>
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))
  let tv : Finset (Fin n) → (Fin n → Ω) → (Fin k → Fin n) → ℝ := fun U τ vs =>
    tvDist (marginalK (pinnedPMF μ U τ) vs) (prodMarginal1 (pinnedPMF μ U τ) vs)
  have htv_le1 : ∀ U τ vs, tv U τ vs ≤ 1 := fun U τ vs => by
    have h1 := isPMF_marginalK (isSpinPMF_pinnedPMF hμ U τ) vs
    have h2 := isPMF_prodMarginal1 (isSpinPMF_pinnedPMF hμ U τ) vs
    simp only [tv, tvDist]
    have hle : ∑ x : Fin k → Ω,
        |marginalK (pinnedPMF μ U τ) vs x - prodMarginal1 (pinnedPMF μ U τ) vs x| ≤
        ∑ x : Fin k → Ω,
          (marginalK (pinnedPMF μ U τ) vs x + prodMarginal1 (pinnedPMF μ U τ) vs x) :=
      Finset.sum_le_sum fun x _ => abs_le.mpr
        ⟨by linarith [h1.1 x, h2.1 x], by linarith [h1.1 x, h2.1 x]⟩
    rw [Finset.sum_add_distrib, h1.2, h2.2] at hle; linarith
  have hsplit_lhs : ∑ j : Fin (n + 1), pJ j * expectedSizePinnedKPointTV μ k j.1 =
      (∑ j : Fin (n + 1), pJ j * ((1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
          ∑ τ : Fin n → Ω, μ τ *
            ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
              tv U τ vs)) +
      (∑ j : Fin (n + 1), pJ j * ((1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
          ∑ τ : Fin n → Ω, μ τ *
            ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs),
              tv U τ vs)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [expectedSizePinnedKPointTV, expectedPinnedKPointTV, avgKPointTV, Fintype.card_fin,
      hcard_pc j]
    rw [← mul_add, ← mul_add]
    congr 1
    have hinner : ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
          ∑ τ : Fin n → Ω, μ τ * ((1 / (n : ℝ) ^ k) * ∑ vs : Fin k → Fin n, tv U τ vs) =
        (1 / (n : ℝ) ^ k) *
          ((∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
              ∑ τ : Fin n → Ω, μ τ *
                ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
                  tv U τ vs) +
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
              ∑ τ : Fin n → Ω, μ τ *
                ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs),
                  tv U τ vs) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_add,
        Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun vs : Fin k → Fin n => Function.Injective vs)]
      ring
    rw [hinner]
    have hmul : (1 / (Nat.choose n j.1 : ℝ)) * (1 / (n : ℝ) ^ k) =
        1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k) := by ring
    rw [← mul_assoc, hmul]
  rw [hsplit_lhs]
  have hnoninj : (∑ j : Fin (n + 1), pJ j * ((1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
          ∑ τ : Fin n → Ω, μ τ *
            ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs),
              tv U τ vs)) ≤ (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
    have heach : ∀ j : Fin (n + 1),
        (1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
            ∑ τ : Fin n → Ω, μ τ *
              ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs),
                tv U τ vs ≤
          (#(Finset.univ.filter fun vs : Fin k → Fin n => ¬ Function.Injective vs) : ℝ) /
            (n : ℝ) ^ k := fun j => by
      have hU : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
          ∑ τ : Fin n → Ω, μ τ *
            ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs),
              tv U τ vs ≤
          (#(Finset.univ.filter fun vs : Fin k → Fin n => ¬ Function.Injective vs) : ℝ) :=
        fun U _ => by
          have hbound : ∀ τ : Fin n → Ω,
              ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => ¬ Function.Injective vs),
                tv U τ vs ≤
              (#(Finset.univ.filter fun vs : Fin k → Fin n => ¬ Function.Injective vs) : ℝ) :=
            fun τ => (Finset.sum_le_sum fun vs _ => htv_le1 U τ vs).trans_eq (by simp)
          exact (Finset.sum_le_sum fun τ _ =>
            mul_le_mul_of_nonneg_left (hbound τ) (hμ.1 τ)).trans_eq
            (by rw [← Finset.sum_mul, hμ.2, one_mul])
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hU).trans_eq (by
        rw [Finset.sum_const, hcard_pc j, nsmul_eq_mul])) (by positivity)).trans_eq ?_
      have hc := (hch_pos j).ne'
      field_simp [hc, hnR.ne']
    exact ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (heach j) (hpJ_nn j)).trans_eq
      (by rw [← Finset.sum_mul, hpJ_sum, one_mul])).trans (card_not_injective_le hn)
  have hinj : (∑ j : Fin (n + 1), pJ j * ((1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
          ∑ τ : Fin n → Ω, μ τ *
            ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
              tv U τ vs)) ≤
      Real.sqrt ((k : ℝ) * ((k : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) * pStar / 4) := by
    let α := Fin (n + 1) × Finset (Fin n) × (Fin n → Ω) × (Fin k → Fin n)
    let w : α → ℝ := fun x =>
      if #x.2.1 = x.1.1 ∧ Function.Injective x.2.2.2 then
        pJ x.1 * (1 / ((Nat.choose n x.1.1 : ℝ) * (n : ℝ) ^ k)) * μ x.2.2.1
      else 0
    let f : α → ℝ := fun x => tv x.2.1 x.2.2.1 x.2.2.2
    have hw_nn : ∀ x : α, 0 ≤ w x := fun x => by
      dsimp only [w]; split_ifs
      · exact mul_nonneg (mul_nonneg (hpJ_nn x.1) (by positivity)) (hμ.1 x.2.2.1)
      · exact le_rfl
    have hcollapse : ∀ g : Finset (Fin n) → (Fin n → Ω) → (Fin k → Fin n) → ℝ,
        ∑ x : α, w x * g x.2.1 x.2.2.1 x.2.2.2 =
          ∑ j : Fin (n + 1), pJ j * ((1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
              ∑ τ : Fin n → Ω, μ τ *
                ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
                  g U τ vs) := fun g => by
      simp only [α, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hU_filt : (Finset.univ : Finset (Fin n)).powersetCard j.1 =
          Finset.univ.filter (fun U : Finset (Fin n) => #U = j.1) := by
        ext U; simp [Finset.mem_powersetCard]
      rw [hU_filt, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : #U = j.1
      · simp only [hU, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun vs _ => ?_
        by_cases hvs : Function.Injective vs
        · simp only [w, hU, hvs, and_self, ↓reduceIte]; ring
        · simp [w, hU, hvs]
      · simp [w, hU]
    have hw_sum : ∑ x : α, w x ≤ 1 := by
      have h1 := hcollapse (fun _ _ _ => (1 : ℝ))
      simp only [mul_one] at h1
      rw [h1]
      refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hpJ_nn j)).trans_eq
        (by rw [← Finset.sum_mul, hpJ_sum, one_mul])
      have hcard_inj : (#(Finset.univ.filter fun vs : Fin k → Fin n => Function.Injective vs) : ℝ) ≤
          (n : ℝ) ^ k := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul, hμ.2, one_mul,
        hcard_pc j]
      rw [← mul_assoc]
      have hc := (hch_pos j).ne'
      have hrew : 1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k) * (Nat.choose n j.1 : ℝ) =
          1 / (n : ℝ) ^ k := by field_simp [hc, hnR.ne']
      rw [hrew, one_div_mul_eq_div, div_le_one (by positivity)]; exact hcard_inj
    have hcs := weighted_sum_le_sqrt_weighted_sum_sq (f := f) hw_nn hw_sum
    have hlhs_eq := hcollapse tv
    rw [← hlhs_eq]
    refine hcs.trans (Real.sqrt_le_sqrt ?_)
    have hsq_le : ∑ x : α, w x * f x ^ 2 ≤
        (1 / 2 : ℝ) * ∑ j : Fin (n + 1), pJ j *
          ∑ t ∈ Finset.range k, (avgUnpinnedEntropy μ j.1 - avgUnpinnedEntropy μ (j.1 + t)) := by
      have hpin : ∑ x : α, w x * f x ^ 2 ≤
          ∑ x : α, w x * ((1 / 2 : ℝ) *
            discreteKL (marginalK (pinnedPMF μ x.2.1 x.2.2.1) x.2.2.2)
              (prodMarginal1 (pinnedPMF μ x.2.1 x.2.2.1) x.2.2.2)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          have h1 := isPMF_marginalK (isSpinPMF_pinnedPMF hμ x.2.1 x.2.2.1) x.2.2.2
          have h2 := isPMF_prodMarginal1 (isSpinPMF_pinnedPMF hμ x.2.1 x.2.2.1) x.2.2.2
          have hp := discrete_pinsker h1.1 h1.2 h2.1 h2.2 (fun _ hpos =>
            marginalK_ac_prodMarginal1 (isSpinPMF_pinnedPMF hμ x.2.1 x.2.2.1) _ hpos)
          dsimp only [f, tv]; linarith) (hw_nn x)
      refine hpin.trans ?_
      rw [hcollapse (fun U τ vs => (1 / 2 : ℝ) *
        discreteKL (marginalK (pinnedPMF μ U τ) vs) (prodMarginal1 (pinnedPMF μ U τ) vs))]
      have hfactor : ∀ j : Fin (n + 1),
          (1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k)) *
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
              ∑ τ : Fin n → Ω, μ τ *
                ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
                  (1 / 2 : ℝ) * discreteKL (marginalK (pinnedPMF μ U τ) vs)
                    (prodMarginal1 (pinnedPMF μ U τ) vs) ≤
          (1 / 2 : ℝ) * ∑ t ∈ Finset.range k,
            (avgUnpinnedEntropy μ j.1 - avgUnpinnedEntropy μ (j.1 + t)) := fun j => by
        have hswap : ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
              ∑ τ : Fin n → Ω, μ τ *
                ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
                  (1 / 2 : ℝ) * discreteKL (marginalK (pinnedPMF μ U τ) vs)
                    (prodMarginal1 (pinnedPMF μ U τ) vs) =
            (1 / 2 : ℝ) * ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
              ∑ vs ∈ Finset.univ.filter (fun vs : Fin k → Fin n => Function.Injective vs),
                ∑ τ : Fin n → Ω, μ τ * discreteKL (marginalK (pinnedPMF μ U τ) vs)
                  (prodMarginal1 (pinnedPMF μ U τ) vs) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun vs _ => Finset.sum_congr rfl fun τ _ => by ring
        rw [hswap]
        have hkl := pinned_kl_sum_fixed_size_le (k := k) (Nat.lt_succ_iff.mp j.isLt) hμ
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hkl (by positivity : (0 : ℝ) ≤ 1 / 2))
          (by positivity : (0 : ℝ) ≤ 1 / ((Nat.choose n j.1 : ℝ) * (n : ℝ) ^ k))
        exact hmul.trans_eq (by
          have hc := (hch_pos j).ne'
          field_simp [hc, hnR.ne'])
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_left (hfactor j) (hpJ_nn j); linarith
    refine hsq_le.trans ?_
    have htel_nn : ∀ j : ℕ, 0 ≤ ∑ t ∈ Finset.range k,
        (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) := fun j =>
      Finset.sum_nonneg fun t _ =>
        sub_nonneg.mpr (avgUnpinnedEntropy_antitone hμ (Nat.le_add_right j t))
    have hp_bound : ∑ j : Fin (n + 1), pJ j *
          ∑ t ∈ Finset.range k, (avgUnpinnedEntropy μ j.1 - avgUnpinnedEntropy μ (j.1 + t)) ≤
        pStar * ∑ j ∈ Finset.range (n + 1),
          ∑ t ∈ Finset.range k, (avgUnpinnedEntropy μ j - avgUnpinnedEntropy μ (j + t)) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpStar j) (htel_nn j.1)
    have hpStar_nn : 0 ≤ pStar :=
      (hpJ_nn ⟨0, Nat.zero_lt_succ n⟩).trans (hpStar ⟨0, Nat.zero_lt_succ n⟩)
    have htel := sum_telescoping_entropy (k := k) hμ
    nlinarith [mul_le_mul_of_nonneg_left htel hpStar_nn]
  linarith

end LemmaE4

/-! ### 2. Uniform-size and Bernoulli-`s` pinning corollaries -/

section LemmaE4Corollaries

/-- **Lemma E.4 (uniform pinning size corollary)**: when `J` is uniform on `{0, …, T - 1}`
(`1 ≤ T ≤ n + 1`), the expected `k`-point factorization TV error is at most
`√(k(k - 1) log |Ω| / (4 T)) + k(k - 1) / (2 n) = O_{k, |Ω|}(T^{-1/2} + n^{-1})`. -/
theorem lemma_E4_finite_pinning_uniform {n k T : ℕ} (hn : 1 ≤ n) (hT1 : 1 ≤ T) (hTn : T ≤ n + 1)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {μ : (Fin n → Ω) → ℝ}
    (hμ : IsSpinPMF μ) :
    (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, expectedSizePinnedKPointTV μ k j ≤
      Real.sqrt ((k : ℝ) * ((k : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) / (4 * (T : ℝ))) +
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  let pJ : Fin (n + 1) → ℝ := fun j => if j.1 < T then 1 / (T : ℝ) else 0
  have hpJ_nn : ∀ j, 0 ≤ pJ j := fun j => by dsimp only [pJ]; split_ifs <;> positivity
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) => j.1 < T).card = T :=
    (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h) fun m hm =>
        ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hTn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩).trans
      (Finset.card_range T)
  have hpJ_sum : ∑ j : Fin (n + 1), pJ j = 1 := by
    simp only [pJ, ← Finset.sum_filter, Finset.sum_const, hfilt, nsmul_eq_mul,
      mul_one_div_cancel hTR.ne']
  have hlhs : ∑ j : Fin (n + 1), pJ j * expectedSizePinnedKPointTV μ k j.1 =
      (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, expectedSizePinnedKPointTV μ k j := by
    simp only [pJ, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_bij (fun j _ => j.1)
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hTn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [← hlhs]
  refine (lemma_E4_finite_pinning hn hμ hpJ_nn hpJ_sum (pStar := 1 / (T : ℝ))
    (fun j => by dsimp only [pJ]; split_ifs <;> [exact le_rfl; positivity])).trans_eq ?_
  congr 2; field_simp [hTR.ne']

/-- Binomial point mass `Pr[Bin(n, s) = j] = C(n, j) s^j (1 - s)^{n - j}`. -/
@[expose] def binomPMF (n : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * s ^ j * (1 - s) ^ (n - j)

/-- Probability `s^{|U|} (1 - s)^{n - |U|}` of a subset `U ⊆ Fin n` under Bernoulli-`s` sampling. -/
@[expose] def bernoulliSubsetProb {n : ℕ} (s : ℝ) (U : Finset (Fin n)) : ℝ :=
  s ^ #U * (1 - s) ^ (n - #U)

/-- Expected `k`-point factorization TV error under a Bernoulli-`s` random pinning subset `U`. -/
@[expose] noncomputable def expectedBernoulliPinnedKPointTV {n : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (μ : (Fin n → Ω) → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ U : Finset (Fin n), bernoulliSubsetProb s U * expectedPinnedKPointTV μ k U

private lemma sum_binomPMF (n : ℕ) (s : ℝ) : ∑ j ∈ Finset.range (n + 1), binomPMF n s j = 1 := by
  have h := add_pow s (1 - s) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by dsimp only [binomPMF]; ring

/-- Elementary bound on the maximum point probability of `Bin(n, s)`: for all `n ≥ 1`,
`0 < s < 1`, and `0 ≤ j ≤ n`, `Pr[Bin(n, s) = j] ≤ 3 / √(n s (1 - s))`. -/
theorem binomial_max_pmf_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {j : ℕ} (hj : j ≤ n) :
    binomPMF n s j ≤ 3 / Real.sqrt ((n : ℝ) * s * (1 - s)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hp_nn : ∀ r : ℕ, 0 ≤ binomPMF n s r := fun r => by dsimp only [binomPMF]; positivity
  have hp_le1 : ∀ r ≤ n, binomPMF n s r ≤ 1 := fun r hr =>
    (sum_binomPMF n s) ▸ Finset.single_le_sum (fun i _ => hp_nn i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  set v : ℝ := (n : ℝ) * s * (1 - s)
  have hv_pos : 0 < v := by positivity
  by_cases hv4 : v < 4
  · have hsq : Real.sqrt v ≤ 2 := hsqrt4 ▸ Real.sqrt_le_sqrt hv4.le
    refine (hp_le1 j hj).trans ?_
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hv_pos)]; linarith
  · push Not at hv4
    have hstep : ∀ r < n, ((r : ℝ) + 1) * (1 - s) * binomPMF n s (r + 1) =
        ((n - r : ℕ) : ℝ) * s * binomPMF n s r := fun r hr => by
      have hch : (r + 1) * Nat.choose n (r + 1) = (n - r) * Nat.choose n r := by
        linarith [Nat.choose_succ_right_eq n r]
      have hchR : ((r : ℝ) + 1) * (Nat.choose n (r + 1) : ℝ) =
          ((n - r : ℕ) : ℝ) * (Nat.choose n r : ℝ) := by exact_mod_cast hch
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      dsimp only [binomPMF]
      rw [pow_succ s r,
        show (1 - s) ^ (n - r) = (1 - s) ^ (n - (r + 1)) * (1 - s) by rw [← pow_succ, hsub]]
      linear_combination (s ^ r * (1 - s) ^ (n - (r + 1)) * s * (1 - s)) * hchR
    set m : ℕ := Nat.floor (((n : ℝ) + 1) * s)
    have hm_le_real : (m : ℝ) ≤ ((n : ℝ) + 1) * s := Nat.floor_le (by positivity)
    have hm_gt_real : ((n : ℝ) + 1) * s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le_n : m ≤ n := by
      have hlt : (m : ℝ) < (n : ℝ) + 1 := hm_le_real.trans_lt (by nlinarith)
      have : m < n + 1 := by exact_mod_cast hlt
      omega
    have hmode_left : ∀ r ≤ m, binomPMF n s r ≤ binomPMF n s m := fun r hr => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
      induction d generalizing r with
      | zero => simp [hd]
      | succ d ih =>
        have hr_lt : r < n := by omega
        have hle1 : binomPMF n s r ≤ binomPMF n s (r + 1) := by
          have hr1 : (r : ℝ) + 1 ≤ ((n : ℝ) + 1) * s :=
            (show (r : ℝ) + 1 ≤ (m : ℝ) by exact_mod_cast (show r + 1 ≤ m by omega)).trans
              hm_le_real
          have hcoef : ((r : ℝ) + 1) * (1 - s) ≤ ((n - r : ℕ) : ℝ) * s := by
            rw [Nat.cast_sub hr_lt.le]; linarith
          have heq := hstep r hr_lt
          have hpos : 0 < ((r : ℝ) + 1) * (1 - s) := by positivity
          nlinarith [hp_nn r]
        exact hle1.trans (ih (r + 1) (by omega) (by omega))
    have hmode_right : ∀ r, m ≤ r → r ≤ n → binomPMF n s r ≤ binomPMF n s m := fun r hmr hrn => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmr
      clear hmr
      induction d with
      | zero => simp
      | succ d ih =>
        have hr_lt : m + d < n := by omega
        have hle1 : binomPMF n s (m + d + 1) ≤ binomPMF n s (m + d) := by
          have hgt : ((n : ℝ) + 1) * s < ((m + d : ℕ) : ℝ) + 1 :=
            hm_gt_real.trans_le (by exact_mod_cast (show m + 1 ≤ m + d + 1 by omega))
          have hcoef : ((n - (m + d) : ℕ) : ℝ) * s ≤ (((m + d : ℕ) : ℝ) + 1) * (1 - s) := by
            rw [Nat.cast_sub hr_lt.le]; linarith
          have heq := hstep (m + d) hr_lt
          have hpos : 0 < (((m + d : ℕ) : ℝ) + 1) * (1 - s) := by positivity
          nlinarith [hp_nn (m + d)]
        exact hle1.trans (ih (by omega))
    have hpm : binomPMF n s j ≤ binomPMF n s m := by
      rcases le_total j m with hjm | hmj
      · exact hmode_left j hjm
      · exact hmode_right j hmj hj
    set L : ℕ := Nat.floor (Real.sqrt v / 2)
    have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt v := hsqrt4 ▸ Real.sqrt_le_sqrt hv4
    have hL1 : 1 ≤ L := Nat.le_floor (by linarith)
    have hL_le : (L : ℝ) ≤ Real.sqrt v / 2 := Nat.floor_le (by positivity)
    have hL_gt : Real.sqrt v / 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmL_le : m + L ≤ n := by
      have hsq_le : Real.sqrt v / 2 ≤ v / 4 := by
        have h1 : 2 * Real.sqrt v ≤ Real.sqrt v * Real.sqrt v :=
          mul_le_mul_of_nonneg_right hsq_ge2 (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hv_pos.le] at h1; linarith
      have hns : v < (n : ℝ) * (1 - s) := by
        have : (n : ℝ) * s * (1 - s) < (n : ℝ) * 1 * (1 - s) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs1 hnR) h1s
        linarith
      have hlt : (m : ℝ) + (L : ℝ) < (n : ℝ) := by linarith
      have : m + L < n := by exact_mod_cast hlt
      omega
    have hlower : ∀ t ≤ L, (1 - (t : ℝ) * ((t : ℝ) + 1) / (2 * v)) * binomPMF n s m ≤
        binomPMF n s (m + t) := fun t ht => by
      induction t with
      | zero => simp
      | succ t ih =>
        have hmt : m + t < n := by omega
        have heq := hstep (m + t) hmt
        have hden : v ≤ (((m + t : ℕ) : ℝ) + 1) * (1 - s) := by
          have h1 : (n : ℝ) * s ≤ ((m + t : ℕ) : ℝ) + 1 := by push_cast; linarith
          have := mul_le_mul_of_nonneg_right h1 h1s.le
          dsimp only [v]; linarith
        have hnum : (((m + t : ℕ) : ℝ) + 1) * (1 - s) - ((t : ℝ) + 1) ≤
            ((n - (m + t) : ℕ) : ℝ) * s := by
          rw [Nat.cast_sub hmt.le]; push_cast; linarith
        have hratio : (1 - ((t : ℝ) + 1) / v) * binomPMF n s (m + t) ≤
            binomPMF n s (m + t + 1) := by
          have hdiv : ((t : ℝ) + 1) / ((((m + t : ℕ) : ℝ) + 1) * (1 - s)) ≤ ((t : ℝ) + 1) / v :=
            div_le_div_of_nonneg_left (by positivity) hv_pos hden
          have hpos_d : 0 < (((m + t : ℕ) : ℝ) + 1) * (1 - s) := by positivity
          have h1 : (1 - ((t : ℝ) + 1) / ((((m + t : ℕ) : ℝ) + 1) * (1 - s))) *
              binomPMF n s (m + t) ≤ binomPMF n s (m + t + 1) := by
            have hmul : ((((m + t : ℕ) : ℝ) + 1) * (1 - s) - ((t : ℝ) + 1)) * binomPMF n s (m + t) ≤
                (((m + t : ℕ) : ℝ) + 1) * (1 - s) * binomPMF n s (m + t + 1) := by
              rw [heq]; exact mul_le_mul_of_nonneg_right hnum (hp_nn _)
            rw [sub_mul, one_mul, div_mul_eq_mul_div, ← sub_nonneg]
            have hrew : binomPMF n s (m + t + 1) -
                (binomPMF n s (m + t) - ((t : ℝ) + 1) * binomPMF n s (m + t) /
                  ((((m + t : ℕ) : ℝ) + 1) * (1 - s))) =
                ((((m + t : ℕ) : ℝ) + 1) * (1 - s) * binomPMF n s (m + t + 1) -
                  ((((m + t : ℕ) : ℝ) + 1) * (1 - s) - ((t : ℝ) + 1)) * binomPMF n s (m + t)) /
                  ((((m + t : ℕ) : ℝ) + 1) * (1 - s)) := by field_simp [hpos_d.ne']
            rw [hrew]; exact div_nonneg (by linarith) hpos_d.le
          exact (mul_le_mul_of_nonneg_right (by linarith) (hp_nn _)).trans h1
        have h1_nn : 0 ≤ 1 - ((t : ℝ) + 1) / v := by
          have htL : (t : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast ht
          have h1 : (t : ℝ) + 1 ≤ v / 4 := htL.trans (hL_le.trans (by
            have h2 := mul_le_mul_of_nonneg_right hsq_ge2 (Real.sqrt_nonneg v)
            rw [Real.mul_self_sqrt hv_pos.le] at h2; linarith))
          rw [sub_nonneg, div_le_one hv_pos]; linarith
        have hprod := (mul_le_mul_of_nonneg_left (ih (by omega)) h1_nn).trans hratio
        have hpoly : 1 - (((t : ℝ) + 1) * ((t : ℝ) + 1 + 1) / (2 * v)) ≤
            (1 - ((t : ℝ) + 1) / v) * (1 - (t : ℝ) * ((t : ℝ) + 1) / (2 * v)) := by
          have hdiff : (1 - ((t : ℝ) + 1) / v) * (1 - (t : ℝ) * ((t : ℝ) + 1) / (2 * v)) -
              (1 - (((t : ℝ) + 1) * ((t : ℝ) + 1 + 1) / (2 * v))) =
              (t : ℝ) * ((t : ℝ) + 1) ^ 2 / (2 * v ^ 2) := by field_simp [hv_pos.ne']; ring
          have hnn : 0 ≤ (t : ℝ) * ((t : ℝ) + 1) ^ 2 / (2 * v ^ 2) := by positivity
          linarith
        rw [Nat.cast_add, Nat.cast_one]
        refine (mul_le_mul_of_nonneg_right hpoly (hp_nn m)).trans ?_
        rw [mul_assoc, ← Nat.add_assoc]; exact hprod
    have h34 : ∀ t ∈ Finset.range (L + 1), (3 / 4 : ℝ) * binomPMF n s m ≤ binomPMF n s (m + t) := by
      intro t ht
      have htL : t ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hquad : (t : ℝ) * ((t : ℝ) + 1) ≤ v / 2 := by
        have htR : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast htL
        have hL2 : (L : ℝ) + 1 ≤ Real.sqrt v := by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          linarith
        calc (t : ℝ) * ((t : ℝ) + 1) ≤ (L : ℝ) * ((L : ℝ) + 1) :=
              mul_le_mul htR (by linarith) (by positivity) (by positivity)
          _ ≤ (Real.sqrt v / 2) * Real.sqrt v :=
              mul_le_mul hL_le hL2 (by positivity) (by positivity)
          _ = v / 2 := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hv_pos.le]
      have hfrac : (t : ℝ) * ((t : ℝ) + 1) / (2 * v) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * v)]; linarith
      exact (mul_le_mul_of_nonneg_right (by linarith) (hp_nn m)).trans (hlower t htL)
    have hsum_le1 : ∑ t ∈ Finset.range (L + 1), binomPMF n s (m + t) ≤ 1 := by
      rw [← sum_binomPMF n s]
      have hinj : Set.InjOn (fun t : ℕ => m + t) (Finset.range (L + 1) : Set ℕ) :=
        fun _ _ _ _ h => Nat.add_left_cancel h
      rw [← Finset.sum_image (f := binomPMF n s) (g := fun t => m + t)
        (fun a ha b hb h => hinj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)) fun r _ _ => hp_nn r
    have hlb : ((L : ℝ) + 1) * ((3 / 4 : ℝ) * binomPMF n s m) ≤ 1 :=
      ((by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] :
        ((L : ℝ) + 1) * ((3 / 4 : ℝ) * binomPMF n s m) =
        ∑ _t ∈ Finset.range (L + 1), (3 / 4 : ℝ) * binomPMF n s m) ▸
        Finset.sum_le_sum h34).trans hsum_le1
    have hpm_le : binomPMF n s m ≤ 3 / Real.sqrt v := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hv_pos)]
      have h1 : Real.sqrt v / 2 * ((3 / 4 : ℝ) * binomPMF n s m) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hL_gt.le (mul_nonneg (by positivity) (hp_nn m))).trans hlb
      linarith
    exact hpm.trans hpm_le

/-- **Lemma E.4 (Bernoulli-`s` subset corollary)**: when `U ⊆ Fin n` includes each vertex
independently with probability `s ∈ (0, 1)`, the expected `k`-point factorization TV error is
bounded by `√(3 k(k - 1) log |Ω| / (4 √(n s (1 - s)))) + k(k - 1) / (2 n)`, which is
`O_{k, |Ω|, s}(n^{-1/4})`. -/
theorem lemma_E4_finite_pinning_bernoulli {n k : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) :
    expectedBernoulliPinnedKPointTV μ k s ≤
      Real.sqrt (3 * (k : ℝ) * ((k : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) /
          (4 * Real.sqrt ((n : ℝ) * s * (1 - s)))) +
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) * s * (1 - s)) :=
    Real.sqrt_pos.mpr (by positivity)
  let pJ : Fin (n + 1) → ℝ := fun j => binomPMF n s j.1
  have hpJ_nn : ∀ j : Fin (n + 1), 0 ≤ pJ j := fun j => by dsimp only [pJ, binomPMF]; positivity
  have hpJ_sum : ∑ j : Fin (n + 1), pJ j = 1 := by
    rw [Fin.sum_univ_eq_sum_range (binomPMF n s)]; exact sum_binomPMF n s
  have hlhs : expectedBernoulliPinnedKPointTV μ k s =
      ∑ j : Fin (n + 1), pJ j * expectedSizePinnedKPointTV μ k j.1 := by
    rw [expectedBernoulliPinnedKPointTV,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun U : Finset (Fin n) => (⟨#U, Nat.lt_succ_of_le ((Finset.card_le_univ U).trans_eq
          (Fintype.card_fin n))⟩ : Fin (n + 1))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt : Finset.univ.filter (fun U : Finset (Fin n) =>
        (⟨#U, Nat.lt_succ_of_le ((Finset.card_le_univ U).trans_eq (Fintype.card_fin n))⟩ :
          Fin (n + 1)) = j) = (Finset.univ : Finset (Fin n)).powersetCard j.1 := by
      ext U; simp [Finset.mem_powersetCard, Fin.ext_iff]
    rw [hfilt, expectedSizePinnedKPointTV, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    have hch : (0 : ℝ) < (Nat.choose n j.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))
    have hconst : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j.1,
        bernoulliSubsetProb s U * expectedPinnedKPointTV μ k U =
          (s ^ j.1 * (1 - s) ^ (n - j.1)) * expectedPinnedKPointTV μ k U := fun U hU => by
      simp [bernoulliSubsetProb, (Finset.mem_powersetCard.mp hU).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
    dsimp only [pJ, binomPMF]; field_simp [hch.ne']
  rw [hlhs]
  refine (lemma_E4_finite_pinning hn hμ hpJ_nn hpJ_sum
    (pStar := 3 / Real.sqrt ((n : ℝ) * s * (1 - s)))
    (fun j => binomial_max_pmf_le hn hs0 hs1 (Nat.lt_succ_iff.mp j.isLt))).trans_eq ?_
  congr 2; field_simp [hsq_pos.ne']

end LemmaE4Corollaries

end Papers.arxiv_2610_40510
