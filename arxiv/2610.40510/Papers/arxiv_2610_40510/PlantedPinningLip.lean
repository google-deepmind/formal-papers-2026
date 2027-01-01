module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningCond

/-!
# Profile-Mean Lipschitz Comparison on Partial-Pairing Profiles (Appendix E.1, Eq. 47)

Formalization of the conditional-mean Lipschitz comparison step of
**Lemma E.1 (`lem:profile-concentration`)** in Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

- `profile_condMean_lip` (Eq. 47): `|m_n(p) - m_n(p')| ≤ (2d + 2) L n ‖p - p'‖₁` across any two
  realizable integer profiles `p, p'` (possibly with different edge counts), via uniform bijection
  coupling on canonical factor slots.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Profile-mean Lipschitz comparison (Eq. 47) -/

section ProfileMeanLipschitz

private instance instDecidableEqFactorSlot {Ω : Type*} [DecidableEq Ω] {S : ℕ} :
    DecidableEq (FactorSlot Ω S) :=
  let _ : DecidableEq (Ω × Ω × Fin S × Bool) := inferInstance
  inferInstance

private lemma card_fin_sdiff_add (S m m' : ℕ) (hm : m ≤ S) (hm' : m' ≤ S) :
    #(Finset.univ.filter fun k : Fin S => k.1 < m ∧ ¬ k.1 < m') +
        #(Finset.univ.filter fun k : Fin S => k.1 < m' ∧ ¬ k.1 < m) =
      Int.natAbs ((m : ℤ) - (m' : ℤ)) := by
  have hcard : ∀ r ≤ S, #(Finset.univ.filter fun k : Fin S => k.1 < r) = r := fun r hr => by
    refine (Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      fun y _ => ⟨⟨y.1, lt_of_lt_of_le y.2 hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩).trans (by simp)
  let A := Finset.univ.filter fun k : Fin S => k.1 < m
  let B := Finset.univ.filter fun k : Fin S => k.1 < m'
  have hAB : A \ B = Finset.univ.filter fun k : Fin S => k.1 < m ∧ ¬ k.1 < m' := by
    ext k; simp [A, B]
  have hBA : B \ A = Finset.univ.filter fun k : Fin S => k.1 < m' ∧ ¬ k.1 < m := by
    ext k; simp [A, B]
  have hI : A ∩ B = Finset.univ.filter fun k : Fin S => k.1 < min m m' := by
    ext k; simp [A, B, lt_min_iff]
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  rw [hAB, hI, hcard m hm, hcard (min m m') (le_trans (min_le_left _ _) hm)] at h1
  rw [hBA, hI, hcard m' hm', hcard (min m m') (le_trans (min_le_left _ _) hm)] at h2
  omega

private lemma card_factorSlots_sdiff_add {d n S : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {g g' : RegPairing d n} (hg : IsPartialPairing g) (hg' : IsPartialPairing g')
    (τ τ' : Fin n → Ω) (hS : d * n < S) :
    #(factorSlots S (intProfileOf g τ) \ factorSlots S (intProfileOf g' τ')) +
        #(factorSlots S (intProfileOf g' τ') \ factorSlots S (intProfileOf g τ)) =
      (∑ a : Ω, ∑ b : Ω, Int.natAbs (((intProfileOf g τ).eCount a b : ℤ) -
        ((intProfileOf g' τ').eCount a b : ℤ))) +
      ∑ a : Ω, Int.natAbs (((intProfileOf g τ).uCount a : ℤ) -
        ((intProfileOf g' τ').uCount a : ℤ)) := by
  classical
  set p := intProfileOf g τ; set p' := intProfileOf g' τ'
  set X := factorSlots S p; set Y := factorSlots S p'
  let ord : Ω → ℕ := fun a => (Fintype.equivFin Ω a).1
  have hord_inj : Function.Injective ord := fun a b h =>
    (Fintype.equivFin Ω).injective (Fin.ext h)
  have hle_S : ∀ t : Finset (RegHalfEdge d n), #t ≤ S := fun t =>
    ((Finset.card_le_univ t).trans_eq (by simp [RegHalfEdge, mul_comm])).trans hS.le
  have hsum_lhs : #(X \ Y) + #(Y \ X) =
      ∑ s : FactorSlot Ω S, ((if s ∈ X ∧ s ∉ Y then 1 else 0) +
        (if s ∈ Y ∧ s ∉ X then 1 else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    congr 1 <;> [congr 1; congr 1] <;> (ext s; simp only [Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and])
  rw [hsum_lhs, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Ω, ∑ y : Ω × Fin S × Bool,
          ((if Sum.inl (a, y) ∈ X ∧ Sum.inl (a, y) ∉ Y then 1 else 0) +
            (if Sum.inl (a, y) ∈ Y ∧ Sum.inl (a, y) ∉ X then 1 else 0)) =
        ∑ b : Ω, if ord a < ord b then
            2 * Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ))
          else if a = b then
            Int.natAbs ((p.eCount a a : ℤ) - (p'.eCount a a : ℤ))
          else 0 := fun a => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      have hbit : ∀ k : Fin S,
          ∑ bit : Bool, ((if Sum.inl (a, b, k, bit) ∈ X ∧ Sum.inl (a, b, k, bit) ∉ Y then 1 else 0)
            + (if Sum.inl (a, b, k, bit) ∈ Y ∧ Sum.inl (a, b, k, bit) ∉ X then 1 else 0)) =
          2 * ((if Sum.inl (a, b, k, false) ∈ X ∧ Sum.inl (a, b, k, false) ∉ Y then 1 else 0) +
            (if Sum.inl (a, b, k, false) ∈ Y ∧ Sum.inl (a, b, k, false) ∉ X then 1 else 0)) := by
        intro k
        have hX : (Sum.inl (a, b, k, true) ∈ X) ↔ (Sum.inl (a, b, k, false) ∈ X) := by
          simp [X, factorSlots]
        have hY : (Sum.inl (a, b, k, true) ∈ Y) ↔ (Sum.inl (a, b, k, false) ∈ Y) := by
          simp [Y, factorSlots]
        rw [Fintype.sum_bool]; simp only [hX, hY]; ring
      simp_rw [hbit, ← Finset.mul_sum]
      by_cases hlt : ord a < ord b
      · have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hlt
        have hmem : ∀ (q : IntProfile Ω) (k : Fin S),
            Sum.inl (a, b, k, false) ∈ factorSlots S q ↔ k.1 < q.eCount a b := fun q k => by
          simp only [factorSlots, Finset.mem_filter, Finset.mem_univ, true_and, hne, false_and,
            or_false]
          exact and_iff_right hlt
        simp only [hlt, ↓reduceIte, X, Y, hmem]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [card_fin_sdiff_add S (p.eCount a b) (p'.eCount a b) (hle_S _) (hle_S _)]
      · by_cases hab : a = b
        · subst hab
          have hmem : ∀ (q : IntProfile Ω) (k : Fin S),
              Sum.inl (a, a, k, false) ∈ factorSlots S q ↔ k.1 < q.eCount a a / 2 := fun q k => by
            simp [factorSlots]
          simp only [hlt, ↓reduceIte, X, Y, hmem]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_boole, Nat.cast_id]
          rw [card_fin_sdiff_add S (p.eCount a a / 2) (p'.eCount a a / 2)
            ((Nat.div_le_self _ _).trans (hle_S _)) ((Nat.div_le_self _ _).trans (hle_S _))]
          rcases intProfileOf_eCount_diag_even hg τ a with ⟨m₁, hm₁⟩
          rcases intProfileOf_eCount_diag_even hg' τ' a with ⟨m₂, hm₂⟩
          have h1 : p.eCount a a = m₁ + m₁ := hm₁
          have h2 : p'.eCount a a = m₂ + m₂ := hm₂
          omega
        · have hmem : ∀ (q : IntProfile Ω) (k : Fin S),
              Sum.inl (a, b, k, false) ∉ factorSlots S q := fun q k h => by
            simp only [factorSlots, Finset.mem_filter, Finset.mem_univ, true_and, hab, false_and,
              or_false] at h
            exact hlt h.1
          simp [hlt, hab, X, Y, hmem]
    simp_rw [hinner]
    let D (a b : Ω) : ℕ := Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ))
    have hDsym : ∀ a b, D a b = D b a := fun a b => by
      simp only [D, p, p', intProfileOf_eCount_symm hg τ a b, intProfileOf_eCount_symm hg' τ' a b]
    have hlt_eq : (∑ a : Ω, ∑ b : Ω, if ord a < ord b then D a b else 0) =
        ∑ a : Ω, ∑ b : Ω, if ord b < ord a then D a b else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hDsym a b]
    have hsplit : ∀ a b : Ω, D a b =
        (if ord a < ord b then D a b else 0) + (if ord b < ord a then D a b else 0) +
          (if a = b then D a a else 0) := fun a b => by
      by_cases h1 : ord a < ord b
      · have h2 : ¬ ord b < ord a := not_lt.mpr h1.le
        have h3 : a ≠ b := fun h => by subst h; exact lt_irrefl _ h1
        simp [h1, h2, h3]
      · by_cases h2 : ord b < ord a
        · have h3 : a ≠ b := fun h => by subst h; exact lt_irrefl _ h2
          simp [h1, h2, h3]
        · have h3 : a = b := hord_inj (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
          subst h3; simp
    have hRHS : (∑ a : Ω, ∑ b : Ω, D a b) =
        (∑ a : Ω, ∑ b : Ω, if ord a < ord b then D a b else 0) +
        (∑ a : Ω, ∑ b : Ω, if ord b < ord a then D a b else 0) +
        (∑ a : Ω, ∑ b : Ω, if a = b then D a a else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b
    have hLHS : (∑ a : Ω, ∑ b : Ω, if ord a < ord b then 2 * D a b
          else if a = b then D a a else 0) =
        2 * (∑ a : Ω, ∑ b : Ω, if ord a < ord b then D a b else 0) +
        (∑ a : Ω, ∑ b : Ω, if a = b then D a a else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : ord a < ord b
      · have h3 : a ≠ b := fun h => by subst h; exact lt_irrefl _ h1
        simp [h1, h3]
      · by_cases h3 : a = b <;> simp [h1, h3]
    change (∑ a : Ω, ∑ b : Ω, if ord a < ord b then 2 * D a b
        else if a = b then D a a else 0) = ∑ a : Ω, ∑ b : Ω, D a b
    rw [hLHS, hRHS, ← hlt_eq]; omega
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmem : ∀ (q : IntProfile Ω) (k : Fin S),
        Sum.inr (a, k) ∈ factorSlots S q ↔ k.1 < q.uCount a := fun q k => by
      simp [factorSlots]
    simp only [X, Y, hmem]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_boole, Nat.cast_id]
    exact card_fin_sdiff_add S (p.uCount a) (p'.uCount a) (hle_S _) (hle_S _)

private def compatEquivs {U V : Type*} [DecidableEq U] [DecidableEq V]
    (A : Finset U) (B : Finset V) (π : U ≃ V) : Finset (A ≃ B) :=
  Finset.univ.filter fun f : A ≃ B => ∀ x : A, π x.1 ∈ B → (f x).1 = π x.1

private lemma compatEquivs_nonempty {U V : Type*}
    [DecidableEq U] [DecidableEq V] {A : Finset U} {B : Finset V}
    (hAB : #A = #B) (π : U ≃ V) : (compatEquivs A B π).Nonempty := by
  let G := A.filter fun x => π x ∈ B
  let H := G.image π
  have hGA : G ⊆ A := Finset.filter_subset _ _
  have hHB : H ⊆ B := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
  have hHG : #H = #G := Finset.card_image_of_injective G π.injective
  have hcard : Fintype.card {x : U // x ∈ A \ G} = Fintype.card {y : V // y ∈ B \ H} := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset hGA, Finset.card_sdiff_of_subset hHB,
      hAB, hHG]
  let eR : {x : U // x ∈ A \ G} ≃ {y : V // y ∈ B \ H} := Fintype.equivOfCardEq hcard
  have hmemH : ∀ y : B, π.symm y.1 ∈ A ↔ y.1 ∈ H := fun y => by
    simp only [H, G, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun h => ⟨π.symm y.1, ⟨h, by simp [y.2]⟩, by simp⟩,
      fun ⟨x, ⟨hx, _⟩, hxy⟩ => by rwa [← hxy, π.symm_apply_apply]⟩
  let f : A ≃ B :=
    { toFun := fun x =>
        if hx : π x.1 ∈ B then ⟨π x.1, hx⟩
        else
          have hxs : x.1 ∈ A \ G := Finset.mem_sdiff.mpr ⟨x.2, by simp [G, hx]⟩
          ⟨(eR ⟨x.1, hxs⟩).1, (Finset.mem_sdiff.mp (eR ⟨x.1, hxs⟩).2).1⟩
      invFun := fun y =>
        if hy : π.symm y.1 ∈ A then ⟨π.symm y.1, hy⟩
        else
          have hys : y.1 ∈ B \ H := Finset.mem_sdiff.mpr ⟨y.2, by rwa [← hmemH y]⟩
          ⟨(eR.symm ⟨y.1, hys⟩).1, (Finset.mem_sdiff.mp (eR.symm ⟨y.1, hys⟩).2).1⟩
      left_inv := fun x => by
        by_cases hx : π x.1 ∈ B
        · simp [hx, x.2]
        · have hxs : x.1 ∈ A \ G := Finset.mem_sdiff.mpr ⟨x.2, by simp [G, hx]⟩
          have hyH : (eR ⟨x.1, hxs⟩).1 ∉ H := (Finset.mem_sdiff.mp (eR ⟨x.1, hxs⟩).2).2
          have hyA : π.symm (eR ⟨x.1, hxs⟩).1 ∉ A := by
            have := hmemH ⟨(eR ⟨x.1, hxs⟩).1, (Finset.mem_sdiff.mp (eR ⟨x.1, hxs⟩).2).1⟩
            exact mt this.mp hyH
          ext; simp [hx, hyA]
      right_inv := fun y => by
        by_cases hy : π.symm y.1 ∈ A
        · simp [hy, y.2]
        · have hys : y.1 ∈ B \ H := Finset.mem_sdiff.mpr ⟨y.2, by rwa [← hmemH y]⟩
          have hxG : (eR.symm ⟨y.1, hys⟩).1 ∉ G := (Finset.mem_sdiff.mp (eR.symm ⟨y.1, hys⟩).2).2
          have hxB : π (eR.symm ⟨y.1, hys⟩).1 ∉ B := fun h =>
            hxG (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (eR.symm ⟨y.1, hys⟩).2).1, h⟩)
          ext; simp [hy, hxB] }
  exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [f, hx]⟩⟩

private noncomputable def extractKernel {U V : Type*}
    [DecidableEq U] [DecidableEq V] (A : Finset U) (B : Finset V) (π : U ≃ V) (f : A ≃ B) : ℝ :=
  if f ∈ compatEquivs A B π then (#(compatEquivs A B π) : ℝ)⁻¹ else 0

private lemma extractKernel_nonneg {U V : Type*}
    [DecidableEq U] [DecidableEq V] (A : Finset U) (B : Finset V) (π : U ≃ V) (f : A ≃ B) :
    0 ≤ extractKernel A B π f := by
  unfold extractKernel; split_ifs <;> positivity

private lemma sum_extractKernel_eq_one {U V : Type*}
    [DecidableEq U] [DecidableEq V] {A : Finset U} {B : Finset V} (hAB : #A = #B) (π : U ≃ V) :
    ∑ f : A ≃ B, extractKernel A B π f = 1 := by
  have hne : (#(compatEquivs A B π) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (compatEquivs_nonempty hAB π)).ne'
  simp only [extractKernel, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hne

private lemma avg_extractKernel_eq_inv_card {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {A : Finset U} {B : Finset V} (hAB : #A = #B)
    (hne : Nonempty (U ≃ V)) (f : A ≃ B) :
    (Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V, extractKernel A B π f =
      (Fintype.card (A ≃ B) : ℝ)⁻¹ := by
  have hconst : ∀ f₁ f₂ : A ≃ B,
      ∑ π : U ≃ V, extractKernel A B π f₁ = ∑ π : U ≃ V, extractKernel A B π f₂ := by
    intro f₁ f₂
    let σB : Equiv.Perm B := f₁.symm.trans f₂
    let σV : Equiv.Perm V :=
      { toFun := fun v => if hv : v ∈ B then (σB ⟨v, hv⟩).1 else v
        invFun := fun v => if hv : v ∈ B then (σB.symm ⟨v, hv⟩).1 else v
        left_inv := fun v => by
          by_cases hv : v ∈ B
          · simp [hv, (σB ⟨v, hv⟩).2]
          · simp [hv]
        right_inv := fun v => by
          by_cases hv : v ∈ B
          · simp [hv, (σB.symm ⟨v, hv⟩).2]
          · simp [hv] }
    have hσV_mem : ∀ v : V, σV v ∈ B ↔ v ∈ B := fun v => by
      by_cases hv : v ∈ B
      · simp [σV, hv, (σB ⟨v, hv⟩).2]
      · simp [σV, hv]
    have hcompat : ∀ (π : U ≃ V) (g : A ≃ B),
        g.trans σB ∈ compatEquivs A B (π.trans σV) ↔ g ∈ compatEquivs A B π := fun π g => by
      simp only [compatEquivs, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
        hσV_mem]
      refine forall_congr' fun x => forall_congr' fun hx => ?_
      simp only [σV, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      exact ⟨fun h => congrArg Subtype.val (σB.injective (Subtype.ext h)),
        fun h => congrArg (fun z : B => (σB z).1) (Subtype.ext h)⟩
    have hker : ∀ π : U ≃ V, extractKernel A B (π.trans σV) f₂ = extractKernel A B π f₁ := by
      intro π
      have hf2 : f₁.trans σB = f₂ := Equiv.ext fun x => by simp [σB]
      have hcard : #(compatEquivs A B (π.trans σV)) = #(compatEquivs A B π) :=
        (Finset.card_bij (fun g _ => g.trans σB)
          (fun g hg => (hcompat π g).mpr hg)
          (fun g₁ _ g₂ _ h => Equiv.ext fun x => σB.injective (Equiv.congr_fun h x))
          (fun g hg => ⟨g.trans σB.symm, (hcompat π _).mp (by simpa [Equiv.trans_assoc] using hg),
            by ext x; simp⟩)).symm
      have hmem : f₂ ∈ compatEquivs A B (π.trans σV) ↔ f₁ ∈ compatEquivs A B π := by
        rw [← hf2]; exact hcompat π f₁
      simp only [extractKernel, hmem, hcard]
    let eU : (U ≃ V) ≃ (U ≃ V) := Equiv.equivCongr (Equiv.refl U) σV
    rw [← Equiv.sum_comp eU (fun π => extractKernel A B π f₂)]
    exact Finset.sum_congr rfl fun π _ => (hker π).symm
  have hUV : (Fintype.card (U ≃ V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne'
  have htot : ∑ g : A ≃ B,
      (Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V, extractKernel A B π g = 1 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_extractKernel_eq_one hAB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ hUV
  have hmul : (Fintype.card (A ≃ B) : ℝ) *
      ((Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V, extractKernel A B π f) = 1 := by
    rw [← htot, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun g _ => by rw [hconst f g]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Uniform coupling between `A ≃ B` and `A' ≃ B'` agreeing on all `x ∈ A ∩ A'` outside at most
`#(A' \ A) + #(B \ B') + #(B' \ B)` positions. -/
private lemma exists_uniform_equiv_coupling {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A A' : Finset α) (B B' : Finset β) (hAB : #A = #B) (hA'B' : #A' = #B') :
    ∃ μ : (A ≃ B) × (A' ≃ B') → ℝ,
      (∀ p, 0 ≤ μ p) ∧
      (∀ f : A ≃ B, ∑ f' : A' ≃ B', μ (f, f') = (Fintype.card (A ≃ B) : ℝ)⁻¹) ∧
      (∀ f' : A' ≃ B', ∑ f : A ≃ B, μ (f, f') = (Fintype.card (A' ≃ B') : ℝ)⁻¹) ∧
      ∀ f f', 0 < μ (f, f') →
        #(Finset.univ.filter fun x : {x : α // x ∈ A ∩ A'} =>
          (f ⟨x.1, (Finset.mem_inter.mp x.2).1⟩).1 ≠
            (f' ⟨x.1, (Finset.mem_inter.mp x.2).2⟩).1) ≤
          #(A' \ A) + #(B \ B') + #(B' \ B) := by
  let N := max (#(A ∪ A')) (#(B ∪ B'))
  let U := {x : α // x ∈ A ∪ A'} ⊕ Fin (N - #(A ∪ A'))
  let V := {y : β // y ∈ B ∪ B'} ⊕ Fin (N - #(B ∪ B'))
  have hUV_card : Fintype.card U = Fintype.card V := by
    simp only [U, V, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have h1 : #(A ∪ A') ≤ N := le_max_left _ _
    have h2 : #(B ∪ B') ≤ N := le_max_right _ _
    omega
  have hUV_ne : Nonempty (U ≃ V) := ⟨Fintype.equivOfCardEq hUV_card⟩
  let AU : Finset U := A.attach.map
    ⟨fun x => .inl ⟨x.1, Finset.mem_union_left _ x.2⟩,
      fun _ _ h => by
        dsimp only at h
        exact Subtype.ext (congrArg (fun z : {y : α // y ∈ A ∪ A'} => z.1) (Sum.inl.inj h))⟩
  let A'U : Finset U := A'.attach.map
    ⟨fun x => .inl ⟨x.1, Finset.mem_union_right _ x.2⟩,
      fun _ _ h => by
        dsimp only at h
        exact Subtype.ext (congrArg (fun z : {y : α // y ∈ A ∪ A'} => z.1) (Sum.inl.inj h))⟩
  let BV : Finset V := B.attach.map
    ⟨fun y => .inl ⟨y.1, Finset.mem_union_left _ y.2⟩,
      fun _ _ h => by
        dsimp only at h
        exact Subtype.ext (congrArg (fun z : {y : β // y ∈ B ∪ B'} => z.1) (Sum.inl.inj h))⟩
  let B'V : Finset V := B'.attach.map
    ⟨fun y => .inl ⟨y.1, Finset.mem_union_right _ y.2⟩,
      fun _ _ h => by
        dsimp only at h
        exact Subtype.ext (congrArg (fun z : {y : β // y ∈ B ∪ B'} => z.1) (Sum.inl.inj h))⟩
  have hAU_inl : ∀ x : {x : α // x ∈ A ∪ A'}, Sum.inl x ∈ AU ↔ x.1 ∈ A := fun x => by
    simp only [AU, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨a, h⟩ => by simpa using (congrArg Subtype.val (Sum.inl.inj h) ▸ a.2),
      fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
  have hAU_inr : ∀ k, Sum.inr k ∉ AU := fun k h => by simp [AU] at h
  have hA'U_inl : ∀ x : {x : α // x ∈ A ∪ A'}, Sum.inl x ∈ A'U ↔ x.1 ∈ A' := fun x => by
    simp only [A'U, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨a, h⟩ => by simpa using (congrArg Subtype.val (Sum.inl.inj h) ▸ a.2),
      fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
  have hA'U_inr : ∀ k, Sum.inr k ∉ A'U := fun k h => by simp [A'U] at h
  have hBV_inl : ∀ y : {y : β // y ∈ B ∪ B'}, Sum.inl y ∈ BV ↔ y.1 ∈ B := fun y => by
    simp only [BV, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨b, h⟩ => by simpa using (congrArg Subtype.val (Sum.inl.inj h) ▸ b.2),
      fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩
  have hBV_inr : ∀ k, Sum.inr k ∉ BV := fun k h => by simp [BV] at h
  have hB'V_inl : ∀ y : {y : β // y ∈ B ∪ B'}, Sum.inl y ∈ B'V ↔ y.1 ∈ B' := fun y => by
    simp only [B'V, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨b, h⟩ => by simpa using (congrArg Subtype.val (Sum.inl.inj h) ▸ b.2),
      fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩
  have hB'V_inr : ∀ k, Sum.inr k ∉ B'V := fun k h => by simp [B'V] at h
  let eA : A ≃ AU :=
    { toFun := fun x => ⟨.inl ⟨x.1, Finset.mem_union_left _ x.2⟩, (hAU_inl _).mpr x.2⟩
      invFun := fun u => match u with
        | ⟨.inl x, hu⟩ => ⟨x.1, (hAU_inl x).mp hu⟩
        | ⟨.inr k, hu⟩ => absurd hu (hAU_inr k)
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun u => by
        rcases u with ⟨⟨x, hx⟩ | k, hu⟩
        · rfl
        · exact absurd hu (hAU_inr k) }
  let eA' : A' ≃ A'U :=
    { toFun := fun x => ⟨.inl ⟨x.1, Finset.mem_union_right _ x.2⟩, (hA'U_inl _).mpr x.2⟩
      invFun := fun u => match u with
        | ⟨.inl x, hu⟩ => ⟨x.1, (hA'U_inl x).mp hu⟩
        | ⟨.inr k, hu⟩ => absurd hu (hA'U_inr k)
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun u => by
        rcases u with ⟨⟨x, hx⟩ | k, hu⟩
        · rfl
        · exact absurd hu (hA'U_inr k) }
  let eB : B ≃ BV :=
    { toFun := fun y => ⟨.inl ⟨y.1, Finset.mem_union_left _ y.2⟩, (hBV_inl _).mpr y.2⟩
      invFun := fun v => match v with
        | ⟨.inl y, hv⟩ => ⟨y.1, (hBV_inl y).mp hv⟩
        | ⟨.inr k, hv⟩ => absurd hv (hBV_inr k)
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun v => by
        rcases v with ⟨⟨y, hy⟩ | k, hv⟩
        · rfl
        · exact absurd hv (hBV_inr k) }
  let eB' : B' ≃ B'V :=
    { toFun := fun y => ⟨.inl ⟨y.1, Finset.mem_union_right _ y.2⟩, (hB'V_inl _).mpr y.2⟩
      invFun := fun v => match v with
        | ⟨.inl y, hv⟩ => ⟨y.1, (hB'V_inl y).mp hv⟩
        | ⟨.inr k, hv⟩ => absurd hv (hB'V_inr k)
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun v => by
        rcases v with ⟨⟨y, hy⟩ | k, hv⟩
        · rfl
        · exact absurd hv (hB'V_inr k) }
  have hAUBV : #AU = #BV := by simp [AU, BV, hAB]
  have hA'UB'V : #A'U = #B'V := by simp [A'U, B'V, hA'B']
  let tr1 : (A ≃ B) ≃ (AU ≃ BV) := Equiv.equivCongr eA eB
  let tr2 : (A' ≃ B') ≃ (A'U ≃ B'V) := Equiv.equivCongr eA' eB'
  let μ : (A ≃ B) × (A' ≃ B') → ℝ := fun p =>
    (Fintype.card (U ≃ V) : ℝ)⁻¹ *
      ∑ π : U ≃ V, extractKernel AU BV π (tr1 p.1) * extractKernel A'U B'V π (tr2 p.2)
  refine ⟨μ, fun p => mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ =>
      mul_nonneg (extractKernel_nonneg _ _ _ _) (extractKernel_nonneg _ _ _ _)),
    ?_, ?_, ?_⟩
  · intro f
    calc ∑ f' : A' ≃ B', μ (f, f')
        = (Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V,
            extractKernel AU BV π (tr1 f) * ∑ f' : A' ≃ B', extractKernel A'U B'V π (tr2 f') := by
          simp only [μ, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun π _ => by rw [Finset.mul_sum]
      _ = (Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V, extractKernel AU BV π (tr1 f) := by
          congr 1; refine Finset.sum_congr rfl fun π _ => ?_
          rw [Equiv.sum_comp tr2, sum_extractKernel_eq_one hA'UB'V, mul_one]
      _ = (Fintype.card (AU ≃ BV) : ℝ)⁻¹ := avg_extractKernel_eq_inv_card hAUBV hUV_ne (tr1 f)
      _ = (Fintype.card (A ≃ B) : ℝ)⁻¹ := by rw [Fintype.card_congr tr1]
  · intro f'
    calc ∑ f : A ≃ B, μ (f, f')
        = (Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V,
            (∑ f : A ≃ B, extractKernel AU BV π (tr1 f)) * extractKernel A'U B'V π (tr2 f') := by
          simp only [μ, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun π _ => by rw [Finset.sum_mul]
      _ = (Fintype.card (U ≃ V) : ℝ)⁻¹ * ∑ π : U ≃ V, extractKernel A'U B'V π (tr2 f') := by
          congr 1; refine Finset.sum_congr rfl fun π _ => ?_
          rw [Equiv.sum_comp tr1, sum_extractKernel_eq_one hAUBV, one_mul]
      _ = (Fintype.card (A'U ≃ B'V) : ℝ)⁻¹ := avg_extractKernel_eq_inv_card hA'UB'V hUV_ne (tr2 f')
      _ = (Fintype.card (A' ≃ B') : ℝ)⁻¹ := by rw [Fintype.card_congr tr2]
  · intro f f' hpos
    have hsum_pos : ∑ _ : U ≃ V, (0 : ℝ) < ∑ π : U ≃ V,
        extractKernel AU BV π (tr1 f) * extractKernel A'U B'V π (tr2 f') := by
      simp only [Finset.sum_const_zero]
      by_contra hle
      have h0 : μ (f, f') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
      linarith
    obtain ⟨π, _, hπpos⟩ := Finset.exists_lt_of_sum_lt hsum_pos
    have h1 : tr1 f ∈ compatEquivs AU BV π := by
      by_contra hnot; simp [extractKernel, hnot] at hπpos
    have h2 : tr2 f' ∈ compatEquivs A'U B'V π := by
      by_contra hnot; simp [extractKernel, hnot] at hπpos
    let badV : Finset V := Finset.univ.filter fun v => ¬ (v ∈ BV ∧ v ∈ B'V)
    have hinj : #(Finset.univ.filter fun x : {x : α // x ∈ A ∩ A'} =>
          (f ⟨x.1, (Finset.mem_inter.mp x.2).1⟩).1 ≠
            (f' ⟨x.1, (Finset.mem_inter.mp x.2).2⟩).1) ≤ #badV := by
      refine Finset.card_le_card_of_injOn
        (fun x : {x : α // x ∈ A ∩ A'} =>
          π (.inl ⟨x.1, Finset.mem_union_left _ (Finset.mem_inter.mp x.2).1⟩))
        (fun x hx => ?_) (fun x₁ _ x₂ _ h => Subtype.ext (by
          have h' := π.injective h
          exact congrArg (fun z : {y : α // y ∈ A ∪ A'} => z.1) (Sum.inl.inj h')))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨hv1, hv2⟩ => ?_⟩
      have hne := (Finset.mem_filter.mp hx).2
      have hEq1 := (Finset.mem_filter.mp h1).2 (eA ⟨x.1, (Finset.mem_inter.mp x.2).1⟩) hv1
      have hEq2 := (Finset.mem_filter.mp h2).2 (eA' ⟨x.1, (Finset.mem_inter.mp x.2).2⟩) hv2
      have hEq : (eB (f ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)).1 =
          (eB' (f' ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)).1 := by
        have h1' : (eB (f ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)).1 =
            π (.inl ⟨x.1, Finset.mem_union_left _ (Finset.mem_inter.mp x.2).1⟩) := by
          simpa [tr1, eA] using hEq1
        have h2' : (eB' (f' ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)).1 =
            π (.inl ⟨x.1, Finset.mem_union_right _ (Finset.mem_inter.mp x.2).2⟩) := by
          simpa [tr2, eA'] using hEq2
        exact h1'.trans h2'.symm
      exact hne (congrArg Subtype.val (Sum.inl.inj hEq))
    have hgood_card : #(BV ∩ B'V) = #(B ∩ B') :=
      Finset.card_bij (fun v hv => match v with
          | .inl y => y.1
          | .inr k => absurd (Finset.mem_inter.mp hv).1 (hBV_inr k))
        (fun v hv => by
          rcases v with ⟨y, hy⟩ | k
          · exact Finset.mem_inter.mpr ⟨(hBV_inl ⟨y, hy⟩).mp (Finset.mem_inter.mp hv).1,
              (hB'V_inl ⟨y, hy⟩).mp (Finset.mem_inter.mp hv).2⟩
          · exact absurd (Finset.mem_inter.mp hv).1 (hBV_inr k))
        (fun v₁ hv₁ v₂ hv₂ h => by
          rcases v₁ with ⟨y₁, hy₁⟩ | k₁ <;> rcases v₂ with ⟨y₂, hy₂⟩ | k₂
          · exact congrArg Sum.inl (Subtype.ext h)
          · exact absurd (Finset.mem_inter.mp hv₂).1 (hBV_inr k₂)
          · exact absurd (Finset.mem_inter.mp hv₁).1 (hBV_inr k₁)
          · exact absurd (Finset.mem_inter.mp hv₁).1 (hBV_inr k₁))
        (fun y hy => ⟨.inl ⟨y, Finset.mem_union_left _ (Finset.mem_inter.mp hy).1⟩,
          Finset.mem_inter.mpr ⟨(hBV_inl _).mpr (Finset.mem_inter.mp hy).1,
            (hB'V_inl _).mpr (Finset.mem_inter.mp hy).2⟩, rfl⟩)
    have hbad_card : #badV + #(BV ∩ B'V) = Fintype.card V := by
      have hdisj : Disjoint badV (BV ∩ B'V) :=
        Finset.disjoint_left.mpr fun v h1 h2 =>
          (Finset.mem_filter.mp h1).2 (Finset.mem_inter.mp h2)
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and, iff_true, badV]; tauto
    have hVcard : Fintype.card V = N := by
      simp only [V, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      have h2 : #(B ∪ B') ≤ N := le_max_right _ _
      omega
    have hAu : #(A ∪ A') = #A + #(A' \ A) := by
      have h1 := Finset.card_union_add_card_inter A A'
      have h2 := Finset.card_sdiff_add_card_inter A' A
      rw [Finset.inter_comm] at h2; omega
    have hBu : #(B ∪ B') = #(B ∩ B') + #(B \ B') + #(B' \ B) := by
      have h1 := Finset.card_union_add_card_inter B B'
      have h2 := Finset.card_sdiff_add_card_inter B B'
      have h3 := Finset.card_sdiff_add_card_inter B' B
      rw [Finset.inter_comm] at h3; omega
    have hBs : #B = #(B ∩ B') + #(B \ B') := by
      have := Finset.card_sdiff_add_card_inter B B'; omega
    have hNle : N ≤ #(B ∩ B') + #(A' \ A) + #(B \ B') + #(B' \ B) :=
      max_le (by omega) (by omega)
    omega

private lemma exists_aligned_vertex_perm {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (τ₀ τ₁' : Fin n → Ω) :
    ∃ σ : Equiv.Perm (Fin n),
      2 * hammingDist τ₀ (τ₁' ∘ σ.symm) ≤
        ∑ a : Ω, Int.natAbs ((#(Finset.univ.filter fun v : Fin n => τ₀ v = a) : ℤ) -
          (#(Finset.univ.filter fun v : Fin n => τ₁' v = a) : ℤ)) := by
  let V₀ (a : Ω) := Finset.univ.filter fun v : Fin n => τ₀ v = a
  let V₁ (a : Ω) := Finset.univ.filter fun v : Fin n => τ₁' v = a
  let m (a : Ω) := min #(V₀ a) #(V₁ a)
  have hM₀ : ∀ a : Ω, ∃ S ⊆ V₀ a, #S = m a := fun a =>
    Finset.exists_subset_card_eq (min_le_left _ _)
  have hM₁ : ∀ a : Ω, ∃ S ⊆ V₁ a, #S = m a := fun a =>
    Finset.exists_subset_card_eq (min_le_right _ _)
  let M₀ (a : Ω) : Finset (Fin n) := Classical.choose (hM₀ a)
  let M₁ (a : Ω) : Finset (Fin n) := Classical.choose (hM₁ a)
  have hM₀_sub : ∀ a, M₀ a ⊆ V₀ a := fun a => (Classical.choose_spec (hM₀ a)).1
  have hM₀_card : ∀ a, #(M₀ a) = m a := fun a => (Classical.choose_spec (hM₀ a)).2
  have hM₁_sub : ∀ a, M₁ a ⊆ V₁ a := fun a => (Classical.choose_spec (hM₁ a)).1
  have hM₁_card : ∀ a, #(M₁ a) = m a := fun a => (Classical.choose_spec (hM₁ a)).2
  have hdisj₀ : Set.PairwiseDisjoint (Finset.univ : Finset Ω) M₀ := fun a _ b _ hab =>
    Finset.disjoint_left.mpr fun v h1 h2 => hab (by
      have ha := (Finset.mem_filter.mp (hM₀_sub a h1)).2
      have hb := (Finset.mem_filter.mp (hM₀_sub b h2)).2
      exact ha.symm.trans hb)
  have hdisj₁ : Set.PairwiseDisjoint (Finset.univ : Finset Ω) M₁ := fun a _ b _ hab =>
    Finset.disjoint_left.mpr fun v h1 h2 => hab (by
      have ha := (Finset.mem_filter.mp (hM₁_sub a h1)).2
      have hb := (Finset.mem_filter.mp (hM₁_sub b h2)).2
      exact ha.symm.trans hb)
  let U₀ : Finset (Fin n) := Finset.univ.biUnion M₀
  let U₁ : Finset (Fin n) := Finset.univ.biUnion M₁
  have hU₀_card : #U₀ = ∑ a : Ω, m a := by
    rw [Finset.card_biUnion hdisj₀]; exact Finset.sum_congr rfl fun a _ => hM₀_card a
  have hU₁_card : #U₁ = ∑ a : Ω, m a := by
    rw [Finset.card_biUnion hdisj₁]; exact Finset.sum_congr rfl fun a _ => hM₁_card a
  let eBlock (a : Ω) : {v // v ∈ M₁ a} ≃ {v // v ∈ M₀ a} :=
    Fintype.equivOfCardEq (by simp [hM₀_card, hM₁_card])
  have hmemU₀ : ∀ v : Fin n, v ∈ U₀ ↔ v ∈ M₀ (τ₀ v) := fun v => by
    simp only [U₀, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => by rwa [← (Finset.mem_filter.mp (hM₀_sub a ha)).2] at ha,
      fun h => ⟨τ₀ v, h⟩⟩
  have hmemU₁ : ∀ v : Fin n, v ∈ U₁ ↔ v ∈ M₁ (τ₁' v) := fun v => by
    simp only [U₁, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => by rwa [← (Finset.mem_filter.mp (hM₁_sub a ha)).2] at ha,
      fun h => ⟨τ₁' v, h⟩⟩
  let eU : {v // v ∈ U₁} ≃ {v // v ∈ U₀} :=
    { toFun := fun v =>
        ⟨(eBlock (τ₁' v.1) ⟨v.1, (hmemU₁ v.1).mp v.2⟩).1,
          Finset.mem_biUnion.mpr ⟨τ₁' v.1, Finset.mem_univ _, (eBlock _ _).2⟩⟩
      invFun := fun v =>
        ⟨((eBlock (τ₀ v.1)).symm ⟨v.1, (hmemU₀ v.1).mp v.2⟩).1,
          Finset.mem_biUnion.mpr ⟨τ₀ v.1, Finset.mem_univ _, ((eBlock _).symm _).2⟩⟩
      left_inv := fun v => by
        set w := eBlock (τ₁' v.1) ⟨v.1, (hmemU₁ v.1).mp v.2⟩
        have hτw : τ₀ w.1 = τ₁' v.1 := (Finset.mem_filter.mp (hM₀_sub _ w.2)).2
        apply Subtype.ext; change ((eBlock (τ₀ w.1)).symm ⟨w.1, _⟩).1 = v.1
        have hstep : ∀ (a : Ω) (ha : a = τ₁' v.1) (hw : w.1 ∈ M₀ a),
            ((eBlock a).symm ⟨w.1, hw⟩).1 = v.1 := by
          rintro _ rfl hw; change ((eBlock (τ₁' v.1)).symm w).1 = v.1; simp [w]
        exact hstep (τ₀ w.1) hτw _
      right_inv := fun v => by
        set w := (eBlock (τ₀ v.1)).symm ⟨v.1, (hmemU₀ v.1).mp v.2⟩
        have hτw : τ₁' w.1 = τ₀ v.1 := (Finset.mem_filter.mp (hM₁_sub _ w.2)).2
        apply Subtype.ext; change (eBlock (τ₁' w.1) ⟨w.1, _⟩).1 = v.1
        have hstep : ∀ (a : Ω) (ha : a = τ₀ v.1) (hw : w.1 ∈ M₁ a),
            (eBlock a ⟨w.1, hw⟩).1 = v.1 := by
          rintro _ rfl hw; change (eBlock (τ₀ v.1) w).1 = v.1; simp [w]
        exact hstep (τ₁' w.1) hτw _ }
  let eC : {v : Fin n // v ∉ U₁} ≃ {v : Fin n // v ∉ U₀} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl, Fintype.card_coe, hU₀_card, hU₁_card])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun v => if hv : v ∈ U₁ then (eU ⟨v, hv⟩).1 else (eC ⟨v, hv⟩).1
      invFun := fun v => if hv : v ∈ U₀ then (eU.symm ⟨v, hv⟩).1 else (eC.symm ⟨v, hv⟩).1
      left_inv := fun v => by
        by_cases hv : v ∈ U₁
        · simp [hv, (eU ⟨v, hv⟩).2]
        · simp [hv, (eC ⟨v, hv⟩).2]
      right_inv := fun v => by
        by_cases hv : v ∈ U₀
        · simp [hv, (eU.symm ⟨v, hv⟩).2]
        · simp [hv, (eC.symm ⟨v, hv⟩).2] }
  refine ⟨σ, ?_⟩
  have hagree : ∀ v ∈ U₀, τ₀ v = (τ₁' ∘ σ.symm) v := fun v hv => by
    have hsym : σ.symm v = ((eBlock (τ₀ v)).symm ⟨v, (hmemU₀ v).mp hv⟩).1 := by
      simp [σ, hv, eU]
    simp only [Function.comp_apply, hsym]
    exact ((Finset.mem_filter.mp (hM₁_sub (τ₀ v) ((eBlock (τ₀ v)).symm _).2)).2).symm
  have hhd : hammingDist τ₀ (τ₁' ∘ σ.symm) ≤ n - #U₀ := by
    have hsub : (Finset.univ.filter fun v : Fin n => τ₀ v ≠ (τ₁' ∘ σ.symm) v) ⊆ U₀ᶜ :=
      fun v hv => Finset.mem_compl.mpr fun hU => (Finset.mem_filter.mp hv).2 (hagree v hU)
    exact (Finset.card_le_card hsub).trans (by simp [Finset.card_compl])
  have hsum₀ : ∑ a : Ω, #(V₀ a) = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := τ₀)
      (fun _ _ => Finset.mem_univ _)]; simp
  have hsum₁ : ∑ a : Ω, #(V₁ a) = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := τ₁')
      (fun _ _ => Finset.mem_univ _)]; simp
  have hsum_abs : ∑ a : Ω, (#(V₀ a) + #(V₁ a)) =
      (∑ a : Ω, Int.natAbs ((#(V₀ a) : ℤ) - (#(V₁ a) : ℤ))) + 2 * ∑ a : Ω, m a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp only [m]; omega
  rw [Finset.sum_add_distrib, hsum₀, hsum₁] at hsum_abs
  dsimp only [V₀, V₁] at hsum_abs
  rw [hU₀_card] at hhd
  have hle : ∑ a : Ω, m a ≤ n := by
    rw [← hsum₀]; exact Finset.sum_le_sum fun a _ => min_le_left _ _
  omega

private lemma edgeSymDiff_liftVertexPerm_congr {d n : ℕ} (πV : Equiv.Perm (Fin n))
    (g g' : RegPairing d n) :
    edgeSymDiff ((liftVertexPerm πV).permCongr g) ((liftVertexPerm πV).permCongr g') =
      edgeSymDiff g g' := by
  have hmult : ∀ (h : RegPairing d n) (e : Sym2 (Fin n)),
      edgeMult ((liftVertexPerm πV).permCongr h) (Sym2.map πV e) = edgeMult h e := fun h e => by
    refine (Finset.card_bij (fun x _ => Sym2.map (liftVertexPerm πV) x)
      (fun x hx => ?_) (fun x₁ _ x₂ _ heq => Sym2.map.injective (liftVertexPerm πV).injective heq)
      (fun y hy => ?_)).symm
    · rcases Finset.mem_filter.mp hx with ⟨hxE, hmap⟩
      rcases mem_partialPairingEdges_iff.mp hxE with ⟨a, ha, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_partialPairingEdges_iff.mpr ⟨liftVertexPerm πV a, ?_, ?_⟩,
        ?_⟩
      · simp [ha]
      · simp
      · rw [← hmap, Sym2.map_map, Sym2.map_map]; rfl
    · rcases Finset.mem_filter.mp hy with ⟨hyE, hmap⟩
      rcases mem_partialPairingEdges_iff.mp hyE with ⟨b, hb, rfl⟩
      let a := (liftVertexPerm πV).symm b
      have hba : liftVertexPerm πV a = b := (liftVertexPerm πV).apply_symm_apply b
      have ha : h a ≠ a := fun h0 => hb (by
        simp only [Equiv.permCongr_apply]; rw [← hba, Equiv.symm_apply_apply, h0])
      have hmap_eq : Sym2.map (liftVertexPerm πV) s(a, h a) =
          s(b, ((liftVertexPerm πV).permCongr h) b) := by
        change s(liftVertexPerm πV a, liftVertexPerm πV (h a)) =
          s(b, liftVertexPerm πV (h ((liftVertexPerm πV).symm b)))
        rw [hba]
      refine ⟨s(a, h a), Finset.mem_filter.mpr ⟨mem_partialPairingEdges_iff.mpr ⟨a, ha, rfl⟩, ?_⟩,
        hmap_eq⟩
      apply Sym2.map.injective πV.injective
      rw [← hmap, Sym2.map_map]
      have hcomm : (πV ∘ Sigma.fst) = Sigma.fst ∘ (liftVertexPerm (d := d) πV) := rfl
      rw [hcomm, ← Sym2.map_map, hmap_eq]
  unfold edgeSymDiff
  let eSym : Sym2 (Fin n) ≃ Sym2 (Fin n) :=
    { toFun := Sym2.map πV
      invFun := Sym2.map πV.symm
      left_inv := fun e => by rw [Sym2.map_map]; simp
      right_inv := fun e => by rw [Sym2.map_map]; simp }
  rw [← Equiv.sum_comp eSym]
  exact Finset.sum_congr rfl fun e _ => by
    change Int.natAbs ((edgeMult _ (Sym2.map πV e) : ℤ) - (edgeMult _ (Sym2.map πV e) : ℤ)) = _
    rw [hmult g e, hmult g' e]

private lemma edgeSymDiff_of_slot_bijs {d n S : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p p' : IntProfile Ω}
    (φ : RegHalfEdge d n ≃ {s : FactorSlot Ω S // s ∈ factorSlots S p})
    (φ' : RegHalfEdge d n ≃ {s : FactorSlot Ω S // s ∈ factorSlots S p'})
    {g g' : RegPairing d n}
    (hg : ∀ x, (φ (g x)).1 = slotInv (φ x).1)
    (hg' : ∀ x, (φ' (g' x)).1 = slotInv (φ' x).1) :
    edgeSymDiff g g' ≤
      2 * #(Finset.univ.filter fun x : RegHalfEdge d n => (φ x).1 ≠ (φ' x).1) := by
  let Bad := Finset.univ.filter fun x : RegHalfEdge d n => (φ x).1 ≠ (φ' x).1
  have h1 : #(partialPairingEdges g \ partialPairingEdges g') ≤ #Bad := by
    have hinv : IsPartialPairing g := fun x =>
      φ.injective (Subtype.ext (by rw [hg, hg, slotInv_invol]))
    have hsub : partialPairingEdges g \ partialPairingEdges g' ⊆ Bad.image fun x => s(x, g x) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      rcases mem_partialPairingEdges_iff.mp he1 with ⟨x, hx, rfl⟩
      by_cases hbx : (φ x).1 ≠ (φ' x).1
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx⟩)
      · by_cases hbg : (φ (g x)).1 ≠ (φ' (g x)).1
        · exact Finset.mem_image.mpr ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbg⟩,
            by rw [hinv x, Sym2.eq_swap]⟩
        · exfalso; apply he2
          push Not at hbx hbg
          have hgx : g' x = g x := φ'.injective (Subtype.ext (by
            rw [hg' x, ← hbx, ← hg x, hbg]))
          exact mem_partialPairingEdges_iff.mpr ⟨x, by rwa [hgx], by rw [hgx]⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : #(partialPairingEdges g' \ partialPairingEdges g) ≤ #Bad := by
    have hinv' : IsPartialPairing g' := fun x =>
      φ'.injective (Subtype.ext (by rw [hg', hg', slotInv_invol]))
    have hsub : partialPairingEdges g' \ partialPairingEdges g ⊆ Bad.image fun x => s(x, g' x) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      rcases mem_partialPairingEdges_iff.mp he1 with ⟨x, hx, rfl⟩
      by_cases hbx : (φ x).1 ≠ (φ' x).1
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx⟩)
      · by_cases hbg : (φ (g' x)).1 ≠ (φ' (g' x)).1
        · exact Finset.mem_image.mpr ⟨g' x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbg⟩,
            by rw [hinv' x, Sym2.eq_swap]⟩
        · exfalso; apply he2
          push Not at hbx hbg
          have hgx : g x = g' x := φ.injective (Subtype.ext (by
            rw [hg x, hbx, ← hg' x, ← hbg]))
          exact mem_partialPairingEdges_iff.mpr ⟨x, by rwa [hgx], by rw [hgx]⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  dsimp only [Bad] at h1 h2
  exact (edgeSymDiff_le_card_sdiff g g').trans (by omega)

private def glueSlotBijs {d n S : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : IntProfile Ω) (τ : Fin n → Ω)
    (f : ∀ a : Ω, {x : RegHalfEdge d n // x ∈ Finset.univ.filter fun y => τ y.1 = a} ≃
      {s : FactorSlot Ω S // s ∈ (factorSlots S p).filter fun s => slotSpin s = a}) :
    RegHalfEdge d n ≃ {s : FactorSlot Ω S // s ∈ factorSlots S p} where
  toFun x :=
    ⟨(f (τ x.1) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1,
      (Finset.mem_filter.mp (f (τ x.1) _).2).1⟩
  invFun s := ((f (slotSpin s.1)).symm ⟨s.1, Finset.mem_filter.mpr ⟨s.2, rfl⟩⟩).1
  left_inv x := by
    set y := f (τ x.1) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsy : slotSpin y.1 = τ x.1 := (Finset.mem_filter.mp y.2).2
    have hstep : ∀ (a : Ω) (ha : a = τ x.1) (hy : y.1 ∈ (factorSlots S p).filter (slotSpin · = a)),
        ((f a).symm ⟨y.1, hy⟩).1 = x := by
      rintro _ rfl hy; change ((f (τ x.1)).symm y).1 = x; simp [y]
    exact hstep (slotSpin y.1) hsy _
  right_inv s := by
    set x := (f (slotSpin s.1)).symm ⟨s.1, Finset.mem_filter.mpr ⟨s.2, rfl⟩⟩
    have htx : τ x.1.1 = slotSpin s.1 := (Finset.mem_filter.mp x.2).2
    apply Subtype.ext; change (f (τ x.1.1) ⟨x.1, _⟩).1 = s.1
    have hstep : ∀ (a : Ω) (ha : a = slotSpin s.1)
        (hx : x.1 ∈ Finset.univ.filter fun y : RegHalfEdge d n => τ y.1 = a),
        (f a ⟨x.1, hx⟩).1 = s.1 := by
      rintro _ rfl hx; change (f (slotSpin s.1) x).1 = s.1; simp [x]
    exact hstep (τ x.1.1) htx _

private def slotInvOn {Ω : Type*} [Fintype Ω] {S : ℕ} (p : IntProfile Ω) :
    Equiv.Perm {s : FactorSlot Ω S // s ∈ factorSlots S p} where
  toFun s := ⟨slotInv s.1, slotInv_mem_factorSlots s.2⟩
  invFun s := ⟨slotInv s.1, slotInv_mem_factorSlots s.2⟩
  left_inv s := Subtype.ext (slotInv_invol s.1)
  right_inv s := Subtype.ext (slotInv_invol s.1)

/-- Transporting `profileCondMean` to a uniform average over vertex permutations and per-spin
slot bijections from any base realization `(g₀, τ₀) ∈ profileFiber d n p`. -/
private lemma profileCondMean_eq_slotBij_avg {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : IntProfile Ω} {g₀ : RegPairing d n} {τ₀ : Fin n → Ω}
    (h0 : (g₀, τ₀) ∈ profileFiber d n p)
    (ν : Fin n → Measure Bool) (H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ) :
    let S := d * n + 1
    let A (a : Ω) := Finset.univ.filter fun x : RegHalfEdge d n => τ₀ x.1 = a
    let B (a : Ω) := (factorSlots S p).filter fun s => slotSpin s = a
    let gOf (f : ∀ a, A a ≃ B a) : RegPairing d n :=
      (glueSlotBijs p τ₀ f).symm.permCongr (slotInvOn p)
    (Nonempty (∀ a, A a ≃ B a)) ∧
    (∀ πV f, ((liftVertexPerm πV).permCongr (gOf f), τ₀ ∘ πV.symm) ∈ profileFiber d n p) ∧
    (profileCondMean p ν H =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ πV : Equiv.Perm (Fin n), (Fintype.card (∀ a : Ω, A a ≃ B a) : ℝ)⁻¹ *
          ∑ f : ∀ a : Ω, A a ≃ B a, ∑ ξ : Fin n → Bool,
            (∏ v, (ν v).real {ξ v}) *
              H ((liftVertexPerm πV).permCongr (gOf f), τ₀ ∘ πV.symm, ξ)) := by
  intro S A B gOf
  obtain ⟨hg₀, hp₀⟩ := mem_profileFiber.mp h0
  obtain ⟨φ₀, hsp₀, hinv₀⟩ := exists_slot_equiv (τ₀ := τ₀) hg₀
  let φ₀a (a : Ω) : A a ≃ B a :=
    { toFun := fun x =>
        ⟨(φ₀ x.1).1, Finset.mem_filter.mpr ⟨by rw [← hp₀]; exact (φ₀ x.1).2,
          (hsp₀ x.1).trans (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun s =>
        ⟨φ₀.symm ⟨s.1, by rw [hp₀]; exact (Finset.mem_filter.mp s.2).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hsp₀, φ₀.apply_symm_apply]; exact (Finset.mem_filter.mp s.2).2⟩⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun s => Subtype.ext (by simp) }
  let eqP : ProfileParam d n τ₀ ≃ (Equiv.Perm (Fin n) × (∀ a : Ω, A a ≃ B a)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun a =>
      let eT : {x : RegHalfEdge d n // τ₀ x.1 = a} ≃ A a :=
        Equiv.subtypeEquivRight fun x => by simp [A]
      (Equiv.equivCongr eT eT).trans
        { toFun := fun ψ => ψ.symm.trans (φ₀a a)
          invFun := fun f => (f.trans (φ₀a a).symm).symm
          left_inv := fun ψ => Equiv.ext fun x => by simp
          right_inv := fun f => Equiv.ext fun x => by simp })
  have hmap : ∀ z : ProfileParam d n τ₀,
      ((liftVertexPerm (eqP z).1).permCongr (gOf (eqP z).2), τ₀ ∘ (eqP z).1.symm) =
        profileParamMap g₀ τ₀ z := fun ⟨πV, ψ⟩ => by
    refine Prod.ext ?_ rfl
    have hglue_g : gOf (eqP (πV, ψ)).2 = (glueTypePerms τ₀ ψ).permCongr g₀ := by
      refine Equiv.ext fun x => ?_
      have hψ_sym : ∀ y : RegHalfEdge d n,
          (glueSlotBijs p τ₀ (eqP (πV, ψ)).2 y).1 = (φ₀ ((glueTypePerms τ₀ ψ).symm y)).1 :=
        fun y => by
          have hsym : (glueTypePerms τ₀ ψ).symm y = ((ψ (τ₀ y.1)).symm ⟨y, rfl⟩).1 := rfl
          rw [hsym]; rfl
      apply φ₀.injective; apply Subtype.ext
      have hL1 : (φ₀ ((glueTypePerms τ₀ ψ).symm (gOf (eqP (πV, ψ)).2 x))).1 =
          slotInv (φ₀ ((glueTypePerms τ₀ ψ).symm x)).1 := by
        rw [← hψ_sym, ← hψ_sym]; simp [gOf, Equiv.permCongr_apply, slotInvOn]
      have hR1 : (φ₀ ((glueTypePerms τ₀ ψ).symm ((glueTypePerms τ₀ ψ).permCongr g₀ x))).1 =
          slotInv (φ₀ ((glueTypePerms τ₀ ψ).symm x)).1 := by
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]; exact hinv₀ _
      have hEq := φ₀.injective (Subtype.ext (hL1.trans hR1.symm))
      exact congrArg (fun y => (φ₀ y).1) ((glueTypePerms τ₀ ψ).symm.injective hEq)
    rw [hglue_g]
    exact Equiv.ext fun x => by simp [profileParamMap, eqP]
  obtain ⟨hΦ_maps, hfib_pos, hfib_const⟩ := profileParam_const_fiber h0
  refine ⟨⟨φ₀a⟩, fun πV f => ?_, ?_⟩
  · have h := hmap (eqP.symm (πV, f)); simp only [Equiv.apply_symm_apply] at h
    rw [h]; exact hΦ_maps _
  · have h1 := avg_comp_of_const_fiber hfib_pos (fun z _ => hΦ_maps z) hfib_const
      (fun y => ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * H (y.1, y.2, ξ))
    rw [profileCondMean, ← h1, Finset.card_univ, ← Equiv.sum_comp eqP.symm,
      Fintype.card_congr eqP, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun πV _ => ?_
    congr 1; refine Finset.sum_congr rfl fun f _ => ?_
    have hEq := hmap (eqP.symm (πV, f)); simp only [Equiv.apply_symm_apply] at hEq
    rw [← hEq]

/-- **Profile-mean Lipschitz comparison (Appendix E.1, Eq. 47)**: for any two realizable integer
profiles `p, p'` (possibly with different edge counts), `|m_n(p) - m_n(p')| ≤ (2d+2) L n ‖p - p'‖₁`
for every `L`-edit-Lipschitz observable `H` on supported realizations. -/
theorem profile_condMean_lip {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p p' : IntProfile Ω} (hp : (profileFiber d n p).Nonempty)
    (hp' : (profileFiber d n p').Nonempty)
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : IsEditLipschitz {x | ((x.1, x.2.1) ∈ profileFiber d n p ∨
        (x.1, x.2.1) ∈ profileFiber d n p') ∧ ∀ v, 0 < (ν v).real {x.2.2 v}} L H) :
    |profileCondMean p ν H - profileCondMean p' ν H| ≤
      (2 * (d : ℝ) + 2) * L * (n : ℝ) *
        profileL1Dist (profileOfInt n p) (profileOfInt n p') := by
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (RegPairing d 0 × (Fin 0 → Ω)) :=
      ⟨fun x y => Prod.ext (Equiv.ext fun u => Fin.elim0 u.1) (funext fun v => Fin.elim0 v)⟩
    obtain ⟨x₀, hx₀⟩ := hp; obtain ⟨x₁, hx₁⟩ := hp'
    have hEq : profileFiber d 0 p = profileFiber d 0 p' := by
      have h01 : x₀ = x₁ := Subsingleton.elim x₀ x₁
      ext x; rw [Subsingleton.elim x x₀, h01]; simp [h01 ▸ hx₀, hx₁]
    simp [profileCondMean, hEq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨⟨g₀, τ₀⟩, h0⟩ := hp
  obtain ⟨⟨g₁', τ₁'⟩, h1'⟩ := hp'
  obtain ⟨σ, hσ_ham⟩ := exists_aligned_vertex_perm τ₀ τ₁'
  let g₁ : RegPairing d n := (liftVertexPerm σ).permCongr g₁'
  let τ₁ : Fin n → Ω := τ₁' ∘ σ.symm
  have h1 : (g₁, τ₁) ∈ profileFiber d n p' := by
    obtain ⟨hg₁', hp₁'⟩ := mem_profileFiber.mp h1'
    refine mem_profileFiber.mpr ⟨(isPartialPairing_permCongr_iff _ _).mpr hg₁', ?_⟩
    rw [← hp₁']
    exact intProfileOf_permCongr (liftVertexPerm σ) σ fun x => by simp [liftVertexPerm]
  obtain ⟨hg₀, hp₀⟩ := mem_profileFiber.mp h0
  obtain ⟨hg₁, hp₁⟩ := mem_profileFiber.mp h1
  let S := d * n + 1
  let A (a : Ω) : Finset (RegHalfEdge d n) := Finset.univ.filter fun x => τ₀ x.1 = a
  let A' (a : Ω) : Finset (RegHalfEdge d n) := Finset.univ.filter fun x => τ₁ x.1 = a
  let B (a : Ω) : Finset (FactorSlot Ω S) := (factorSlots S p).filter fun s => slotSpin s = a
  let B' (a : Ω) : Finset (FactorSlot Ω S) := (factorSlots S p').filter fun s => slotSpin s = a
  obtain ⟨⟨φ₀a⟩, hmem0, havg0⟩ := profileCondMean_eq_slotBij_avg h0 ν H
  obtain ⟨⟨φ₁a⟩, hmem1, havg1⟩ := profileCondMean_eq_slotBij_avg h1 ν H
  have hAB : ∀ a, #(A a) = #(B a) := fun a => by
    have h := Fintype.card_congr (φ₀a a); simpa only [Fintype.card_coe] using h
  have hA'B' : ∀ a, #(A' a) = #(B' a) := fun a => by
    have h := Fintype.card_congr (φ₁a a); simpa only [Fintype.card_coe] using h
  let hcoupl (a : Ω) := exists_uniform_equiv_coupling (A a) (A' a) (B a) (B' a) (hAB a) (hA'B' a)
  let μ (a : Ω) : (A a ≃ B a) × (A' a ≃ B' a) → ℝ := Classical.choose (hcoupl a)
  have hμ_nn : ∀ a q, 0 ≤ μ a q := fun a => (Classical.choose_spec (hcoupl a)).1
  have hμ_m1 : ∀ a f, ∑ f', μ a (f, f') = (Fintype.card (A a ≃ B a) : ℝ)⁻¹ :=
    fun a => (Classical.choose_spec (hcoupl a)).2.1
  have hμ_m2 : ∀ a f', ∑ f, μ a (f, f') = (Fintype.card (A' a ≃ B' a) : ℝ)⁻¹ :=
    fun a => (Classical.choose_spec (hcoupl a)).2.2.1
  have hμ_dis : ∀ a f f', 0 < μ a (f, f') →
      #(Finset.univ.filter fun x : {x : RegHalfEdge d n // x ∈ A a ∩ A' a} =>
        (f ⟨x.1, (Finset.mem_inter.mp x.2).1⟩).1 ≠
          (f' ⟨x.1, (Finset.mem_inter.mp x.2).2⟩).1) ≤
        #(A' a \ A a) + #(B a \ B' a) + #(B' a \ B a) :=
    fun a => (Classical.choose_spec (hcoupl a)).2.2.2
  let gOf0 (f : ∀ a, A a ≃ B a) : RegPairing d n :=
    (glueSlotBijs p τ₀ f).symm.permCongr (slotInvOn p)
  let gOf1 (f' : ∀ a, A' a ≃ B' a) : RegPairing d n :=
    (glueSlotBijs p' τ₁ f').symm.permCongr (slotInvOn p')
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v, (ν v).real {ξ v}
  let W (f : ∀ a, A a ≃ B a) (f' : ∀ a, A' a ≃ B' a) : ℝ := ∏ a : Ω, μ a (f a, f' a)
  have hW_nn : ∀ f f', 0 ≤ W f f' := fun f f' => Finset.prod_nonneg fun a _ => hμ_nn a _
  have hW_m1 : ∀ f, ∑ f', W f f' = (Fintype.card (∀ a : Ω, A a ≃ B a) : ℝ)⁻¹ := fun f => by
    rw [show (∑ f' : ∀ a : Ω, A' a ≃ B' a, ∏ a : Ω, μ a (f a, f' a)) =
        ∏ a : Ω, ∑ f'a : A' a ≃ B' a, μ a (f a, f'a) from
      (Fintype.prod_sum fun a f'a => μ a (f a, f'a)).symm]
    simp_rw [hμ_m1, Finset.prod_inv_distrib, Fintype.card_pi, Nat.cast_prod]
  have hW_m2 : ∀ f', ∑ f, W f f' = (Fintype.card (∀ a : Ω, A' a ≃ B' a) : ℝ)⁻¹ := fun f' => by
    rw [show (∑ f : ∀ a : Ω, A a ≃ B a, ∏ a : Ω, μ a (f a, f' a)) =
        ∏ a : Ω, ∑ fa : A a ≃ B a, μ a (fa, f' a) from
      (Fintype.prod_sum fun a fa => μ a (fa, f' a)).symm]
    simp_rw [hμ_m2, Finset.prod_inv_distrib, Fintype.card_pi, Nat.cast_prod]
  let X0 (πV : Equiv.Perm (Fin n)) (f : ∀ a, A a ≃ B a) (ξ : Fin n → Bool) :
      RegPairing d n × (Fin n → Ω) × (Fin n → Bool) :=
    ((liftVertexPerm πV).permCongr (gOf0 f), τ₀ ∘ πV.symm, ξ)
  let X1 (πV : Equiv.Perm (Fin n)) (f' : ∀ a, A' a ≃ B' a) (ξ : Fin n → Bool) :
      RegPairing d n × (Fin n → Ω) × (Fin n → Bool) :=
    ((liftVertexPerm πV).permCongr (gOf1 f'), τ₁ ∘ πV.symm, ξ)
  let qW (q : Equiv.Perm (Fin n) × (∀ a, A a ≃ B a) × (∀ a, A' a ≃ B' a) × (Fin n → Bool)) : ℝ :=
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * W q.2.1 q.2.2.1 * wξ q.2.2.2
  have hqW_nn : ∀ q, 0 ≤ qW q := fun q =>
    mul_nonneg (mul_nonneg (by positivity) (hW_nn _ _))
      (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
  have hqW_sum : ∑ q, qW q = 1 := by
    simp only [qW, Fintype.sum_prod_type]
    have hV1 : (∑ _ : Equiv.Perm (Fin n), (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hW1 : ∑ f : ∀ a, A a ≃ B a, ∑ f' : ∀ a, A' a ≃ B' a, W f f' = 1 := by
      simp_rw [hW_m1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨φ₀a⟩).ne')
    calc ∑ πV : Equiv.Perm (Fin n), ∑ f : ∀ a, A a ≃ B a, ∑ f' : ∀ a, A' a ≃ B' a,
          ∑ ξ : Fin n → Bool, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * W f f' * wξ ξ
        = ∑ _ : Equiv.Perm (Fin n), (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
            ((∑ f, ∑ f', W f f') * ∑ ξ, wξ ξ) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 := by rw [← Finset.sum_mul, hV1, hW1, sum_pi_bool_prob ν]; ring
  have hm0_eq : profileCondMean p ν H = ∑ q, qW q * H (X0 q.1 q.2.1 q.2.2.2) := by
    rw [havg0]; simp only [qW, Fintype.sum_prod_type]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun πV _ => ?_
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [← hW_m1 f]
    calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * (∑ f', W f f') *
            ∑ ξ : Fin n → Bool, wξ ξ * H (X0 πV f ξ)
        = (∑ f', (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * W f f') *
            ∑ ξ : Fin n → Bool, wξ ξ * H (X0 πV f ξ) := by congr 1; rw [Finset.mul_sum]
      _ = ∑ f', ∑ ξ : Fin n → Bool,
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * W f f' * wξ ξ * H (X0 πV f ξ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
  have hm1_eq : profileCondMean p' ν H = ∑ q, qW q * H (X1 q.1 q.2.2.1 q.2.2.2) := by
    rw [havg1]; simp only [qW, Fintype.sum_prod_type]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun πV _ => ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun f' _ => ?_
    rw [← hW_m2 f']
    calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * (∑ f, W f f') *
            ∑ ξ : Fin n → Bool, wξ ξ * H (X1 πV f' ξ)
        = (∑ f, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * W f f') *
            ∑ ξ : Fin n → Bool, wξ ξ * H (X1 πV f' ξ) := by congr 1; rw [Finset.mul_sum]
      _ = ∑ f, ∑ ξ : Fin n → Bool,
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * W f f' * wξ ξ * H (X1 πV f' ξ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hm0_eq, hm1_eq]
  refine abs_weighted_sum_sub_le hqW_nn hqW_sum fun ⟨πV, f, f', ξ⟩ hpos => ?_
  have hwξ_pos : 0 < wξ ξ := by
    by_contra hle
    have h0 : qW (πV, f, f', ξ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (hW_nn f f')) (not_lt.mp hle)
    linarith
  have hξ_pos : ∀ v, 0 < (ν v).real {ξ v} := fun v =>
    lt_of_le_of_ne measureReal_nonneg fun h0 =>
      hwξ_pos.ne' (Finset.prod_eq_zero (Finset.mem_univ v) h0.symm)
  have hW_pos : 0 < W f f' := by
    by_contra hle
    have h0 : qW (πV, f, f', ξ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)) hwξ_pos.le
    linarith
  have hμ_pos : ∀ a : Ω, 0 < μ a (f a, f' a) := fun a =>
    lt_of_le_of_ne (hμ_nn a _) fun h0 =>
      hW_pos.ne' (Finset.prod_eq_zero (Finset.mem_univ a) h0.symm)
  have hbad_le : #(Finset.univ.filter fun x : RegHalfEdge d n =>
      (glueSlotBijs p τ₀ f x).1 ≠ (glueSlotBijs p' τ₁ f' x).1) ≤
      2 * d * hammingDist τ₀ τ₁ +
        #(factorSlots S p \ factorSlots S p') + #(factorSlots S p' \ factorSlots S p) := by
    let Bad := Finset.univ.filter fun x : RegHalfEdge d n =>
      (glueSlotBijs p τ₀ f x).1 ≠ (glueSlotBijs p' τ₁ f' x).1
    let BadDiff := Finset.univ.filter fun x : RegHalfEdge d n => τ₀ x.1 ≠ τ₁ x.1
    let BadSame := Finset.univ.filter fun x : RegHalfEdge d n =>
      τ₀ x.1 = τ₁ x.1 ∧ (glueSlotBijs p τ₀ f x).1 ≠ (glueSlotBijs p' τ₁ f' x).1
    have hBad_sub : Bad ⊆ BadDiff ∪ BadSame := fun x hx => by
      simp only [Bad, BadDiff, BadSame, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      by_cases hτ : τ₀ x.1 = τ₁ x.1
      · exact .inr ⟨hτ, hx⟩
      · exact .inl hτ
    have hDiff_card : #BadDiff = d * hammingDist τ₀ τ₁ := by
      have heq : BadDiff = (Finset.univ.filter fun v : Fin n => τ₀ v ≠ τ₁ v).sigma
          (fun _ => Finset.univ) := by ext ⟨v, i⟩; simp [BadDiff]
      rw [heq, Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]; rfl
    have hSame_le : #BadSame ≤ ∑ a : Ω, (#(A' a \ A a) + #(B a \ B' a) + #(B' a \ B a)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : RegHalfEdge d n => τ₀ x.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.card_attach]
      refine (Finset.card_le_card_of_injOn
        (fun x : {x // x ∈ BadSame.filter fun x => τ₀ x.1 = a} =>
          (⟨x.1, by
            rcases Finset.mem_filter.mp x.2 with ⟨hxS, hτa⟩
            rcases Finset.mem_filter.mp hxS with ⟨_, hτeq, _⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτa⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτeq.symm.trans hτa⟩⟩⟩ :
            {x // x ∈ A a ∩ A' a}))
        (fun x _ => by
          rcases Finset.mem_filter.mp x.2 with ⟨hxS, hτa⟩
          rcases Finset.mem_filter.mp hxS with ⟨_, hτeq, hne⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hτ1 : τ₁ x.1.1 = a := hτeq.symm.trans hτa
          have hE0 : ∀ (b : Ω) (hb : b = τ₀ x.1.1) (hxA : x.1 ∈ A b),
              (f b ⟨x.1, hxA⟩).1 = (glueSlotBijs p τ₀ f x.1).1 := by rintro _ rfl _; rfl
          have hE1 : ∀ (b : Ω) (hb : b = τ₁ x.1.1) (hxA' : x.1 ∈ A' b),
              (f' b ⟨x.1, hxA'⟩).1 = (glueSlotBijs p' τ₁ f' x.1).1 := by rintro _ rfl _; rfl
          rw [hE0 a hτa.symm _, hE1 a hτ1.symm _]; exact hne)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {y // y ∈ A a ∩ A' a} => z.1) h))).trans
        (hμ_dis a (f a) (f' a) (hμ_pos a))
    have hsumA' : ∑ a : Ω, #(A' a \ A a) = d * hammingDist τ₀ τ₁ := by
      rw [← hDiff_card, Finset.card_eq_sum_card_fiberwise
        (f := fun x : RegHalfEdge d n => τ₁ x.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun a _ => congrArg Finset.card (by
        ext x; simp only [A', A, BadDiff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]; constructor <;> rintro ⟨h1, h2⟩ <;> [exact ⟨fun h => h2 (h.trans h1), h1⟩;
          exact ⟨h2, fun h => h1 (h.trans h2.symm)⟩])
    have hsumB1 : ∑ a : Ω, #(B a \ B' a) = #(factorSlots S p \ factorSlots S p') := by
      rw [Finset.card_eq_sum_card_fiberwise (f := slotSpin) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun a _ => congrArg Finset.card (by
        ext s; simp only [B, B', Finset.mem_sdiff, Finset.mem_filter]; tauto)
    have hsumB2 : ∑ a : Ω, #(B' a \ B a) = #(factorSlots S p' \ factorSlots S p) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := slotSpin) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun a _ => congrArg Finset.card (by
        ext s; simp only [B, B', Finset.mem_sdiff, Finset.mem_filter]; tauto)
    have hsumAll : ∑ a : Ω, (#(A' a \ A a) + #(B a \ B' a) + #(B' a \ B a)) =
        d * hammingDist τ₀ τ₁ +
          #(factorSlots S p \ factorSlots S p') + #(factorSlots S p' \ factorSlots S p) := by
      simp_rw [Finset.sum_add_distrib, hsumA', hsumB1, hsumB2]
    have hU := (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    calc #(Finset.univ.filter fun x : RegHalfEdge d n =>
          (glueSlotBijs p τ₀ f x).1 ≠ (glueSlotBijs p' τ₁ f' x).1)
        ≤ #BadDiff + #BadSame := hU
      _ ≤ d * hammingDist τ₀ τ₁ + (d * hammingDist τ₀ τ₁ +
            #(factorSlots S p \ factorSlots S p') + #(factorSlots S p' \ factorSlots S p)) :=
          Nat.add_le_add hDiff_card.le (hSame_le.trans_eq hsumAll)
      _ = 2 * d * hammingDist τ₀ τ₁ +
            #(factorSlots S p \ factorSlots S p') + #(factorSlots S p' \ factorSlots S p) := by
          ring
  have hedge_le : edgeSymDiff ((liftVertexPerm πV).permCongr (gOf0 f))
      ((liftVertexPerm πV).permCongr (gOf1 f')) ≤
      2 * #(Finset.univ.filter fun x : RegHalfEdge d n =>
        (glueSlotBijs p τ₀ f x).1 ≠ (glueSlotBijs p' τ₁ f' x).1) := by
    rw [edgeSymDiff_liftVertexPerm_congr]
    exact edgeSymDiff_of_slot_bijs (glueSlotBijs p τ₀ f) (glueSlotBijs p' τ₁ f')
      (fun x => by simp [gOf0, Equiv.permCongr_apply, slotInvOn])
      (fun x => by simp [gOf1, Equiv.permCongr_apply, slotInvOn])
  have hham_eq : hammingDist (τ₀ ∘ πV.symm) (τ₁ ∘ πV.symm) = hammingDist τ₀ τ₁ :=
    Finset.card_bij (fun v _ => πV.symm v)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h => πV.symm.injective h)
      (fun v hv => ⟨πV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Function.comp_apply] using (Finset.mem_filter.mp hv).2⟩, πV.symm_apply_apply v⟩)
  have hslots := card_factorSlots_sdiff_add hg₀ hg₁ τ₀ τ₁ (Nat.lt_succ_self (d * n))
  rw [hp₀, hp₁, Nat.succ_eq_add_one] at hslots
  have hham_v : 2 * hammingDist τ₀ τ₁ ≤
      ∑ a : Ω, Int.natAbs ((p.vCount a : ℤ) - (p'.vCount a : ℤ)) := by
    have hpv0 : ∀ a, p.vCount a = #(Finset.univ.filter fun v : Fin n => τ₀ v = a) :=
      fun a => by rw [← hp₀]; rfl
    have hpv1 : ∀ a, p'.vCount a = #(Finset.univ.filter fun v : Fin n => τ₁' v = a) :=
      fun a => by rw [← (mem_profileFiber.mp h1').2]; rfl
    simp_rw [hpv0, hpv1]; exact hσ_ham
  have hed_nat : editDist (X0 πV f ξ) (X1 πV f' ξ) ≤
      (4 * d + 1) * hammingDist τ₀ τ₁ +
        2 * (∑ a : Ω, ∑ b : Ω, Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ))) +
        2 * (∑ a : Ω, Int.natAbs ((p.uCount a : ℤ) - (p'.uCount a : ℤ))) := by
    have hξ0 : hammingDist ξ ξ = 0 := by simp [hammingDist]
    change edgeSymDiff ((liftVertexPerm πV).permCongr (gOf0 f))
      ((liftVertexPerm πV).permCongr (gOf1 f')) +
      hammingDist (τ₀ ∘ πV.symm) (τ₁ ∘ πV.symm) + hammingDist ξ ξ ≤ _
    dsimp only [S] at hbad_le
    rw [hham_eq, hξ0, add_zero]
    calc edgeSymDiff ((liftVertexPerm πV).permCongr (gOf0 f))
            ((liftVertexPerm πV).permCongr (gOf1 f')) + hammingDist τ₀ τ₁
        ≤ 2 * (2 * d * hammingDist τ₀ τ₁ +
            #(factorSlots (d * n + 1) p \ factorSlots (d * n + 1) p') +
            #(factorSlots (d * n + 1) p' \ factorSlots (d * n + 1) p)) + hammingDist τ₀ τ₁ :=
          Nat.add_le_add_right (hedge_le.trans (Nat.mul_le_mul_left 2 hbad_le)) _
      _ = (4 * d + 1) * hammingDist τ₀ τ₁ +
            2 * (#(factorSlots (d * n + 1) p \ factorSlots (d * n + 1) p') +
              #(factorSlots (d * n + 1) p' \ factorSlots (d * n + 1) p)) := by ring
      _ = (4 * d + 1) * hammingDist τ₀ τ₁ +
            2 * (∑ a : Ω, ∑ b : Ω, Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ))) +
            2 * (∑ a : Ω, Int.natAbs ((p.uCount a : ℤ) - (p'.uCount a : ℤ))) := by
          rw [hslots]; ring
  have hL1_eq : (n : ℝ) * profileL1Dist (profileOfInt n p) (profileOfInt n p') =
      (∑ a : Ω, (Int.natAbs ((p.vCount a : ℤ) - (p'.vCount a : ℤ)) : ℝ)) +
      (∑ a : Ω, ∑ b : Ω, (Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ)) : ℝ)) +
      (∑ a : Ω, (Int.natAbs ((p.uCount a : ℤ) - (p'.uCount a : ℤ)) : ℝ)) := by
    have hnat : ∀ x y : ℕ, (n : ℝ) * |(x : ℝ) / (n : ℝ) - (y : ℝ) / (n : ℝ)| =
        (Int.natAbs ((x : ℤ) - (y : ℤ)) : ℝ) := fun x y => by
      rw [← sub_div, abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne']
      have hz : ((x : ℝ) - (y : ℝ)) = (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      rw [hz, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [profileL1Dist, profileOfInt, mul_add, Finset.mul_sum, hnat]
  have hed_real : (editDist (X0 πV f ξ) (X1 πV f' ξ) : ℝ) ≤
      (2 * (d : ℝ) + 2) * ((n : ℝ) * profileL1Dist (profileOfInt n p) (profileOfInt n p')) := by
    have h1 : (editDist (X0 πV f ξ) (X1 πV f' ξ) : ℝ) ≤
        (4 * (d : ℝ) + 1) * (hammingDist τ₀ τ₁ : ℝ) +
          2 * (∑ a : Ω, ∑ b : Ω, (Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ)) : ℝ)) +
          2 * (∑ a : Ω, (Int.natAbs ((p.uCount a : ℤ) - (p'.uCount a : ℤ)) : ℝ)) := by
      exact_mod_cast hed_nat
    have h2 : 2 * (hammingDist τ₀ τ₁ : ℝ) ≤
        ∑ a : Ω, (Int.natAbs ((p.vCount a : ℤ) - (p'.vCount a : ℤ)) : ℝ) := by
      exact_mod_cast hham_v
    have hnnV : 0 ≤ ∑ a : Ω, (Int.natAbs ((p.vCount a : ℤ) - (p'.vCount a : ℤ)) : ℝ) := by
      positivity
    have hnnE : 0 ≤ ∑ a : Ω, ∑ b : Ω,
        (Int.natAbs ((p.eCount a b : ℤ) - (p'.eCount a b : ℤ)) : ℝ) := by positivity
    have hnnU : 0 ≤ ∑ a : Ω, (Int.natAbs ((p.uCount a : ℤ) - (p'.uCount a : ℤ)) : ℝ) := by
      positivity
    rw [hL1_eq]; nlinarith
  have hlip := hLip (X0 πV f ξ) ⟨.inl (hmem0 πV f), hξ_pos⟩
    (X1 πV f' ξ) ⟨.inr (hmem1 πV f'), hξ_pos⟩
  exact hlip.trans ((mul_le_mul_of_nonneg_left hed_real hL).trans_eq (by ring))

end ProfileMeanLipschitz


end Papers.arxiv_2610_40510
