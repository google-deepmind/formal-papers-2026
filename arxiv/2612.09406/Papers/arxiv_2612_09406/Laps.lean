module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counting intervals over successive laps (Section 7)

The final counting step of `arXiv:2612.09406v1` ("Counting intervals over successive laps"),
stated for a single cycle. The permutation `σ` is a cycle on `C` with `|C| = L > a`. Each
`v ∈ S ⊆ C` carries an interval `blk σ len v = [σ^{-(len v - 1)} v, v]` of `len v ≤ a`
vertices ending at `v`, and `c_x` counts the intervals containing `x`. If every interval `B_x`
contains at least `D + c_x - 1` vertices of `A` (`eq:charge`), then `|A ∩ C| - |S ∩ C| ≥ D - 1`.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [DecidableEq V]

/-- The interval `B_v = [σ^{-(len v - 1)} v, v]` of `len v` vertices of the cycle of `σ`
ending at `v`. -/
@[expose] def blk (σ : Perm V) (len : V → ℕ) (v : V) : Finset V :=
  (range (len v)).image (fun i => (σ⁻¹ ^ i) v)

variable {ι α : Type*} [LinearOrder α] [LocallyFiniteOrder α]

private def active (I : Finset ι) (l r : ι → α) (i : ι) : ℕ :=
  #(I.filter (fun j => l j ≤ r i ∧ r i ≤ r j))

private def sepIntervals (l r : ι → ℕ) (K : Finset ι) : Prop :=
  ∀ ⦃i⦄, i ∈ K → ∀ ⦃j⦄, j ∈ K → i ≠ j →
    r i < l j ∨ r j < l i

private theorem interval_pack (I : Finset ι) (A : Finset ℕ) (l r w : ι → ℕ)
    {D : ℕ} (hI : I.Nonempty) (hD : 1 ≤ D) (hlr : ∀ i ∈ I, l i ≤ r i)
    (hcover : ∀ i ∈ I, active I l r i ≤ w i)
    (hcharge : ∀ i ∈ I,
      D + w i ≤ #(A ∩ Icc (l i) (r i)) + 1) :
    ∃ K : Finset ι, K ⊆ I ∧ sepIntervals l r K ∧
      #I ≤ ∑ i ∈ K, w i ∧
      #I + #K * (D - 1) ≤ ∑ i ∈ K, #(A ∩ Icc (l i) (r i)) := by
  classical
  let P : Finset ι → Prop := fun T =>
    ∀ (B : Finset ℕ) (hT : T.Nonempty) (hTlr : ∀ i ∈ T, l i ≤ r i)
      (hTcover : ∀ i ∈ T, active T l r i ≤ w i)
      (hTcharge : ∀ i ∈ T,
        D + w i ≤ #(B ∩ Icc (l i) (r i)) + 1),
      ∃ K : Finset ι, K ⊆ T ∧ sepIntervals l r K ∧
        #T ≤ ∑ i ∈ K, w i ∧
        #T + #K * (D - 1) ≤
          ∑ i ∈ K, #(B ∩ Icc (l i) (r i))
  have hP : P I := by
    refine Finset.strongInductionOn I ?_
    intro T ih B hT hTlr hTcover hTcharge
    let R := T.image r
    have hR : R.Nonempty := hT.image _
    let m := R.min' hR
    obtain ⟨i, hi, him⟩ := mem_image.mp (R.min'_mem hR)
    have him' : r i = m := by
      simpa [m] using him
    have hmin : ∀ j ∈ T, m ≤ r j := by
      intro j hj
      exact R.min'_le _ (mem_image.2 ⟨j, hj, rfl⟩)
    let K₀ := T.filter (fun j => l j ≤ m)
    let J := T.filter (fun j => m < l j)
    have hTJ : T = K₀ ∪ J := by
      ext j
      simp only [K₀, J, mem_union, mem_filter]
      constructor
      · intro hj
        by_cases h : l j ≤ m
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, lt_of_not_ge h⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩)
        · exact hj
        · exact hj
    have hKJ : Disjoint K₀ J := by
      rw [Finset.disjoint_left]
      intro j hjK hjJ
      simp only [K₀, J, mem_filter] at hjK hjJ
      exact (not_lt_of_ge hjK.2) hjJ.2
    have hK₀active : K₀ ⊆ T.filter (fun j => l j ≤ r i ∧ r i ≤ r j) := by
      intro j hj
      have hjK : j ∈ K₀ := hj
      have hjT : j ∈ T := (mem_filter.1 hjK).1
      have hjl : l j ≤ m := (mem_filter.1 hjK).2
      have hjr : m ≤ r j := hmin j hjT
      exact mem_filter.2 ⟨hjT, by rw [him']; exact hjl, by rw [him']; exact hjr⟩
    have hK₀card : #K₀ ≤ w i := by
      exact (card_le_card hK₀active).trans (hTcover i hi)
    have hJsub : J ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, ?_⟩
      intro hEq
      have hmem : i ∈ J := hEq.symm ▸ hi
      simp only [J, mem_filter] at hmem
      exact (not_lt_of_ge (by rw [← him']; exact hTlr i hi) hmem.2)
    have hactive_mono : ∀ j ∈ J, active J l r j ≤ active T l r j := by
      intro j hj
      apply card_le_card
      intro k hk
      rcases mem_filter.1 hk with ⟨hkJ, hkact⟩
      exact mem_filter.2 ⟨(mem_filter.1 hkJ).1, hkact⟩
    have hpackJ :
        ∃ KJ : Finset ι, KJ ⊆ J ∧ sepIntervals l r KJ ∧
          #J ≤ ∑ j ∈ KJ, w j ∧
          #J + #KJ * (D - 1) ≤
            ∑ j ∈ KJ, #(B ∩ Icc (l j) (r j)) := by
      by_cases hJ : J.Nonempty
      · exact
          ih J hJsub B hJ (fun j hj => hTlr j (mem_filter.1 hj).1)
            (fun j hj => (hactive_mono j hj).trans
              (hTcover j (mem_filter.1 hj).1))
            (fun j hj => hTcharge j (mem_filter.1 hj).1)
      · have hJ0 : J = ∅ := not_nonempty_iff_eq_empty.mp hJ
        exact ⟨∅, empty_subset _, by simp [sepIntervals], by simp [hJ0], by simp [hJ0]⟩
    obtain ⟨KJ, hKJsub, hKJsep, hJcard, hJsum⟩ := hpackJ
    have hiKJ : i ∉ KJ := by
      intro hiK
      have hiJ : i ∈ J := hKJsub hiK
      exact (not_lt_of_ge (by rw [← him']; exact hTlr i hi) (mem_filter.1 hiJ).2)
    let K := insert i KJ
    have hKsub : K ⊆ T := by
      intro j hj
      simp only [K, mem_insert] at hj
      rcases hj with rfl | hj
      · exact hi
      · exact filter_subset _ _ (hKJsub hj)
    have hKsep : sepIntervals l r K := by
      intro p hp q hq hpq
      simp only [K, mem_insert] at hp hq
      rcases hp with rfl | hp
      · rcases hq with rfl | hq
        · exact False.elim (hpq rfl)
        · exact Or.inl (by
            rw [him']
            exact (mem_filter.1 (hKJsub hq)).2)
      · rcases hq with rfl | hq
        · exact Or.inr (by
            rw [him']
            exact (mem_filter.1 (hKJsub hp)).2)
        · exact hKJsep hp hq hpq
    have hIcard : #T = #K₀ + #J := by
      rw [hTJ, card_union_of_disjoint hKJ]
    have hKcard : #K = #KJ + 1 := by
      simp [K, hiKJ]
    have hKsum : (∑ j ∈ K, w j) = w i + ∑ j ∈ KJ, w j := by
      simp [K, hiKJ]
    have hKsumA :
        (∑ j ∈ K, #(B ∩ Icc (l j) (r j))) =
          #(B ∩ Icc (l i) (r i)) +
            ∑ j ∈ KJ, #(B ∩ Icc (l j) (r j)) := by
      simp [K, hiKJ]
    have hTcard : #T ≤ w i + #J := by
      rw [hIcard]
      omega
    have hTsum : #T + #K * (D - 1) ≤
        ∑ j ∈ K, #(B ∩ Icc (l j) (r j)) := by
      rw [hKcard, hKsumA]
      have hci := hTcharge i hi
      have hci' : w i + (D - 1) ≤ #(B ∩ Icc (l i) (r i)) := by
        omega
      rw [Nat.add_mul]
      omega
    refine ⟨K, hKsub, hKsep, ?_, hTsum⟩
    rw [hKsum]
    omega
  exact hP A hI hlr hcover hcharge

private theorem line_count (I : Finset ι) (A : Finset α) (l r : ι → α) {D : ℕ}
    (hI : I.Nonempty) (hD : 1 ≤ D) (hlr : ∀ i ∈ I, l i ≤ r i)
    (hcharge : ∀ i ∈ I,
      D + active I l r i ≤ #(A ∩ Icc (l i) (r i)) + 1) :
    #I + D ≤ #A + 1 := by
  classical
  let P : Finset ι → Prop := fun T =>
    ∀ (B : Finset α) (hT : T.Nonempty) (hTlr : ∀ i ∈ T, l i ≤ r i),
      (∀ i ∈ T,
        D + active T l r i ≤ #(B ∩ Icc (l i) (r i)) + 1) →
        #T + D ≤ #B + 1
  have hP : P I := by
    refine Finset.strongInductionOn I ?_
    intro I ih A hI hlr hcharge
    let R := I.image r
    have hR : R.Nonempty := hI.image _
    let m := R.min' hR
    obtain ⟨i, hi, him⟩ := mem_image.mp (R.min'_mem hR)
    have him' : r i = m := by
      simpa [m] using him
    have hmin : ∀ j ∈ I, m ≤ r j := by
      intro j hj
      exact R.min'_le _ (mem_image.2 ⟨j, hj, rfl⟩)
    let K := I.filter (fun j => l j ≤ m)
    let J := I.filter (fun j => m < l j)
    have hIK : I = K ∪ J := by
      ext j
      simp only [K, J, mem_union, mem_filter]
      constructor
      · intro hj
        by_cases h : l j ≤ m
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, lt_of_not_ge h⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩)
        · exact hj
        · exact hj
    have hKJ : Disjoint K J := by
        rw [Finset.disjoint_left]
        intro j hjK hjJ
        simp only [K, J, mem_filter] at hjK hjJ
        exact (not_lt_of_ge hjK.2) hjJ.2
    have hK : K.Nonempty := by
      exact ⟨i, mem_filter.2 ⟨hi, by rw [← him']; exact hlr i hi⟩⟩
    have hJsub : J ⊂ I := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, ?_⟩
        intro hEq
        have hmem : i ∈ J := hEq.symm ▸ hi
        simp only [J, mem_filter] at hmem
        exact (not_lt_of_ge (by rw [← him']; exact hlr i hi) hmem.2)
    have hactive_i : active I l r i = #K := by
      change
        #(I.filter (fun j => l j ≤ r i ∧ r i ≤ r j)) =
          #(I.filter (fun j => l j ≤ m))
      apply congrArg card
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨hj, hlj, hri⟩
        exact ⟨hj, by rw [← him']; exact hlj⟩
      · rintro ⟨hj, hlj⟩
        exact ⟨hj, by rw [him']; exact hlj, by rw [him']; exact hmin j hj⟩
    have hactive_mono : ∀ j ∈ J, active J l r j ≤ active I l r j := by
        intro j hj
        apply card_le_card
        intro k hk
        rcases mem_filter.1 hk with ⟨hkJ, hkact⟩
        exact mem_filter.2 ⟨(mem_filter.1 hkJ).1, hkact⟩
    have hchargeJ : ∀ j ∈ J,
          D + active J l r j ≤ #(A.filter (fun x => m < x) ∩ Icc (l j) (r j)) + 1 := by
        intro j hj
        have hjI : j ∈ I := (mem_filter.1 hj).1
        have hbase := hcharge j hjI
        have hEq :
            A.filter (fun x => m < x) ∩ Icc (l j) (r j) =
              A ∩ Icc (l j) (r j) := by
          ext x
          simp only [mem_inter, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨hxA, hxm⟩, hxl, hxr⟩
            exact ⟨hxA, hxl, hxr⟩
          · rintro ⟨hxA, hxl, hxr⟩
            exact ⟨⟨hxA, lt_of_lt_of_le (mem_filter.1 hj).2 hxl⟩, hxl, hxr⟩
        rw [hEq]
        exact (Nat.add_le_add_left (hactive_mono j hj) D).trans hbase
    by_cases hJ : J.Nonempty
    · have hind : #J + D ≤ #(A.filter (fun x => m < x)) + 1 := by
        exact
            ih J hJsub (A.filter (fun x => m < x)) hJ
              (fun k hk => hlr k (mem_filter.1 hk).1) hchargeJ
      have hA0 :
          #(A ∩ Icc (l i) m) ≥ D + #K - 1 := by
        have hc := hcharge i hi
        rw [hactive_i, him'] at hc
        omega
      have hA1 : #(A.filter (fun x => m < x)) ≥ #J + D - 1 := by
        omega
      have hdj : Disjoint (A ∩ Icc (l i) m) (A.filter (fun x => m < x)) := by
        rw [disjoint_left]
        intro x hx0 hx1
        exact (not_lt_of_ge (mem_Icc.1 (mem_inter.1 hx0).2).2) (mem_filter.1 hx1).2
      have hsubA :
          (A ∩ Icc (l i) m) ∪ A.filter (fun x => m < x) ⊆ A := by
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact (mem_inter.1 hx).1
        · exact (mem_filter.1 hx).1
      have hcardA :
          #(A ∩ Icc (l i) m) + #(A.filter (fun x => m < x)) ≤ #A := by
        rw [← card_union_of_disjoint hdj]
        exact card_le_card hsubA
      have hcardI : #I = #K + #J := by
        rw [hIK, card_union_of_disjoint hKJ]
      omega
    · have hJ0 : J = ∅ := not_nonempty_iff_eq_empty.mp hJ
      have hA0 :
          #(A ∩ Icc (l i) m) ≥ D + #K - 1 := by
        have hc := hcharge i hi
        rw [hactive_i, him'] at hc
        omega
      have hsubA : A ∩ Icc (l i) m ⊆ A := inter_subset_left
      have hcardA : #(A ∩ Icc (l i) m) ≤ #A := card_le_card hsubA
      have hcardI : #I = #K := by
        simp [hIK, hJ0]
      omega
  exact hP A hI hlr hcharge

private noncomputable def cycle_equiv {V : Type*} (σ : Perm V)
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C) :
    Fin #C ≃ {x // x ∈ C} := by
  let f : Fin #C → {x // x ∈ C} := fun i =>
    ⟨(σ ^ (i : ℕ)) c, hσ.1.mapsTo.perm_pow _ hc⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Fin.ext
      apply hσ.injOn_pow_apply hc
      · exact i.isLt
      · exact j.isLt
      · exact congrArg Subtype.val hij
    · intro x
      obtain ⟨n, hn, hpow⟩ := hσ.exists_pow_eq hc x.property
      refine ⟨⟨n, hn⟩, ?_⟩
      exact Subtype.ext hpow
  exact Equiv.ofBijective f hf

private theorem cycle_pow_lap {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C)
    (q : ℕ) (p : Fin #C) :
    (σ ^ (q * #C + (p : ℕ))) c = (σ ^ (p : ℕ)) c := by
  apply (hσ.pow_apply_eq_pow_apply hc).2
  simp

private theorem cycle_backwards {V : Type*} {σ : Perm V}
    (c : V) (r i : ℕ) (hi : i ≤ r) :
    (σ ^ (r - i)) c = (σ⁻¹ ^ i) ((σ ^ r) c) := by
  simp only [← zpow_natCast, zpow_sub, Int.ofNat_sub hi, inv_zpow]
  change (σ ^ (r : ℤ) * (σ ^ (i : ℤ))⁻¹) c =
    ((σ ^ (i : ℤ))⁻¹ * (σ ^ (r : ℤ))) c
  have hpow :
      σ ^ (r : ℤ) * (σ ^ (i : ℤ))⁻¹ =
        (σ ^ (i : ℤ))⁻¹ * σ ^ (r : ℤ) := by
    rw [← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
  exact congrArg (fun τ : Perm V => τ c) hpow

private theorem cycle_equiv_symm_apply {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c v : V} (hc : c ∈ C) (hv : v ∈ C) :
    (σ ^ ((cycle_equiv σ hσ hc).symm ⟨v, hv⟩ : ℕ)) c = v := by
  have h := (cycle_equiv σ hσ hc).apply_symm_apply (⟨v, hv⟩ : {x // x ∈ C})
  exact congrArg Subtype.val h

private theorem cycle_equiv_apply {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C)
    (p : Fin #C) :
    (cycle_equiv σ hσ hc p).val = (σ ^ (p : ℕ)) c := by
  rfl

private theorem cycle_prod_label {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C)
    {m : ℕ} (q : Fin m) (p : Fin #C) :
    (σ ^ (finProdFinEquiv (q, p) : ℕ)) c = (σ ^ (p : ℕ)) c := by
  simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using
    (cycle_pow_lap hσ hc q p)

private theorem cycle_period_add {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C)
    (n : ℕ) :
    (σ ^ (#C + n)) c = (σ ^ n) c := by
  apply (hσ.pow_apply_eq_pow_apply hc).2
  simp

private theorem cycle_label_pos {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C)
    {m : ℕ} (q : Fin m) (p : Fin #C) :
    (σ ^ (finProdFinEquiv (q, p) : ℕ)) c =
      (cycle_equiv σ hσ hc p).val := by
  rw [cycle_equiv_apply]
  exact cycle_prod_label hσ hc q p

private theorem cycle_short_injective {V : Type*} {σ : Perm V}
    {C : Finset V} (hσ : σ.IsCycleOn (C : Set V)) {c : V} (hc : c ∈ C)
    {u v : ℕ} (huv : u ≤ v) (hd : v - u < #C)
    (heq : (σ ^ u) c = (σ ^ v) c) : u = v := by
  have hmod := (hσ.pow_apply_eq_pow_apply hc).mp heq
  rw [Nat.modEq_iff_dvd] at hmod
  have hzero : v - u = 0 := by
    by_contra hn
    have hpos : 0 < v - u := Nat.pos_of_ne_zero hn
    have hmod' : (#C : ℤ) ∣ ((v - u : ℕ) : ℤ) := by
      simpa [Int.ofNat_sub huv] using hmod
    have hmodNat : #C ∣ v - u := by
      exact_mod_cast hmod'
    have hle : #C ≤ v - u := Nat.le_of_dvd hpos hmodNat
    omega
  exact Nat.le_antisymm huv (Nat.sub_eq_zero_iff_le.mp hzero)

theorem laps {σ : Perm V} {C : Finset V}
    (hσ : σ.IsCycleOn (C : Set V)) {a : ℕ}
      (ha : a < #C) {S A : Finset V} (hS : S ⊆ C) (hA : A ⊆ C) (hSne : S.Nonempty)
      (len : V → ℕ) (hlen : ∀ v ∈ S, 1 ≤ len v ∧ len v ≤ a) {D : ℕ} (hD : 1 ≤ D)
      (hcharge : ∀ x ∈ S,
        D + #(S.filter (fun v => x ∈ blk σ len v)) ≤ #(A ∩ blk σ len x) + 1) :
      #S + D ≤ #A + 1 := by
    classical
    obtain ⟨c, hcS⟩ := hSne
    have hcC : c ∈ C := hS hcS
    have hC : C.Nonempty := ⟨c, hcC⟩
    let N := #A + 1
    have hN : 0 < N := by simp [N]
    let e := cycle_equiv σ hσ hcC
    let labelAt : ℕ → V := fun n => (σ ^ n) c
    let lab : Fin (N * #C) → V := fun j => labelAt j.val
    let rr : Fin (N * #C) → ℕ := fun j => #C + j.val
    let ll : Fin (N * #C) → ℕ := fun j => rr j + 1 - len (lab j)
    let I : Finset (Fin (N * #C)) :=
      Finset.univ.filter (fun j => lab j ∈ S)
    let ww : Fin (N * #C) → ℕ := fun j =>
      #(S.filter (fun v => lab j ∈ blk σ len v))
    let Aidx := A.attach.product (Finset.univ : Finset (Fin (N + 1)))
    let apos : {x // x ∈ A} × Fin (N + 1) → ℕ := fun z =>
      (finProdFinEquiv
        (z.2, e.symm ⟨z.1.val, hA z.1.property⟩) : ℕ)
    let Aline : Finset ℕ := Aidx.image apos
    have hapos : Function.Injective apos := by
      intro z z' hz
      have hfin :
          finProdFinEquiv
              (z.2, e.symm ⟨z.1.val, hA z.1.property⟩) =
            finProdFinEquiv
              (z'.2, e.symm ⟨z'.1.val, hA z'.1.property⟩) := by
        apply Fin.ext
        exact hz
      have hp := congrArg Prod.snd (finProdFinEquiv.injective hfin)
      have hq := congrArg Prod.fst (finProdFinEquiv.injective hfin)
      have hsub :
          (⟨z.1.val, hA z.1.property⟩ : {x // x ∈ C}) =
            ⟨z'.1.val, hA z'.1.property⟩ :=
        e.symm.injective hp
      have hv : z.1.val = z'.1.val :=
        congrArg (fun y : {x // x ∈ C} => y.val) hsub
      have ha' : z.1 = z'.1 := Subtype.ext hv
      exact Prod.ext ha' hq
    have hAline_card : #Aline = (N + 1) * #A := by
      calc
        #Aline = #(Aidx.image apos) := rfl
        _ = #Aidx := card_image_of_injective _ hapos
        _ = (N + 1) * #A := by simp [Aidx, Nat.mul_comm]
    have hapos_label (z : {x // x ∈ A} × Fin (N + 1)) :
        labelAt (apos z) = z.1.val := by
      dsimp [labelAt, apos]
      rw [cycle_label_pos]
      exact congrArg Subtype.val (e.apply_symm_apply
        (⟨z.1.val, hA z.1.property⟩ : {x // x ∈ C}))
    have hlabC : ∀ j : Fin (N * #C), lab j ∈ C := by
      intro j
      exact hσ.1.mapsTo.perm_pow _ hcC
    have hI : I.Nonempty := by
      let q₀ : Fin N := ⟨0, hN⟩
      let p₀ := e.symm ⟨c, hcC⟩
      let j₀ : Fin (N * #C) := finProdFinEquiv (q₀, p₀)
      have hj₀ : j₀ ∈ I := by
        apply mem_filter.2
        constructor
        · exact mem_univ _
        · dsimp [j₀, lab, labelAt, p₀]
          rw [cycle_label_pos]
          change (e (e.symm ⟨c, hcC⟩)).val ∈ S
          rw [e.apply_symm_apply]
          exact hcS
      exact ⟨j₀, hj₀⟩
    have hAline_mem (u : ℕ) (hu : u < (N + 1) * #C)
        (huA : labelAt u ∈ A) : u ∈ Aline := by
      let uF : Fin ((N + 1) * #C) := ⟨u, hu⟩
      let qp := finProdFinEquiv.symm uF
      let av : {x // x ∈ A} := ⟨labelAt u, huA⟩
      have huq :
          (finProdFinEquiv (qp.1, qp.2) : ℕ) = u := by
        have h := finProdFinEquiv.apply_symm_apply uF
        exact congrArg (fun z : Fin ((N + 1) * #C) => (z : ℕ)) h
      have hlabel :
          labelAt u = (e qp.2).val := by
        rw [← huq]
        exact cycle_label_pos hσ hcC qp.1 qp.2
      have huC : labelAt u ∈ C := hσ.1.mapsTo.perm_pow u hcC
      have hsub :
          e qp.2 = (⟨labelAt u, huC⟩ : {x // x ∈ C}) :=
        Subtype.ext hlabel.symm
      have hp :
          e.symm (⟨labelAt u, huC⟩ : {x // x ∈ C}) = qp.2 := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact hsub.symm
      change u ∈ Aidx.image apos
      refine mem_image.2 ⟨(av, qp.1), ?_, ?_⟩
      · exact mem_product.2 ⟨mem_attach A av, mem_univ _⟩
      · dsimp [apos, av]
        rw [hp]
        exact huq
    have hcover : ∀ j ∈ I, active I ll rr j ≤ ww j := by
      intro j hj
      let Jj := I.filter (fun k => ll k ≤ rr j ∧ rr j ≤ rr k)
      let Tj := S.filter (fun v => lab j ∈ blk σ len v)
      have hJinj : Set.InjOn lab (Jj : Set (Fin (N * #C))) := by
        intro k hk k' hk' hkk'
        have hkJ : k ∈ Jj := hk
        have hk'J : k' ∈ Jj := hk'
        have hkI : k ∈ I := (mem_filter.1 hkJ).1
        have hk'I : k' ∈ I := (mem_filter.1 hk'J).1
        have hkcond := (mem_filter.1 hkJ).2
        have hk'cond := (mem_filter.1 hk'J).2
        have hkS : lab k ∈ S := (mem_filter.1 hkI).2
        have hk'S : lab k' ∈ S := (mem_filter.1 hk'I).2
        have hklen := (hlen (lab k) hkS).2
        have hk'len := (hlen (lab k') hk'S).2
        have hkdiff : rr k - rr j < #C := by
          dsimp [ll] at hkcond
          omega
        have hk'diff : rr k' - rr j < #C := by
          dsimp [ll] at hk'cond
          omega
        have hlabel (u : Fin (N * #C)) :
            labelAt (rr u) = lab u := by
          dsimp [rr, lab, labelAt]
          exact cycle_period_add hσ hcC u.val
        by_cases horder : rr k ≤ rr k'
        · have hd : rr k' - rr k < #C := by omega
          have heq : labelAt (rr k) = labelAt (rr k') := by
            rw [hlabel k, hlabel k']
            exact hkk'
          have huv : rr k = rr k' :=
            cycle_short_injective hσ hcC horder hd (by
              simpa [labelAt] using heq)
          apply Fin.ext
          dsimp [rr] at huv
          omega
        · have horder' : rr k' ≤ rr k := le_of_not_ge horder
          have hd : rr k - rr k' < #C := by omega
          have heq : labelAt (rr k') = labelAt (rr k) := by
            rw [hlabel k', hlabel k]
            exact hkk'.symm
          have huv : rr k' = rr k :=
            cycle_short_injective hσ hcC horder' hd (by
              simpa [labelAt] using heq)
          apply Fin.ext
          dsimp [rr] at huv
          omega
      have hJsub : Jj.image lab ⊆ Tj := by
        intro v hv
        obtain ⟨k, hkJ, rfl⟩ := mem_image.mp hv
        have hkI : k ∈ I := (mem_filter.1 hkJ).1
        have hkS : lab k ∈ S := (mem_filter.1 hkI).2
        have hkcond := (mem_filter.1 hkJ).2
        have hklen := (hlen (lab k) hkS).1
        have hkdiff : rr k - rr j < len (lab k) := by
          dsimp [ll] at hkcond
          omega
        have hback := cycle_backwards (σ := σ) c (rr k) (rr k - rr j)
          (Nat.sub_le _ _)
        have hsub : rr k - (rr k - rr j) = rr j := by
          omega
        have hlabel (u : Fin (N * #C)) :
            labelAt (rr u) = lab u := by
          dsimp [rr, lab, labelAt]
          exact cycle_period_add hσ hcC u.val
        rw [hsub] at hback
        have hblock : lab j ∈ blk σ len (lab k) := by
          apply mem_image.2
          exact ⟨rr k - rr j, mem_range.2 hkdiff, by
            have htarget :
                (σ⁻¹ ^ (rr k - rr j)) (lab k) = lab j := by
              rw [← hlabel k, ← hlabel j]
              exact hback.symm
            exact htarget⟩
        exact mem_filter.2 ⟨hkS, hblock⟩
      have hcard :
          #Jj = #(Jj.image lab) :=
        (card_image_of_injOn hJinj).symm
      have hww : ww j = #Tj := by
        rfl
      calc
        active I ll rr j = #Jj := by rfl
        _ = #(Jj.image lab) := hcard
        _ ≤ #Tj := card_le_card hJsub
        _ = ww j := hww.symm
    have hchargeLine : ∀ j ∈ I,
        D + ww j ≤ #(Aline ∩ Icc (ll j) (rr j)) + 1 := by
      intro j hj
      let x := lab j
      have hxS : x ∈ S := (mem_filter.1 hj).2
      have hxC : x ∈ C := hS hxS
      let g : ℕ → V := fun i => (σ⁻¹ ^ i) x
      let K := (range (len x)).filter (fun i => g i ∈ A)
      have hg : Set.InjOn g (K : Set ℕ) := by
        intro i hi i' hi' heq
        have hiR := (mem_filter.1 hi).1
        have hi'R := (mem_filter.1 hi').1
        have hiR' : i < len x := mem_range.1 hiR
        have hi'R' : i' < len x := mem_range.1 hi'R
        have hlenx := (hlen x hxS).2
        have hi_lt : i < #C := by omega
        have hi'_lt : i' < #C := by omega
        rcases le_total i i' with horder | horder
        · exact cycle_short_injective (σ := σ⁻¹) hσ.inv hxC horder
            (by omega) heq
        · exact cycle_short_injective (σ := σ⁻¹) (u := i') (v := i)
            hσ.inv hxC horder (by omega) heq.symm |>.symm
      have hKcard : #K = #(A ∩ blk σ len x) := by
        have hKimg : K.image g = A ∩ blk σ len x := by
          ext v
          constructor
          · intro hv
            obtain ⟨i, hiK, rfl⟩ := mem_image.mp hv
            exact mem_inter.2
              ⟨(mem_filter.1 hiK).2,
                mem_image.2 ⟨i, (mem_filter.1 hiK).1, rfl⟩⟩
          · intro hv
            have hvA := (mem_inter.1 hv).1
            obtain ⟨i, hiR, hgi⟩ := mem_image.mp (mem_inter.1 hv).2
            refine mem_image.2 ⟨i, mem_filter.2 ⟨hiR, ?_⟩, hgi⟩
            change (σ⁻¹ ^ i) x ∈ A
            rw [hgi]
            exact hvA
        calc
          #K = #(K.image g) := (card_image_of_injOn hg).symm
          _ = #(A ∩ blk σ len x) := congrArg card hKimg
      let φ : ℕ → ℕ := fun i => rr j - i
      have hφ : Set.InjOn φ (K : Set ℕ) := by
        intro i hi i' hi' heq
        have hiR := (mem_filter.1 hi).1
        have hi'R := (mem_filter.1 hi').1
        have hiR' : i < len x := mem_range.1 hiR
        have hi'R' : i' < len x := mem_range.1 hi'R
        have hlenx := (hlen x hxS).2
        have hi_le : i ≤ rr j := by
          dsimp [rr]
          omega
        have hi'_le : i' ≤ rr j := by
          dsimp [rr]
          omega
        dsimp [φ] at heq
        omega
      have hφsub : K.image φ ⊆ Aline ∩ Icc (ll j) (rr j) := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
        have hiR := (mem_filter.1 hi).1
        have hiR' : i < len x := mem_range.1 hiR
        have hiA : g i ∈ A := (mem_filter.1 hi).2
        have hlenx := hlen x hxS
        have hi_le : i ≤ rr j := by
          dsimp [rr]
          omega
        have hu_lt : rr j - i < (N + 1) * #C := by
          have hrrlt : rr j < (N + 1) * #C := by
            calc
              rr j = #C + j.val := rfl
              _ < #C + N * #C := Nat.add_lt_add_left j.isLt _
              _ = N * #C + #C := Nat.add_comm _ _
              _ = (N + 1) * #C := by
                simpa using (Nat.add_mul N 1 (#C)).symm
          exact lt_of_le_of_lt (Nat.sub_le _ _) hrrlt
        have hlabelj : labelAt (rr j) = lab j := by
          dsimp [rr, lab, labelAt]
          exact cycle_period_add hσ hcC j.val
        have hback := cycle_backwards (σ := σ) c (rr j) i hi_le
        have hposlabel : labelAt (rr j - i) = g i := by
          have hback' :
              labelAt (rr j - i) = (σ⁻¹ ^ i) (labelAt (rr j)) := by
            simpa [labelAt] using hback
          rw [hlabelj] at hback'
          simpa [g] using hback'
        have huA : labelAt (rr j - i) ∈ A := by
          rw [hposlabel]
          exact hiA
        have huLine : rr j - i ∈ Aline :=
          hAline_mem (rr j - i) hu_lt huA
        refine mem_inter.2 ⟨huLine, ?_⟩
        refine mem_Icc.2 ⟨?_, Nat.sub_le _ _⟩
        have hile : i + 1 ≤ len x := Nat.succ_le_iff.2 hiR'
        calc
          ll j = rr j + 1 - len (lab j) := rfl
          _ ≤ rr j + 1 - (i + 1) := Nat.sub_le_sub_left hile _
          _ = rr j - i := by omega
      have hUcard :
          #K ≤ #(Aline ∩ Icc (ll j) (rr j)) := by
        calc
          #K = #(K.image φ) := (card_image_of_injOn hφ).symm
          _ ≤ #(Aline ∩ Icc (ll j) (rr j)) := card_le_card hφsub
      have hABU :
          #(A ∩ blk σ len x) ≤ #(Aline ∩ Icc (ll j) (rr j)) := by
        rw [← hKcard]
        exact hUcard
      have hbase := hcharge x hxS
      dsimp [ww, x] at hbase ⊢
      exact hbase.trans (Nat.add_le_add_right hABU 1)
    have hIcard : #I = N * #S := by
      let Iidx := S.attach.product (Finset.univ : Finset (Fin N))
      let ipos : {x // x ∈ S} × Fin N → Fin (N * #C) := fun z =>
        finProdFinEquiv
          (z.2, e.symm ⟨z.1.val, hS z.1.property⟩)
      have hipos : Function.Injective ipos := by
        intro z z' hz
        have hp := congrArg Prod.snd (finProdFinEquiv.injective hz)
        have hq := congrArg Prod.fst (finProdFinEquiv.injective hz)
        have hsub :
            (⟨z.1.val, hS z.1.property⟩ : {x // x ∈ C}) =
              ⟨z'.1.val, hS z'.1.property⟩ :=
          e.symm.injective hp
        have hv : z.1.val = z'.1.val :=
          congrArg (fun y : {x // x ∈ C} => y.val) hsub
        exact Prod.ext (Subtype.ext hv) hq
      have hIeq : I = Iidx.image ipos := by
        ext j
        constructor
        · intro hj
          let qp := finProdFinEquiv.symm j
          let sv : {x // x ∈ S} := ⟨lab j, (mem_filter.1 hj).2⟩
          have hqpeq :
              (finProdFinEquiv (qp.1, qp.2) : ℕ) = j.val := by
            exact congrArg (fun z : Fin (N * #C) => (z : ℕ))
              (finProdFinEquiv.apply_symm_apply j)
          have hlabel :
              labelAt j.val = (e qp.2).val := by
            rw [← hqpeq]
            exact cycle_label_pos hσ hcC qp.1 qp.2
          have hsub :
              e qp.2 =
                (⟨lab j, hS (mem_filter.1 hj).2⟩ : {x // x ∈ C}) := by
            exact Subtype.ext hlabel.symm
          have hp :
              e.symm (⟨lab j, hS (mem_filter.1 hj).2⟩ : {x // x ∈ C}) =
                qp.2 := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact hsub.symm
          refine mem_image.2 ⟨(sv, qp.1), ?_, ?_⟩
          · exact mem_product.2 ⟨mem_attach _ _, mem_univ _⟩
          · dsimp [ipos, sv]
            rw [hp]
            exact finProdFinEquiv.apply_symm_apply j
        · intro hj
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
          apply mem_filter.2
          constructor
          · exact mem_univ _
          · dsimp [lab, ipos, labelAt]
            rw [cycle_label_pos]
            change
              (e (e.symm
                (⟨z.1.val, hS z.1.property⟩ : {x // x ∈ C}))).val ∈ S
            rw [e.apply_symm_apply]
            exact z.1.property
      calc
        #I = #(Iidx.image ipos) := congrArg card hIeq
        _ = #Iidx := card_image_of_injective _ hipos
        _ = N * #S := by simp [Iidx, Nat.mul_comm]
    have hlr : ∀ i ∈ I, ll i ≤ rr i := by
      intro i hi
      have hlen_i := (hlen (lab i) (mem_filter.1 hi).2).1
      dsimp [ll]
      omega
    have hww_le : ∀ i, ww i ≤ #S := by
      intro i
      dsimp [ww]
      exact card_le_card (filter_subset _ _)
    obtain ⟨K, hKsub, hKsep, hIsum, hKcharge⟩ :=
      interval_pack I Aline ll rr ww hI hD hlr hcover hchargeLine
    have hsumw : (∑ i ∈ K, ww i) ≤ #K * #S := by
      calc
        (∑ i ∈ K, ww i) ≤ ∑ i ∈ K, #S :=
          Finset.sum_le_sum (fun i hi => hww_le i)
        _ = #K * #S := by simp [Nat.mul_comm]
    have hsumA :
        (∑ i ∈ K, #(Aline ∩ Icc (ll i) (rr i))) ≤ #Aline := by
      let t : Fin (N * #C) → Finset ℕ :=
        fun i => Aline ∩ Icc (ll i) (rr i)
      have hpair : (↑K : Set (Fin (N * #C))).PairwiseDisjoint t := by
        intro i hi j hj hij
        change Disjoint (t i) (t j)
        rw [Finset.disjoint_left]
        intro u hui huj
        have hui' := (mem_inter.1 hui).2
        have huj' := (mem_inter.1 huj).2
        rcases hKsep hi hj hij with h | h
        · exact (not_lt_of_ge (mem_Icc.1 huj').1)
            (lt_of_le_of_lt (mem_Icc.1 hui').2 h)
        · exact (not_lt_of_ge (mem_Icc.1 hui').1)
            (lt_of_le_of_lt (mem_Icc.1 huj').2 h)
      have hsub : K.biUnion t ⊆ Aline := by
        intro u hu
        obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
        exact (mem_inter.1 hui).1
      calc
        (∑ i ∈ K, #(Aline ∩ Icc (ll i) (rr i))) =
            #(K.biUnion t) := by
              symm
              exact card_biUnion hpair
        _ ≤ #Aline := card_le_card hsub
    have hIle : #I ≤ #K * #S := hIsum.trans hsumw
    rw [hIcard] at hIle
    have hSpos : 0 < #S := card_pos.mpr ⟨c, hcS⟩
    have hKge : N ≤ #K :=
      Nat.le_of_mul_le_mul_right hIle hSpos
    have hmain : N * #S + #K * (D - 1) ≤ (N + 1) * #A := by
      have h := hKcharge.trans hsumA
      rw [hIcard, hAline_card] at h
      exact h
    have hprod : N * (D - 1) ≤ #K * (D - 1) :=
      Nat.mul_le_mul_right (D - 1) hKge
    have hstrong : N * #S + N * (D - 1) ≤ (N + 1) * #A :=
      (Nat.add_le_add_left hprod (N * #S)).trans hmain
    have hfactor :
        N * #S + N * (D - 1) = N * (#S + D - 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [hfactor] at hstrong
    by_contra hnot
    have hT : N + 1 ≤ #S + D := by
      dsimp [N]
      omega
    have hTminus : N ≤ #S + D - 1 := by omega
    have hNN : N * N ≤ N * (#S + D - 1) :=
      Nat.mul_le_mul_left N hTminus
    have hNNrhs : N * N ≤ (N + 1) * #A := hNN.trans hstrong
    have hstrict : (N + 1) * #A < N * N := by
      change (#A + 1 + 1) * #A < (#A + 1) * (#A + 1)
      calc
        (#A + 1 + 1) * #A =
            (#A + 1) * #A + #A := by
              rw [Nat.add_mul, Nat.one_mul]
        _ < (#A + 1) * #A + (#A + 1) :=
          Nat.add_lt_add_left (Nat.lt_succ_self #A) _
        _ = (#A + 1) * (#A + 1) := by
          rw [Nat.mul_succ]
    exact (Nat.not_lt_of_ge hNNrhs) hstrict
end Papers.arxiv_2612_09406
