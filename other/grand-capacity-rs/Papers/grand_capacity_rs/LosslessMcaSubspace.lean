module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.ZeroOodPairCA
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic

/-!
# Projective Subspace Counting and Subspace Correlated Agreement

Develops finite-field projective line and hyperplane counting (`projCount`, `projLines`,
`projHyperplanes`) and subspace correlated agreement (`HasSubspaceCA`) with simultaneous
interleaved list-size bounds.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Projective Counting Identities (`projCount`) -/

/-- Exact projective cardinality `N_d(q) = |P^{d-1}(F_q)| = sum_{i < d} q^i`. -/
@[expose] def projCount (q d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, q ^ i

lemma projCount_zero (q : ℕ) : projCount q 0 = 0 := by simp [projCount]
lemma projCount_one (q : ℕ) : projCount q 1 = 1 := by simp [projCount]
lemma projCount_two (q : ℕ) : projCount q 2 = q + 1 := by
  unfold projCount
  rw [Finset.sum_range_succ (fun i => q ^ i) 1, Finset.sum_range_one]
  simp [add_comm]

lemma projCount_succ (q d : ℕ) : projCount q (d + 1) = projCount q d + q ^ d := by
  unfold projCount; exact Finset.sum_range_succ _ _

lemma projCount_succ' (q d : ℕ) : projCount q (d + 1) = q * projCount q d + 1 := by
  unfold projCount
  rw [Finset.sum_range_succ', pow_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma mul_projCount_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    (q - 1) * projCount q d = q ^ d - 1 := by
  induction d with
  | zero => simp [projCount_zero]
  | succ d ih =>
    rw [projCount_succ, mul_add, ih]
    have hpow : 1 ≤ q ^ d := Nat.one_le_pow d q hq
    have hmul : (q - 1) * q ^ d = q ^ (d + 1) - q ^ d := by
      rw [pow_succ']
      zify [hq, (by exact Nat.le_mul_of_pos_left (q ^ d) hq : q ^ d ≤ q * q ^ d)]
      ring
    have hle : q ^ d ≤ q ^ (d + 1) := by rw [pow_succ']; exact Nat.le_mul_of_pos_left _ hq
    rw [hmul]; omega

/-! ## Section 2: Finite-Dimensional Subspace Counting over `F_q` -/

section ProjectiveSpaces

open Classical in
lemma card_field_ge_two {F : Type*} [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

/-- Canonical finite instance on `Submodule F V` when `[Fintype V]`. -/
@[instance_reducible, expose]
noncomputable def submoduleFintype (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    [Fintype V] : Fintype (Submodule F V) :=
  Fintype.ofInjective (fun s : Submodule F V => (s : Set V)) SetLike.coe_injective

/-- Finset of all 1-dimensional subspaces (projective points) of `V`. -/
@[expose]
noncomputable def projLines (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    [Fintype V] : Finset (Submodule F V) := by
  classical
  letI := submoduleFintype F V
  exact Finset.univ.filter fun ℓ : Submodule F V => Module.finrank F ℓ = 1

/-- Finset of all hyperplanes (`finrank H + 1 = finrank V`) of `V`. -/
@[expose]
noncomputable def projHyperplanes (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    [Fintype V] : Finset (Submodule F V) := by
  classical
  letI := submoduleFintype F V
  exact Finset.univ.filter fun H : Submodule F V => Module.finrank F H + 1 = Module.finrank F V

lemma mem_projLines {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (ℓ : Submodule F V) :
    ℓ ∈ projLines F V ↔ Module.finrank F ℓ = 1 := by
  classical
  unfold projLines
  simp

lemma mem_projHyperplanes {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] (H : Submodule F V) :
    H ∈ projHyperplanes F V ↔ Module.finrank F H + 1 = Module.finrank F V := by
  classical
  unfold projHyperplanes
  simp

variable {F : Type*} [Field F] [Fintype F]

open Classical in
lemma card_submodule_eq_pow {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (W : Submodule F V) :
    Fintype.card W = (Fintype.card F) ^ Module.finrank F W :=
  Module.card_eq_pow_finrank (K := F) (V := W)

/-- Exact count of 1-dimensional subspaces of `V`: `(projLines F V).card = projCount q (dim V)`. -/
theorem card_projLines_eq {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] :
    (projLines F V).card = projCount (Fintype.card F) (Module.finrank F V) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := card_field_ge_two
  let Vnz : Finset V := Finset.univ.filter fun v : V => v ≠ 0
  have hVnz_card : Vnz.card = q ^ Module.finrank F V - 1 := by
    have h0 : (0 : V) ∈ (Finset.univ : Finset V) := Finset.mem_univ 0
    have heq : Vnz = Finset.univ.erase (0 : V) := by
      ext v; simp [Vnz]
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := V)]
  let spanMap : V → Submodule F V := fun v => Submodule.span F {v}
  have hmaps : ∀ v ∈ Vnz, spanMap v ∈ projLines F V := by
    intro v hv
    rw [mem_projLines]
    exact finrank_span_singleton (Finset.mem_filter.mp hv).2
  have hfiber : ∀ ℓ ∈ projLines F V,
      (Vnz.filter fun v => spanMap v = ℓ).card = q - 1 := by
    intro ℓ hℓ
    have hℓ1 : Module.finrank F ℓ = 1 := (mem_projLines ℓ).mp hℓ
    have hset_eq : Vnz.filter (fun v => spanMap v = ℓ) =
        (Finset.univ.filter fun v : V => v ∈ ℓ ∧ v ≠ 0) := by
      ext v
      simp only [Vnz, spanMap, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv0, rfl⟩
        exact ⟨Submodule.subset_span (Set.mem_singleton v), hv0⟩
      · rintro ⟨hvℓ, hv0⟩
        refine ⟨hv0, ?_⟩
        apply Submodule.eq_of_le_of_finrank_eq
        · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvℓ)
        · rw [finrank_span_singleton hv0, hℓ1]
    rw [hset_eq]
    have hbij : (Finset.univ.filter fun v : V => v ∈ ℓ ∧ v ≠ 0).card =
        (Finset.univ.filter fun x : ℓ => x ≠ 0).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 =>
          (Finset.mem_filter.mp hv).2.2 (congrArg Subtype.val h0)⟩
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro x hx
        refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, fun h0 =>
          (Finset.mem_filter.mp hx).2 (Subtype.ext h0)⟩, rfl⟩
    rw [hbij]
    have heq0 : (Finset.univ.filter fun x : ℓ => x ≠ 0) = Finset.univ.erase (0 : ℓ) := by
      ext x; simp
    rw [heq0, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      card_submodule_eq_pow ℓ, hℓ1, pow_one]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := spanMap) (s := Vnz) (t :=
    projLines F V) hmaps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hVnz_card] at hsum
  have hmul : (q - 1) * (projLines F V).card = (q - 1) * projCount q (Module.finrank F V) := by
    rw [mul_projCount_eq_pow_sub_one (by omega), mul_comm, ← hsum]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul

omit [Fintype F] in
/-- Bijection `comap U.mkQ` between subspaces of `V ⧸ U` and subspaces of `V` containing `U`,
preserving codimension and shifting `finrank` by `finrank U`. -/
lemma finrank_comap_mkQ {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : Submodule F V) (K : Submodule F (V ⧸ U)) :
    Module.finrank F ↥(K.comap U.mkQ) = Module.finrank F K + Module.finrank F U := by
  let f : ↥(K.comap U.mkQ) →ₗ[F] K :=
    LinearMap.codRestrict K (U.mkQ.comp (K.comap U.mkQ).subtype) (fun x => x.2)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U y
    exact ⟨⟨v, hy⟩, rfl⟩
  have hrng : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_eq : Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
    let e : LinearMap.ker f ≃ₗ[F] U :=
      { toFun := fun x => ⟨x.1.1, by
          have hx := x.2
          rw [LinearMap.mem_ker] at hx
          have h0 : U.mkQ x.1.1 = 0 := congrArg Subtype.val hx
          exact (Submodule.Quotient.mk_eq_zero U).mp h0⟩
        invFun := fun u => ⟨⟨u.1, by
          change U.mkQ u.1 ∈ K
          have h0 : U.mkQ u.1 = 0 := (Submodule.Quotient.mk_eq_zero U).mpr u.2
          rw [h0]; exact K.zero_mem⟩, by
          rw [LinearMap.mem_ker]; apply Subtype.ext
          exact (Submodule.Quotient.mk_eq_zero U).mpr u.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrng, finrank_top, hker_eq] at hrk
  omega

open Classical in
/-- Exact count of hyperplanes of `V` containing a fixed `(d - 2)`-space `W`: `q + 1`. -/
theorem card_projHyperplanes_containing_codim2 {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (W : Submodule F V) (hW : Module.finrank F W + 2 = Module.finrank F V) :
    ((projHyperplanes F V).filter fun H => W ≤ H).card = Fintype.card F + 1 := by
  classical
  have hq_dim : Module.finrank F (V ⧸ W) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank W; omega
  rw [← projCount_two (Fintype.card F), ← hq_dim, ← card_projLines_eq (F := F) (V := V ⧸ W)]
  symm
  refine Finset.card_bij (fun (ℓ' : Submodule F (V ⧸ W)) _ => ℓ'.comap W.mkQ) ?_ ?_ ?_
  · intro ℓ' hℓ'
    have hℓ'1 : Module.finrank F ℓ' = 1 := (mem_projLines ℓ').mp hℓ'
    refine Finset.mem_filter.mpr ⟨(mem_projHyperplanes _).mpr ?_, ?_⟩
    · rw [finrank_comap_mkQ W ℓ', hℓ'1]; omega
    · intro x hx; change W.mkQ x ∈ ℓ'
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx]; exact ℓ'.zero_mem
  · intro ℓ₁ _ ℓ₂ _ heq
    ext y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W y
    exact SetLike.ext_iff.mp heq v
  · intro H hH
    have hH_dim : Module.finrank F H + 1 = Module.finrank F V :=
      (mem_projHyperplanes H).mp (Finset.mem_filter.mp hH).1
    have hWH : W ≤ H := (Finset.mem_filter.mp hH).2
    refine ⟨H.map W.mkQ, (mem_projLines _).mpr ?_, ?_⟩
    · have hcom : (H.map W.mkQ).comap W.mkQ = H := by
        rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hWH]
      have hfc := finrank_comap_mkQ W (H.map W.mkQ)
      rw [hcom] at hfc; omega
    · rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hWH]

end ProjectiveSpaces

/-! ## Section 3: Subspace Correlated Agreement and Subspace List Lemma -/

section SubspaceCA

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluation agreement count of `f : F[X]` with a word `v : D → F` on `D' ⊆ D.attach`. -/
@[expose] def agreeCountD {D : Finset F} (D' : Finset D) (v : D → F) (f : F[X]) : ℕ :=
  (D'.filter fun x => f.eval x.1 = v x).card

/-- A word `v : D → F` is `T`-close to `RS[D', K]`. -/
@[expose] def IsGoodWordD {D : Finset F} (D' : Finset D) (K T : ℕ) (v : D → F) : Prop :=
  ∃ f : F[X], f.natDegree < K ∧ T ≤ agreeCountD D' v f

lemma natDegree_finset_sum_lt {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) {K : ℕ} (hK : 0 < K) (h : ∀ i ∈ s, (f i).natDegree < K) :
    (∑ i ∈ s, f i).natDegree < K := by
  classical
  induction s using Finset.induction with
  | empty => simp [hK]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [Fintype F] in
lemma isGoodWordD_zero {D : Finset F} (D' : Finset D) {K T : ℕ}
    (hK : 1 ≤ K) (hT : T ≤ D'.card) :
    IsGoodWordD D' K T (0 : D → F) := by
  refine ⟨0, by simp; omega, ?_⟩
  unfold agreeCountD
  have hflt : (D'.filter fun x : D => (0 : F[X]).eval x.1 = (0 : D → F) x) = D' := by
    ext x; simp
  rw [hflt]; exact hT

omit [Fintype F] in
lemma isGoodWordD_smul {D : Finset F} (D' : Finset D) {K T : ℕ} {v : D → F} {c : F} (hc : c ≠ 0) :
    IsGoodWordD D' K T (c • v) ↔ IsGoodWordD D' K T v := by
  have hdir : ∀ {w : D → F} {a : F}, a ≠ 0 → IsGoodWordD D' K T w → IsGoodWordD D' K T (a • w) := by
    intro w a ha ⟨f, hf_deg, hf_ag⟩
    refine ⟨Polynomial.C a * f, lt_of_le_of_lt (Polynomial.natDegree_C_mul_le a f) hf_deg, ?_⟩
    refine le_trans hf_ag (Finset.card_le_card fun x hx => ?_)
    have hxD := (Finset.mem_filter.mp hx).1
    have hfx := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨hxD, ?_⟩
    simp [Polynomial.eval_mul, Polynomial.eval_C, hfx]
  constructor
  · intro h
    have h' := hdir (inv_ne_zero hc) h
    simpa [smul_smul, inv_mul_cancel₀ hc] using h'
  · exact hdir hc

/-- A subspace `W ≤ (D → F)` has correlated agreement on `D'` of size `≥ T` via a linear map
`φ : W →ₗ[F] F[X]` of degree `< K`. -/
@[expose]
def HasSubspaceCA {D : Finset F} (D' : Finset D) (K T : ℕ) (W : Submodule F (D → F)) : Prop :=
  ∃ (S : Finset D), S ⊆ D' ∧ T ≤ S.card ∧ ∃ φ : W →ₗ[F] F[X],
    (∀ w : W, (φ w).natDegree < K) ∧ ∀ (w : W), ∀ x ∈ S, (φ w).eval x.1 = w.1 x

omit [Fintype F] [DecidableEq F] in
/-- Monotonicity: if `W₁ ≤ W₂` and `W₂` has CA on `D'`, then `W₁` has CA on `D'`. -/
lemma hasSubspaceCA_of_le {D : Finset F} {D' : Finset D} {K T : ℕ} {W₁ W₂ : Submodule F (D → F)}
    (hle : W₁ ≤ W₂) (h2 : HasSubspaceCA D' K T W₂) : HasSubspaceCA D' K T W₁ := by
  obtain ⟨S, hSD, hST, φ, hdeg, hag⟩ := h2
  refine ⟨S, hSD, hST, φ.comp (Submodule.inclusion hle),
    fun w => hdeg ⟨w.1, hle w.2⟩, fun w x hx => hag ⟨w.1, hle w.2⟩ x hx⟩

omit [Fintype F] in
/-- A 1D subspace `ℓ` is good on `D'` iff it has a nonzero `T`-close vector (equivalently CA). -/
lemma hasSubspaceCA_iff_isGoodLine {D : Finset F} {D' : Finset D} {K T : ℕ}
    {ℓ : Submodule F (D → F)} (hℓ : Module.finrank F ℓ = 1) :
    HasSubspaceCA D' K T ℓ ↔ ∃ v ∈ ℓ, v ≠ 0 ∧ IsGoodWordD D' K T v := by
  constructor
  · rintro ⟨S, hSD, hST, φ, hdeg, hag⟩
    obtain ⟨w, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F ℓ)
    refine ⟨w.1, w.2, fun h0 => hw0 (Subtype.ext h0), φ w, hdeg w, ?_⟩
    exact le_trans hST (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨hSD hx, hag w x hx⟩)
  · rintro ⟨v, hvℓ, hv0, f, hf_deg, hf_ag⟩
    have hspan : Submodule.span F {v} = ℓ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvℓ))
        (by rw [finrank_span_singleton hv0, hℓ])
    let e : F ≃ₗ[F] ℓ :=
      LinearEquiv.ofBijective
        (LinearMap.codRestrict ℓ (LinearMap.toSpanSingleton F (D → F) v)
          (fun c => ℓ.smul_mem c hvℓ))
        ⟨fun c₁ c₂ h => by
          have hv_eq : c₁ • v = c₂ • v := congrArg Subtype.val h
          exact smul_left_injective F hv0 hv_eq,
         fun w => by
          have hw_sp : w.1 ∈ Submodule.span F {v} := by rw [hspan]; exact w.2
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_sp
          exact ⟨c, Subtype.ext hc⟩⟩
    let φ : ℓ →ₗ[F] F[X] :=
      (LinearMap.toSpanSingleton F F[X] f).comp e.symm.toLinearMap
    refine ⟨D'.filter fun x => f.eval x.1 = v x, Finset.filter_subset _ _, hf_ag, φ, ?_, ?_⟩
    · intro w
      change ((e.symm w) • f).natDegree < K
      rw [← Polynomial.C_mul']
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hf_deg
    · intro w x hx
      have hfx : f.eval x.1 = v x := (Finset.mem_filter.mp hx).2
      have hw_eq : (e.symm w) • v = w.1 := congrArg Subtype.val (e.apply_symm_apply w)
      change ((e.symm w) • f).eval x.1 = w.1 x
      rw [← Polynomial.C_mul', Polynomial.eval_mul, Polynomial.eval_C, hfx, ← hw_eq]
      rfl

omit [Fintype F] [DecidableEq F] in
/-- Equivalence between `HasSubspaceCA` on `D.attach` for `span(u)` and `HasCA D K T u`. -/
lemma hasSubspaceCA_range_iff_hasCA {m : ℕ} (D : Finset F) {K T : ℕ} (hK : 1 ≤ K) (hKT : K ≤ T)
    (u : Fin m → F → F) :
    let Tu : (Fin m → F) →ₗ[F] (D → F) :=
      { toFun := fun r x => ∑ i : Fin m, r i * u i x.1
        map_add' := fun r₁ r₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c r => by ext x; simp [mul_assoc, Finset.mul_sum] }
    HasSubspaceCA D.attach K T (LinearMap.range Tu) ↔ HasCA D K T u := by
  classical
  intro Tu
  constructor
  · rintro ⟨S, _, hST, φ, hdeg, hag⟩
    let S_F : Finset F := S.image Subtype.val
    have hSF_sub : S_F ⊆ D := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩; exact hx'
    have hSF_card : S_F.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    let ei : Fin m → LinearMap.range Tu := fun i =>
      ⟨Tu (Pi.single (M := fun _ => F) i 1), ⟨Pi.single (M := fun _ => F) i 1, rfl⟩⟩
    have hei_val : ∀ i (x : D), (ei i).1 x = u i x.1 := by
      intro i x
      change ∑ j : Fin m, (Pi.single (M := fun _ => F) i (1 : F) j) * u j x.1 = u i x.1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    refine ⟨S_F, hSF_sub, by omega, fun i => φ (ei i), fun i => hdeg (ei i), fun i x hx => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨x', hx'S, rfl⟩
    rw [hag (ei i) x' hx'S, hei_val i x']
  · rintro ⟨S_F, hSF_sub, hSF_T, f, hf_deg, hf_ag⟩
    let S : Finset D := D.attach.filter fun x => x.1 ∈ S_F
    have hS_card : S.card = S_F.card := by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hSF_sub hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩)
    let Ψ : (Fin m → F) →ₗ[F] F[X] :=
      { toFun := fun r => ∑ i : Fin m, Polynomial.C (r i) * f i
        map_add' := fun r₁ r₂ => by simp [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c r => by
          simp [map_mul, mul_assoc, Finset.mul_sum, Polynomial.smul_eq_C_mul] }
    have hΨ_deg : ∀ r : Fin m → F, (Ψ r).natDegree < K := fun r =>
      natDegree_finset_sum_lt Finset.univ (fun i => Polynomial.C (r i) * f i) hK
        (fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hf_deg i))
    have hΨ_eval : ∀ r (x : D), x ∈ S → (Ψ r).eval x.1 = Tu r x := by
      intro r x hx
      have hxSF : x.1 ∈ S_F := (Finset.mem_filter.mp hx).2
      change (Polynomial.evalRingHom x.1) (∑ i : Fin m, Polynomial.C (r i) * f i) =
        ∑ i : Fin m, r i * u i x.1
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hf_ag i x.1 hxSF]
    have hker_le : LinearMap.ker Tu ≤ LinearMap.ker Ψ := by
      intro r hr
      rw [LinearMap.mem_ker] at hr ⊢
      by_contra hne
      have hsub : S_F ⊆ (Ψ r).roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        have hxS : (⟨x, hSF_sub hx⟩ : D) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩
        rw [hΨ_eval r ⟨x, hSF_sub hx⟩ hxS, hr]; rfl
      have hle := le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
      have hlt := hΨ_deg r
      omega
    let φ : LinearMap.range Tu →ₗ[F] F[X] :=
      (Submodule.liftQ (LinearMap.ker Tu) Ψ hker_le).comp
        (LinearMap.quotKerEquivRange Tu).symm.toLinearMap
    have hφ_apply : ∀ r : Fin m → F, φ ⟨Tu r, ⟨r, rfl⟩⟩ = Ψ r := by
      intro r
      change Submodule.liftQ (LinearMap.ker Tu) Ψ hker_le
        ((LinearMap.quotKerEquivRange Tu).symm ⟨Tu r, ⟨r, rfl⟩⟩) = Ψ r
      have hinv : (LinearMap.quotKerEquivRange Tu).symm ⟨Tu r, ⟨r, rfl⟩⟩ =
          Submodule.Quotient.mk r := by
        apply (LinearMap.quotKerEquivRange Tu).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      rw [hinv]; rfl
    refine ⟨S, Finset.filter_subset _ _, by omega, φ, ?_, ?_⟩
    · rintro ⟨_, r, rfl⟩; rw [hφ_apply r]; exact hΨ_deg r
    · rintro ⟨_, r, rfl⟩ x hx; rw [hφ_apply r]; exact hΨ_eval r x hx

open Classical in
/-- **Subspace List Lemma (`subspace_ca_repr_card_le`):**
Assuming scalar list bound `L` on `D` and `L * (L + 1) / 2 < q`, any finite set `Φ` of
correlated codeword representations `φ : W →ₗ[F] F[X]` on a subspace `W ≤ (D → F)`
satisfies `Φ.card ≤ L`. -/
theorem subspace_ca_repr_card_le {D : Finset F} {K T L : ℕ}
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (W : Submodule F (D → F))
    (Φ : Finset (W →ₗ[F] F[X]))
    (hΦ : ∀ φ ∈ Φ, (∀ w : W, (φ w).natDegree < K) ∧
      T ≤ (D.attach.filter fun x : D => ∀ w : W, (φ w).eval x.1 = w.1 x).card) :
    Φ.card ≤ L := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Φ₀, hΦ₀_sub, hΦ₀_card⟩ := Finset.exists_subset_card_eq (by omega : L + 1 ≤ Φ.card)
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  let pairs := Φ₀.powersetCard 2
  have hpairs_card : pairs.card = L * (L + 1) / 2 := by
    rw [Finset.card_powersetCard, hΦ₀_card, Nat.choose_two_right]
    simp [Nat.mul_comm]
  let badW : Finset W := pairs.biUnion fun s =>
    Finset.univ.filter fun w : W => ∃ φ₁ ∈ s, ∃ φ₂ ∈ s, φ₁ ≠ φ₂ ∧ φ₁ w = φ₂ w
  have hbad_pair : ∀ s ∈ pairs,
      (Finset.univ.filter fun w : W => ∃ φ₁ ∈ s, ∃ φ₂ ∈ s, φ₁ ≠ φ₂ ∧ φ₁ w = φ₂ w).card * q ≤
        Fintype.card W := by
    intro s hs
    obtain ⟨φ₁, φ₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    let K_ker : Submodule F W := LinearMap.ker (φ₁ - φ₂)
    have hK_lt : K_ker < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hne
      refine LinearMap.ext fun w => ?_
      have hw : φ₁ w - φ₂ w = 0 := by
        have hwK : w ∈ K_ker := by rw [htop]; trivial
        exact hwK
      exact sub_eq_zero.mp hw
    have hK_dim : Module.finrank F K_ker + 1 ≤ Module.finrank F W := by
      have hlt : Module.finrank F K_ker < Module.finrank F (⊤ : Submodule F W) :=
        Submodule.finrank_lt_finrank_of_lt hK_lt
      rw [finrank_top] at hlt; omega
    have hsub_ker : (Finset.univ.filter fun w : W =>
        ∃ a ∈ ({φ₁, φ₂} : Finset _), ∃ b ∈ ({φ₁, φ₂} : Finset _), a ≠ b ∧ a w = b w) ⊆
        Finset.univ.filter fun w : W => w ∈ K_ker := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨a, ha, b, hb, hab, heq⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      change φ₁ w - φ₂ w = 0
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact sub_eq_zero.mpr heq
      · exact sub_eq_zero.mpr heq.symm
      · exact (hab rfl).elim
    have hker_card : (Finset.univ.filter fun w : W => w ∈ K_ker).card = Fintype.card K_ker := by
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    calc _ ≤ Fintype.card K_ker * q :=
      Nat.mul_le_mul_right q (hker_card ▸ Finset.card_le_card hsub_ker)
      _ = q ^ (Module.finrank F K_ker + 1) := by
          rw [Module.card_eq_pow_finrank (K := F) (V := K_ker), pow_succ]
      _ ≤ q ^ Module.finrank F W := Nat.pow_le_pow_right hq_pos hK_dim
      _ = Fintype.card W := (Module.card_eq_pow_finrank (K := F) (V := W)).symm
  have hbad_lt : badW.card < Fintype.card W := by
    have h1 : badW.card * q ≤ pairs.card * Fintype.card W := by
      calc badW.card * q
          ≤ (∑ s ∈ pairs, (Finset.univ.filter fun w : W =>
              ∃ φ₁ ∈ s, ∃ φ₂ ∈ s, φ₁ ≠ φ₂ ∧ φ₁ w = φ₂ w).card) * q :=
            Nat.mul_le_mul_right q Finset.card_biUnion_le
        _ = ∑ s ∈ pairs, (Finset.univ.filter fun w : W =>
              ∃ φ₁ ∈ s, ∃ φ₂ ∈ s, φ₁ ≠ φ₂ ∧ φ₁ w = φ₂ w).card * q := Finset.sum_mul _ _ _
        _ ≤ ∑ _s ∈ pairs, Fintype.card W := Finset.sum_le_sum hbad_pair
        _ = pairs.card * Fintype.card W := by rw [Finset.sum_const, smul_eq_mul]
    have hW_pos : 0 < Fintype.card W := Fintype.card_pos
    have h2 : pairs.card * Fintype.card W < q * Fintype.card W := by
      rw [hpairs_card]; exact Nat.mul_lt_mul_of_pos_right hL2 hW_pos
    have h3 : badW.card * q < Fintype.card W * q := by
      rw [mul_comm q] at h2; exact lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  obtain ⟨w₀, hw₀_not⟩ : ∃ w₀ : W, w₀ ∉ badW := by
    by_contra hall; push Not at hall
    have : Finset.univ ⊆ badW := fun w _ => hall w
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this; omega
  have hinj_w₀ : Set.InjOn (fun φ : W →ₗ[F] F[X] => φ w₀) (Φ₀ : Set (W →ₗ[F] F[X])) := by
    intro φ₁ h₁ φ₂ h₂ heq
    by_contra hne
    apply hw₀_not
    refine Finset.mem_biUnion.mpr ⟨{φ₁, φ₂}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ₁, Finset.mem_insert_self _ _, φ₂,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, heq⟩⟩
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  let u₀ : F → F := fun x => if hx : x ∈ D then w₀.1 ⟨x, hx⟩ else 0
  let S_list : Finset F[X] := Φ₀.image fun φ => φ w₀
  have hS_list_card : S_list.card = L + 1 := by
    rw [Finset.card_image_of_injOn hinj_w₀, hΦ₀_card]
  have hS_list_mem : ∀ f ∈ S_list, f ∈ rsList D K T u₀ := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨φ, hφ, rfl⟩
    have hφ_prop := hΦ φ (hΦ₀_sub hφ)
    refine ⟨hφ_prop.1 w₀, ?_⟩
    refine le_trans hφ_prop.2 ?_
    have hcard_img : ((D.attach.filter fun x => ∀ w : W, (φ w).eval x.1 =
      w.1 x).image Subtype.val).card =
        (D.attach.filter fun x => ∀ w : W, (φ w).eval x.1 = w.1 x).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hcard_img]
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨⟨x', hx'⟩, hflt, rfl⟩
    refine Finset.mem_filter.mpr ⟨hx', ?_⟩
    simp only [u₀, dite_eq_left hx']
    exact (Finset.mem_filter.mp hflt).2 w₀
  have hle := hL_bound u₀ S_list hS_list_mem
  omega

/-- **Interleaved RS List Decoding (`interleavedList_card_le`):**
For any `m`-tuple of words `u : Fin m → F → F`, any finite set `S` of `m`-tuples `f : Fin m → F[X]`
of degree `< K` agreeing simultaneously with `u` on `≥ T` points of `D` satisfies `S.card ≤ L`. -/
theorem interleavedList_card_le {m : ℕ} (D : Finset F) {K T L : ℕ} (hK : 1 ≤ K)
    (hL_bound : ∀ (u : F → F) (S : Finset F[X]), (∀ f ∈ S, f ∈ rsList D K T u) → S.card ≤ L)
    (hL2 : L * (L + 1) / 2 < Fintype.card F)
    (u : Fin m → F → F)
    (S : Finset (Fin m → F[X]))
    (hS : ∀ f ∈ S, (∀ i, (f i).natDegree < K) ∧
      T ≤ (D.filter fun x => ∀ i, (f i).eval x = u i x).card) :
    S.card ≤ L := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (by omega : L + 1 ≤ S.card)
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  let pairs := S₀.powersetCard 2
  have hpairs_card : pairs.card = L * (L + 1) / 2 := by
    rw [Finset.card_powersetCard, hS₀_card, Nat.choose_two_right]; simp [Nat.mul_comm]
  let evalLin : (Fin m → F[X]) → ((Fin m → F) →ₗ[F] F[X]) := fun f =>
    { toFun := fun r => ∑ i : Fin m, Polynomial.C (r i) * f i
      map_add' := fun r₁ r₂ => by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        simp [map_mul, mul_assoc, Finset.mul_sum, Polynomial.smul_eq_C_mul] }
  let badR : Finset (Fin m → F) := pairs.biUnion fun s =>
    Finset.univ.filter fun r : Fin m →
      F => ∃ f₁ ∈ s, ∃ f₂ ∈ s, f₁ ≠ f₂ ∧ evalLin f₁ r = evalLin f₂ r
  have hbad_pair : ∀ s ∈ pairs,
      (Finset.univ.filter fun r : Fin m → F =>
        ∃ f₁ ∈ s, ∃ f₂ ∈ s, f₁ ≠ f₂ ∧ evalLin f₁ r = evalLin f₂ r).card * q ≤
        Fintype.card (Fin m → F) := by
    intro s hs
    obtain ⟨f₁, f₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    let K_ker : Submodule F (Fin m → F) := LinearMap.ker (evalLin f₁ - evalLin f₂)
    have hK_lt : K_ker < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hne; funext i
      have hi : Pi.single (M := fun _ => F) i (1 : F) ∈ K_ker := by rw [htop]; trivial
      have h0 : evalLin f₁ (Pi.single (M := fun _ => F) i 1) = evalLin f₂ (Pi.single (M :=
        fun _ => F) i 1) :=
        sub_eq_zero.mp hi
      have hev : ∀ f : Fin m → F[X], evalLin f (Pi.single (M := fun _ => F) i 1) = f i := by
        intro f; change ∑ j : Fin m, Polynomial.C (Pi.single (M :=
          fun _ => F) i (1 : F) j) * f j = f i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rwa [hev, hev] at h0
    have hK_dim : Module.finrank F K_ker + 1 ≤ Module.finrank F (Fin m → F) := by
      have hlt : Module.finrank F K_ker < Module.finrank F (⊤ : Submodule F (Fin m → F)) :=
        Submodule.finrank_lt_finrank_of_lt hK_lt
      rw [finrank_top] at hlt; omega
    have hsub_ker : (Finset.univ.filter fun r : Fin m → F =>
        ∃ a ∈ ({f₁, f₂} : Finset _), ∃ b ∈ ({f₁, f₂} : Finset _), a ≠ b ∧
          evalLin a r = evalLin b r) ⊆
        Finset.univ.filter fun r : Fin m → F => r ∈ K_ker := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hr).2 with ⟨a, ha, b, hb, hab, heq⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      change evalLin f₁ r - evalLin f₂ r = 0
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact sub_eq_zero.mpr heq
      · exact sub_eq_zero.mpr heq.symm
      · exact (hab rfl).elim
    have hker_card : (Finset.univ.filter fun r : Fin m →
      F => r ∈ K_ker).card = Fintype.card K_ker := by
      refine Finset.card_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    calc _ ≤ Fintype.card K_ker * q :=
      Nat.mul_le_mul_right q (hker_card ▸ Finset.card_le_card hsub_ker)
      _ = q ^ (Module.finrank F K_ker + 1) := by
          rw [Module.card_eq_pow_finrank (K := F) (V := K_ker), pow_succ]
      _ ≤ q ^ Module.finrank F (Fin m → F) := Nat.pow_le_pow_right hq_pos hK_dim
      _ = Fintype.card (Fin m → F) := (Module.card_eq_pow_finrank (K := F) (V := Fin m → F)).symm
  have hbad_lt : badR.card < Fintype.card (Fin m → F) := by
    have h1 : badR.card * q ≤ pairs.card * Fintype.card (Fin m → F) := by
      calc badR.card * q
          ≤ (∑ s ∈ pairs, (Finset.univ.filter fun r : Fin m → F =>
              ∃ f₁ ∈ s, ∃ f₂ ∈ s, f₁ ≠ f₂ ∧ evalLin f₁ r = evalLin f₂ r).card) * q :=
            Nat.mul_le_mul_right q Finset.card_biUnion_le
        _ = ∑ s ∈ pairs, (Finset.univ.filter fun r : Fin m → F =>
              ∃ f₁ ∈ s, ∃ f₂ ∈ s, f₁ ≠ f₂ ∧ evalLin f₁ r = evalLin f₂ r).card * q :=
                Finset.sum_mul _ _ _
        _ ≤ ∑ _s ∈ pairs, Fintype.card (Fin m → F) := Finset.sum_le_sum hbad_pair
        _ = pairs.card * Fintype.card (Fin m → F) := by rw [Finset.sum_const, smul_eq_mul]
    have hR_pos : 0 < Fintype.card (Fin m → F) := Fintype.card_pos
    have h2 : pairs.card * Fintype.card (Fin m → F) < q * Fintype.card (Fin m → F) := by
      rw [hpairs_card]; exact Nat.mul_lt_mul_of_pos_right hL2 hR_pos
    have h3 : badR.card * q < Fintype.card (Fin m → F) * q := by
      rw [mul_comm q] at h2; exact lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m → F, r₀ ∉ badR := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (fun r _ => hall r : Finset.univ ⊆ badR)
    rw [Finset.card_univ] at this; omega
  have hinj_r₀ : Set.InjOn (fun f => evalLin f r₀) (S₀ : Set (Fin m → F[X])) := by
    intro f₁ h₁ f₂ h₂ heq
    by_contra hne
    apply hr₀
    refine Finset.mem_biUnion.mpr ⟨{f₁, f₂}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, Finset.mem_insert_self _ _, f₂,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, heq⟩⟩
    intro x hx; rw [Finset.mem_insert,
      Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  let u_r : F → F := fun x => ∑ i : Fin m, r₀ i * u i x
  let S_list := S₀.image (fun f => evalLin f r₀)
  have hS_list_card : S_list.card = L + 1 := by rw [Finset.card_image_of_injOn hinj_r₀, hS₀_card]
  have hS_list_mem : ∀ g ∈ S_list, g ∈ rsList D K T u_r := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    have hf_prop := hS f (hS₀_sub hf)
    refine ⟨?_, ?_⟩
    · exact natDegree_finset_sum_lt Finset.univ (fun i => Polynomial.C (r₀ i) * f i) hK
        (fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hf_prop.1 i))
    · refine le_trans hf_prop.2 (Finset.card_le_card fun x hx => ?_)
      have hxD := (Finset.mem_filter.mp hx).1
      have hfx := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hxD, ?_⟩
      change (Polynomial.evalRingHom x) (∑ i : Fin m, Polynomial.C (r₀ i) * f i) =
        ∑ i : Fin m, r₀ i * u i x
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hfx i]
  have hle := hL_bound u_r S_list hS_list_mem
  omega

end SubspaceCA

end Papers.grand_capacity_rs
