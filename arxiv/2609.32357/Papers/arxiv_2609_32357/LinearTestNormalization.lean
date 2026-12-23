/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.SystematicCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-! # From linear local views to bounded-support parity tests

A rejected local view is outside the projection of the code and hence
has a separating linear equation. Testing all the resulting parity
supports preserves completeness and controls degree and rejection.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open BooleanFunction
open scoped BigOperators

/-- Evaluate the homogeneous parity equation on the displayed support. -/
def paritySum {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Bool) : ZMod 2 :=
  ∑ i ∈ S, boolEquivZMod2 (w i)

/-- The sum of the indicator bits is the field value of the parity test. -/
theorem paritySum_eq_sum_indicator {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Bool) :
    paritySum S w = ∑ i ∈ S, if w i then (1 : ZMod 2) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  cases w i <;> rfl

private theorem functional_eq_support {n : ℕ} (S : Finset (Fin n))
    (f : (↥S → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ Q ⊆ S, ∀ w : Fin n → ZMod 2, f (fun i => w i.val) = ∑ i ∈ Q, w i := by
  classical
  let e : ↥S ↪ Fin n := Function.Embedding.subtype _
  let A := Finset.univ.filter fun i : ↥S => f (Pi.single i 1) = 1
  refine ⟨A.map e, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact i.property
  · intro w
    have hw : (∑ i : ↥S, w i.val • Pi.single i (1 : ZMod 2)) = fun i => w i.val := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [(Ne.symm hji)]
      · simp
    calc
      _ = f (∑ i : ↥S, w i.val • Pi.single i (1 : ZMod 2)) :=
        congrArg f hw.symm
      _ = ∑ i : ↥S, w i.val * f (Pi.single i 1) := by
        simp [smul_eq_mul]
      _ = ∑ i ∈ A.map e, w i := by
        simp only [Finset.sum_map, A, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        change w j.val * f (Pi.single j 1) = if f (Pi.single j 1) = 1 then w j.val else 0
        generalize f (Pi.single j 1) = a
        have htwo : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases htwo a with rfl | rfl <;> simp

/-- If a local view is rejected but all codewords pass, some nonempty parity support in
this view holds on every codeword and rejects the tested word. -/
theorem exists_separating_parity_support {n k : ℕ} (C : BinaryCode n k)
    (P : TauCeti.LinearCode (ZMod 2) (Fin n))
    (hP : ∀ w, w ∈ Set.range C.encode ↔ boolFunEquivZMod2 (Fin n) w ∈ P)
    (t : BinaryLocalTest n) (ht : ∀ σ, t.Accepts (C.encode σ))
    {w : Fin n → Bool} (hw : ¬ t.Accepts w) :
    ∃ Q ⊆ t.scope, Q.Nonempty ∧ (∀ σ, paritySum Q (C.encode σ) = 0) ∧ paritySum Q w ≠ 0 := by
  classical
  let res : (Fin n → ZMod 2) →ₗ[ZMod 2] (↥t.scope → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val
  have hlocal : res (boolFunEquivZMod2 (Fin n) w) ∉ P.map res := by
    rintro ⟨u, hu, he⟩
    let v := (boolFunEquivZMod2 (Fin n)).symm u
    have hv : boolFunEquivZMod2 (Fin n) v ∈ P := by
      change boolFunEquivZMod2 (Fin n) ((boolFunEquivZMod2 (Fin n)).symm u) ∈ P
      rw [Equiv.apply_symm_apply]
      exact hu
    obtain ⟨σ, hσ⟩ := (hP v).mpr hv
    have hvw : (fun i : ↥t.scope => v i.val) = (fun i : ↥t.scope => w i.val) := by
      funext i
      apply boolEquivZMod2.injective
      have hei := congrFun he i
      change u i.val = boolFunEquivZMod2 (Fin n) w i.val at hei
      have hvi : boolEquivZMod2 (v i.val) = u i.val := by
        change boolFunEquivZMod2 (Fin n) v i.val = u i.val
        rw [Equiv.apply_symm_apply]
      exact hvi.trans hei
    apply hw
    rw [BinaryLocalTest.Accepts, ← hvw, ← hσ]
    exact ht σ
  obtain ⟨f, hf, hvanish⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hlocal inferInstance
  obtain ⟨Q, hQS, hQ⟩ := functional_eq_support t.scope f
  have hpar (v : Fin n → Bool) : f (res (boolFunEquivZMod2 (Fin n) v)) = paritySum Q v := by
    have hr : res (boolFunEquivZMod2 (Fin n) v) =
        fun i : ↥t.scope => boolFunEquivZMod2 (Fin n) v i.val := by
      funext i
      exact LinearMap.funLeft_apply (ZMod 2) (ZMod 2) Subtype.val _ i
    rw [hr]
    exact hQ (boolFunEquivZMod2 (Fin n) v)
  have hbad : paritySum Q w ≠ 0 := hpar w ▸ hf
  refine ⟨Q, hQS, ?_, fun σ => ?_, hbad⟩
  · by_contra! h
    exact hbad (by simp only [h, paritySum, Finset.sum_empty])
  · have hmem : res (boolFunEquivZMod2 (Fin n) (C.encode σ)) ∈ P.map res :=
      ⟨_, (hP _).mp ⟨σ, rfl⟩, rfl⟩
    have he : f (res (boolFunEquivZMod2 (Fin n) (C.encode σ))) ∈ (P.map res).map f :=
      ⟨_, hmem, rfl⟩
    rw [hvanish, Submodule.mem_bot] at he
    rw [← hpar]
    exact he

/-- All nonempty homogeneous parity supports in a local test that every codeword obeys. -/
def validParitySupports {n k : ℕ} (C : BinaryCode n k) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  S.powerset.filter fun Q => Q.Nonempty ∧ ∀ σ, paritySum Q (C.encode σ) = 0

/-- A candidate parity support belongs to the exhaustive local family exactly when it is
nonempty, local, and obeyed by the code. -/
theorem mem_validParitySupports {n k : ℕ} {C : BinaryCode n k} {S Q : Finset (Fin n)} :
    Q ∈ validParitySupports C S ↔
      Q ⊆ S ∧ Q.Nonempty ∧ ∀ σ, paritySum Q (C.encode σ) = 0 := by
  simp only [validParitySupports, Finset.mem_filter, Finset.mem_powerset]

private theorem card_validParitySupports_le {n k : ℕ} (C : BinaryCode n k)
    (S : Finset (Fin n)) : (validParitySupports C S).card ≤ 2 ^ S.card := by
  unfold validParitySupports
  rw [← Finset.card_powerset]
  exact Finset.card_filter_le _ _


/-- Replacing local views by all valid homogeneous parity supports increases size and degree
by at most `2 ^ q`, and each rejected local test yields a rejected parity test occurrence. -/
theorem BoundedBinaryLTC.exists_parity_supports {n k m q D : ℕ} {κ : ℝ}
    (L : BoundedBinaryLTC n k m q D κ) (P : TauCeti.LinearCode (ZMod 2) (Fin n))
    (hP : ∀ w, w ∈ Set.range L.code.encode ↔ boolFunEquivZMod2 (Fin n) w ∈ P) :
    ∃ (M : ℕ) (Q : Fin M → Finset (Fin n)),
      M ≤ m * 2 ^ q ∧
      (∀ i, (Q i).Nonempty ∧ (Q i).card ≤ q) ∧
      (∀ j, (Finset.univ.filter fun i => j ∈ Q i).card ≤ D * 2 ^ q) ∧
      (∀ σ i, paritySum (Q i) (L.code.encode σ) = 0) ∧
      ∀ w, (Finset.univ.filter fun i => ¬ (L.test i).Accepts w).card ≤
        (Finset.univ.filter fun i => paritySum (Q i) w ≠ 0).card := by
  classical
  let rows (i : Fin m) := (validParitySupports L.code (L.test i).scope).image (Prod.mk i)
  let U := (Finset.univ : Finset (Fin m)).biUnion rows
  let e : Fin U.card ≃ ↥U := Fintype.equivOfCardEq (by simp)
  let Q : Fin U.card → Finset (Fin n) := fun i => (e i).val.2
  have hr (i : Fin m) : (rows i).card ≤ 2 ^ q := by
    apply Finset.card_image_le.trans
    exact (card_validParitySupports_le L.code (L.test i).scope).trans
      (Nat.pow_le_pow_right (by decide) (L.query_count_le i))
  have hU (i : Fin m) (S : Finset (Fin n)) :
      (i, S) ∈ U ↔ S ∈ validParitySupports L.code (L.test i).scope := by
    simp [U, rows]
  have hcard (p : Finset (Fin n) → Prop) [DecidablePred p] :
      (Finset.univ.filter fun i => p (Q i)).card = (U.filter fun i => p i.2).card := by
    let a : Fin U.card ↪ Fin m × Finset (Fin n) :=
      e.toEmbedding.trans (Function.Embedding.subtype _)
    rw [← Finset.card_map a]
    congr 1
    ext b
    constructor
    · intro hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_filter.mpr ⟨(e i).property, (Finset.mem_filter.mp hi).2⟩
    · intro hb
      obtain ⟨hbU, hbp⟩ := Finset.mem_filter.mp hb
      obtain ⟨i, hi⟩ := e.surjective ⟨b, hbU⟩
      refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change p (e i).val.2
        rw [hi]
        exact hbp
      · exact congrArg Subtype.val hi
  have hm (i : Fin U.card) : (Q i) ∈ validParitySupports L.code (L.test (e i).val.1).scope := by
    exact (hU (e i).val.1 (Q i)).mp (e i).property
  refine ⟨U.card, Q, ?_, fun i => ?_, fun j => ?_, fun σ i => ?_, fun w => ?_⟩
  · simpa [U] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m)) rows
      (2 ^ q) (fun i _ => hr i)
  · obtain ⟨hsub, hne, _⟩ := mem_validParitySupports.mp (hm i)
    exact ⟨hne, (Finset.card_le_card hsub).trans (L.query_count_le _)⟩
  · rw [hcard (fun S => j ∈ S)]
    let I : Finset (Fin m) := Finset.univ.filter fun i => j ∈ (L.test i).scope
    have hj : (U.filter fun b => j ∈ b.2) ⊆ I.biUnion rows := by
      intro b hb
      obtain ⟨i, S⟩ := b
      obtain ⟨hUS, hjS⟩ := Finset.mem_filter.mp hb
      have hS := (hU i S).mp hUS
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (mem_validParitySupports.mp hS).1 hjS
      · exact Finset.mem_image_of_mem _ hS
    exact (Finset.card_le_card hj).trans
      ((Finset.card_biUnion_le_card_mul I rows (2 ^ q) (fun i _ => hr i)).trans
        (Nat.mul_le_mul_right _ (L.degree_bound j)))
  · exact (mem_validParitySupports.mp (hm i)).2.2 σ
  · rw [hcard (fun S => paritySum S w ≠ 0)]
    have hbad (i : Fin m) (hi : ¬ (L.test i).Accepts w) :
        ∃ S ∈ validParitySupports L.code (L.test i).scope, paritySum S w ≠ 0 := by
      obtain ⟨S, hS, hne, hp, hrj⟩ :=
        exists_separating_parity_support L.code P hP (L.test i) (fun σ => L.completeness σ i) hi
      exact ⟨S, mem_validParitySupports.mpr ⟨hS, hne, hp⟩, hrj⟩
    choose S hS hrej using hbad
    refine Finset.card_le_card_of_injOn
      (fun i => (i, if h : ¬ (L.test i).Accepts w then S i h else ∅)) ?_ ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      simp only [dite_eq_left h, Finset.mem_coe, Finset.mem_filter]
      exact ⟨(hU _ _).mpr (hS i h), hrej i h⟩
    · intro i _ j _ hij
      exact congrArg Prod.fst hij

/-- The parity family is a nonempty uniform tester whenever some word is outside the code.
Its detection constant is at least `κ / 2 ^ q`. -/
theorem BoundedBinaryLTC.exists_parity_tester {n k m q D : ℕ} {κ : ℝ}
    (L : BoundedBinaryLTC n k m q D κ) (P : TauCeti.LinearCode (ZMod 2) (Fin n))
    (hP : ∀ w, w ∈ Set.range L.code.encode ↔ boolFunEquivZMod2 (Fin n) w ∈ P)
    (hnoncode : ∃ w, w ∉ Set.range L.code.encode) :
    ∃ (M : ℕ) (Q : Fin M → Finset (Fin n)),
      0 < M ∧ M ≤ m * 2 ^ q ∧
      (∀ i, (Q i).Nonempty ∧ (Q i).card ≤ q) ∧
      (∀ j, (Finset.univ.filter fun i => j ∈ Q i).card ≤ D * 2 ^ q) ∧
      (∀ σ i, paritySum (Q i) (L.code.encode σ) = 0) ∧
      ∀ w, (κ / 2 ^ q) * (TauCeti.hammingDistInf w (Set.range L.code.encode) : ℝ) / n ≤
        ((Finset.univ.filter fun i => paritySum (Q i) w ≠ 0).card : ℝ) / M := by
  classical
  obtain ⟨M, Q, hM, hQ, hD, hgood, hrej⟩ := L.exists_parity_supports P hP
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (L.code.message_pos.trans_le L.code.message_le)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr L.tests_pos
  have hpos : 0 < M := by
    obtain ⟨w, hw⟩ := hnoncode
    obtain ⟨σ, hσ⟩ := L.code.exists_nearest w
    have hdist : 0 < TauCeti.hammingDistInf w (Set.range L.code.encode) := by
      rw [← hσ]
      exact hammingDist_pos.mpr fun h => hw ⟨σ, h.symm⟩
    have hrj : 0 < (Finset.univ.filter fun i => ¬ (L.test i).Accepts w).card := by
      have h := (div_pos (mul_pos L.soundness_pos (Nat.cast_pos.mpr hdist)) hn).trans_le
        (L.soundness w)
      have h' := (lt_div_iff₀ hm).mp h
      rw [zero_mul] at h'
      exact Nat.cast_pos.mp h'
    exact hrj.trans_le ((hrej w).trans ((Finset.card_filter_le _ _).trans_eq (by simp)))
  refine ⟨M, Q, hpos, hM, hQ, hD, hgood, fun w => ?_⟩
  let N := TauCeti.hammingDistInf w (Set.range L.code.encode)
  let B := (Finset.univ.filter fun i => ¬ (L.test i).Accepts w).card
  let A := (Finset.univ.filter fun i => paritySum (Q i) w ≠ 0).card
  have hq : 0 < (2 : ℝ) ^ q := pow_pos (by norm_num) _
  change (κ / (2 : ℝ) ^ q) * (N : ℝ) / n ≤ (A : ℝ) / M
  calc
    _ = (κ * (N : ℝ) / n) / (2 : ℝ) ^ q := by ring
    _ ≤ ((B : ℝ) / m) / (2 : ℝ) ^ q := div_le_div_of_nonneg_right (L.soundness w) hq.le
    _ = (B : ℝ) / ((m : ℝ) * (2 : ℝ) ^ q) := by ring
    _ ≤ (A : ℝ) / ((m : ℝ) * (2 : ℝ) ^ q) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hrej w)) (mul_nonneg hm.le hq.le)
    _ ≤ (A : ℝ) / M :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg A) (Nat.cast_pos.mpr hpos) (by exact_mod_cast hM)


end

end

end Papers.arxiv_2609_32357
