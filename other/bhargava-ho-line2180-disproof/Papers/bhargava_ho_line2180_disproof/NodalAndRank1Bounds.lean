module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.bhargava_ho_line2180_disproof.Rank1KernelAndRepair

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Explicit Finite-Field Cardinality Bounds for the Nodal and Rank-1 Loci

This submodule proves completely elementary, unconditional (Lang-Weil-free) finite-field
cardinality bounds over `ZMod p`:

1. `card_nodalCodim2_le`: for every prime `p`,
   `#{M ∈ V(𝔽_p) | IsInNodalCodim2 M} ≤ (p^2 + p + 1)^2 * p^12`.
2. `card_rank1_slice_le`: for every prime `p`,
   `#{M ∈ V(𝔽_p) | ∃ w ≠ 0, rank(w · M) = 1} ≤ (p^2 + p + 1) * (p^3 - 1) * p^12`.
3. `card_piece1_le` and `card_pieces23_le`: explicit bounds for the linearly dependent
   slice locus (Piece 1) and the singular rank-1 slice locus (Pieces 2 and 3), feeding into
   the 5-piece singular locus union bound (`card_a4_sing_le_twelve`) in `SingularLocusBound`.
-/

namespace Papers.bhargava_ho_line2180_disproof

public section

open scoped BigOperators Matrix

/-! ### Section 1: Symmetric Triples, Projective Plane Reps, and Union-Bound Helpers -/

/-- The subspace `V(R) = R^3 ⊗ Sym_2(R^3)` of triples of symmetric `3 × 3` matrices over `R`. -/
abbrev SymTriple (R : Type*) := {M : MatTriple R // IsSymTriple M}

/-- Decidability of `IsSymTriple` over any type with decidable equality. -/
instance instDecidableIsSymTriple {R : Type*} [DecidableEq R] (M : MatTriple R) :
    Decidable (IsSymTriple M) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, (M i).transpose = M i))

/-- Decidability of `IsInNodalCodim2` over a finite commutative ring with decidable equality. -/
instance instDecidableIsInNodalCodim2 {k : Type*} [CommRing k] [Fintype k] [DecidableEq k]
    (M : MatTriple k) : Decidable (IsInNodalCodim2 M) :=
  inferInstanceAs
    (Decidable (∃ (v u : Fin 3 → k), v ≠ 0 ∧ ∀ i : Fin 3, ∃ c : k, M i *ᵥ v = c • u))

/-- Smooth points of `{a4Int = 0}` over `𝔽_p`: `a4Int M = 0` and `derivA4 M W ≠ 0` for some
symmetric perturbation `W`. -/
@[expose] def IsA4Smooth (p : ℕ) (M : MatTriple (ZMod p)) : Prop :=
  a4Int M = 0 ∧ ∃ W : SymTriple (ZMod p), derivA4 M W.1 ≠ 0

/-- Singular points of `{a4Int = 0}` over `𝔽_p`: `a4Int M = 0` and `derivA4 M W = 0` for every
symmetric perturbation `W`. -/
@[expose] def IsA4Sing (p : ℕ) (M : MatTriple (ZMod p)) : Prop :=
  a4Int M = 0 ∧ ∀ W : SymTriple (ZMod p), derivA4 M W.1 = 0

/-- Decidability of `IsA4Smooth` over `ZMod p`. -/
noncomputable instance instDecidableIsA4Smooth (p : ℕ) [Fact p.Prime] (M : MatTriple (ZMod p)) :
    Decidable (IsA4Smooth p M) :=
  inferInstanceAs (Decidable (a4Int M = 0 ∧ ∃ W : SymTriple (ZMod p), derivA4 M W.1 ≠ 0))

/-- Decidability of `IsA4Sing` over `ZMod p`. -/
noncomputable instance instDecidableIsA4Sing (p : ℕ) [Fact p.Prime] (M : MatTriple (ZMod p)) :
    Decidable (IsA4Sing p M) :=
  inferInstanceAs (Decidable (a4Int M = 0 ∧ ∀ W : SymTriple (ZMod p), derivA4 M W.1 = 0))

/-- Canonical bijection `SymTriple R ≃ (Fin 3 → Fin 6 → R)` recording the 18 upper-triangular
entries of a symmetric matrix triple. -/
@[expose] def symTripleEquiv (R : Type*) : SymTriple R ≃ (Fin 3 → Fin 6 → R) where
  toFun M i := vec6OfSymMat (M.1 i)
  invFun v := ⟨fun i => symMatOfVec6 (v i), fun i => symMatOfVec6_transpose (v i)⟩
  left_inv M := Subtype.ext (funext fun i => symMatOfVec6_vec6OfSymMat (M.2 i))
  right_inv v := funext fun i => vec6OfSymMat_symMatOfVec6 (v i)

/-- Exact cardinality `|V(ZMod n)| = n ^ 18`. -/
theorem card_symTriple_zmod (n : ℕ) [NeZero n] :
    Fintype.card (SymTriple (ZMod n)) = n ^ 18 := by
  rw [Fintype.card_congr (symTripleEquiv (ZMod n)), Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma inv_det_ne_zero' {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

private lemma mul_inv_of_det_ne_zero' {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)

private lemma inv_mul_of_det_ne_zero' {k : Type*} [Field k] {A : Matrix (Fin 3) (Fin 3) k}
    (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h)

/-- Invertible `GL_3(k) × GL_3(k)` action as an equivalence on `SymTriple k`. -/
@[expose] noncomputable def symTripleActEquiv {k : Type*} [Field k]
    {g1 g2 : Matrix (Fin 3) (Fin 3) k} (hg1 : g1.det ≠ 0) (hg2 : g2.det ≠ 0) :
    SymTriple k ≃ SymTriple k where
  toFun M := ⟨sl3Act g1 g2 M.1, isSymTriple_sl3Act g1 g2 M.2⟩
  invFun M := ⟨sl3Act g1⁻¹ g2⁻¹ M.1, isSymTriple_sl3Act g1⁻¹ g2⁻¹ M.2⟩
  left_inv M := Subtype.ext <| by
    simp only [sl3Act_mul_assoc, inv_mul_of_det_ne_zero' hg1, inv_mul_of_det_ne_zero' hg2,
      sl3Act_one]
  right_inv M := Subtype.ext <| by
    simp only [sl3Act_mul_assoc, mul_inv_of_det_ne_zero' hg1, mul_inv_of_det_ne_zero' hg2,
      sl3Act_one]

private lemma card_subtype_le_of_cover_finset {α β : Type*} [Fintype α]
    {P : α → Prop} [DecidablePred P] (S : Finset β)
    (Q : β → α → Prop) [∀ b, DecidablePred (Q b)] (B : ℕ)
    (hcover : ∀ a, P a → ∃ b ∈ S, Q b a)
    (hbound : ∀ b ∈ S, Fintype.card {a : α // Q b a} ≤ B) :
    Fintype.card {a : α // P a} ≤ S.card * B := by
  classical
  rw [Fintype.card_subtype]
  have hsub : Finset.univ.filter P ⊆ S.biUnion (fun b => Finset.univ.filter (Q b)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨b, hbS, hQ⟩ := hcover a ha.2
    exact Finset.mem_biUnion.mpr ⟨b, hbS, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hQ⟩⟩
  calc (Finset.univ.filter P).card
      ≤ (S.biUnion (fun b => Finset.univ.filter (Q b))).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ S, (Finset.univ.filter (Q b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ S, B := Finset.sum_le_sum fun b hb => by
        simpa [Fintype.card_subtype] using hbound b hb
    _ = S.card * B := by simp

private lemma card_subtype_le_of_imp {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    Fintype.card {a : α // P a} ≤ Fintype.card {a : α // Q a} := by
  refine Fintype.card_le_of_injective (fun x => ⟨x.1, h x.1 x.2⟩) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hxy
  exact Subtype.ext (Subtype.mk.inj hxy)

private lemma card_subtype_or_le {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] :
    Fintype.card {a : α // P a ∨ Q a} ≤
      Fintype.card {a : α // P a} + Fintype.card {a : α // Q a} := by
  classical
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, Finset.filter_or]
  exact Finset.card_union_le _ _

private lemma card_symTriple_sl3Act_eq {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {g1 g2 : Matrix (Fin 3) (Fin 3) k} (hg1 : g1.det ≠ 0) (hg2 : g2.det ≠ 0)
    (Q : SymTriple k → Prop) [DecidablePred Q]
    [DecidablePred (fun M : SymTriple k => Q (symTripleActEquiv hg1 hg2 M))] :
    Fintype.card {M : SymTriple k // Q (symTripleActEquiv hg1 hg2 M)} =
      Fintype.card {M : SymTriple k // Q M} :=
  Fintype.card_congr (Equiv.subtypeEquiv (symTripleActEquiv hg1 hg2) (fun _ => Iff.rfl))

/-- Explicit finite set of `q^2 + q + 1` projective plane representatives in `k^3 \ {0}`:
`(1, a, b)`, `(0, 1, a)`, and `(0, 0, 1)`. -/
private def projPlaneReps (k : Type*) [Field k] [Fintype k] [DecidableEq k] :
    Finset (Fin 3 → k) :=
  (Finset.univ.image (fun p : k × k => (![1, p.1, p.2] : Fin 3 → k))) ∪
    ((Finset.univ.image (fun a : k => (![0, 1, a] : Fin 3 → k))) ∪
      {![0, 0, 1]})

private lemma card_projPlaneReps_le (k : Type*) [Field k] [Fintype k] [DecidableEq k] :
    (projPlaneReps k).card ≤ (Fintype.card k) ^ 2 + Fintype.card k + 1 := by
  unfold projPlaneReps
  calc ((Finset.univ.image (fun p : k × k => (![1, p.1, p.2] : Fin 3 → k))) ∪
          ((Finset.univ.image (fun a : k => (![0, 1, a] : Fin 3 → k))) ∪ {![0, 0, 1]})).card
      ≤ (Finset.univ.image (fun p : k × k => (![1, p.1, p.2] : Fin 3 → k))).card +
          ((Finset.univ.image (fun a : k => (![0, 1, a] : Fin 3 → k))) ∪ {![0, 0, 1]}).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (k × k)).card +
          ((Finset.univ.image (fun a : k => (![0, 1, a] : Fin 3 → k))).card +
            ({![0, 0, 1]} : Finset (Fin 3 → k)).card) := by
        exact Nat.add_le_add Finset.card_image_le (Finset.card_union_le _ _)
    _ ≤ (Fintype.card k) ^ 2 + (Fintype.card k + 1) := by
        have h1 : (Finset.univ : Finset (k × k)).card = (Fintype.card k) ^ 2 := by
          rw [Finset.card_univ, Fintype.card_prod, sq]
        have h2 : (Finset.univ.image (fun a : k => (![0, 1, a] : Fin 3 → k))).card ≤
            Fintype.card k := by
          simpa using (Finset.card_image_le (s := (Finset.univ : Finset k))
            (f := fun a : k => (![0, 1, a] : Fin 3 → k)))
        rw [h1, Finset.card_singleton]
        omega
    _ = (Fintype.card k) ^ 2 + Fintype.card k + 1 := by omega

private lemma projPlaneReps_ne_zero {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {r : Fin 3 → k} (hr : r ∈ projPlaneReps k) : r ≠ 0 := by
  unfold projPlaneReps at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hr
  rcases hr with ⟨p, rfl⟩ | ⟨a, rfl⟩ | rfl
  · intro h; exact (one_ne_zero (α := k)) (by simpa using congrFun h 0)
  · intro h; exact (one_ne_zero (α := k)) (by simpa using congrFun h 1)
  · intro h; exact (one_ne_zero (α := k)) (by simpa using congrFun h 2)

private lemma exists_projPlaneRep_smul {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {w : Fin 3 → k} (hw : w ≠ 0) :
    ∃ r ∈ projPlaneReps k, ∃ c : k, c ≠ 0 ∧ w = c • r := by
  by_cases h0 : w 0 ≠ 0
  · refine ⟨![1, w 1 / w 0, w 2 / w 0], ?_, w 0, h0, ?_⟩
    · unfold projPlaneReps
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(w 1 / w 0, w 2 / w 0),
        Finset.mem_univ _, rfl⟩)
    · ext i; match i with
      | 0 => simp
      | 1 => simp [mul_div_cancel₀ _ h0]
      | 2 => simp [mul_div_cancel₀ _ h0]
  · push Not at h0
    by_cases h1 : w 1 ≠ 0
    · refine ⟨![0, 1, w 2 / w 1], ?_, w 1, h1, ?_⟩
      · unfold projPlaneReps
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨w 2 / w 1, Finset.mem_univ _, rfl⟩))
      · ext i; match i with
        | 0 => simp [h0]
        | 1 => simp
        | 2 => simp [mul_div_cancel₀ _ h1]
    · push Not at h1
      have h2 : w 2 ≠ 0 := by
        intro h2; exact hw (funext fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2)
      refine ⟨![0, 0, 1], ?_, w 2, h2, ?_⟩
      · unfold projPlaneReps
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · ext i; match i with
        | 0 => simp [h0]
        | 1 => simp [h1]
        | 2 => simp

/-! ### Section 2: Cardinality Bound for the Nodal Codimension-2 Locus `Z_p` -/

private lemma card_nodal_normalForm_le (p : ℕ) [Fact p.Prime] :
    Fintype.card {N : SymTriple (ZMod p) //
      N.1 0 *ᵥ ![0, 0, 1] = 0 ∧ N.1 1 *ᵥ ![0, 0, 1] = 0} ≤ p ^ 12 := by
  let f : {N : SymTriple (ZMod p) //
      N.1 0 *ᵥ ![0, 0, 1] = 0 ∧ N.1 1 *ᵥ ![0, 0, 1] = 0} → Fin 12 → ZMod p :=
    fun N => ![N.1.1 0 0 0, N.1.1 0 0 1, N.1.1 0 1 1,
               N.1.1 1 0 0, N.1.1 1 0 1, N.1.1 1 1 1,
               N.1.1 2 0 0, N.1.1 2 0 1, N.1.1 2 0 2,
               N.1.1 2 1 1, N.1.1 2 1 2, N.1.1 2 2 2]
  have hcol2 : ∀ (A : Matrix (Fin 3) (Fin 3) (ZMod p)), A *ᵥ ![0, 0, 1] = 0 →
      ∀ r : Fin 3, A r 2 = 0 := by
    intro A hA r
    have hr := congrFun hA r
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hr
  have hinj : Function.Injective f := by
    intro X Y hXY
    have he : ∀ k : Fin 12, f X k = f Y k := fun k => congrFun hXY k
    have hX0 := hcol2 (X.1.1 0) X.2.1
    have hX1 := hcol2 (X.1.1 1) X.2.2
    have hY0 := hcol2 (Y.1.1 0) Y.2.1
    have hY1 := hcol2 (Y.1.1 1) Y.2.2
    have hsymX : ∀ i r c, X.1.1 i r c = X.1.1 i c r := fun i r c =>
      by simpa [Matrix.transpose_apply] using congrFun (congrFun (X.1.2 i) c) r
    have hsymY : ∀ i r c, Y.1.1 i r c = Y.1.1 i c r := fun i r c =>
      by simpa [Matrix.transpose_apply] using congrFun (congrFun (Y.1.2 i) c) r
    apply Subtype.ext; apply Subtype.ext; ext i r c
    match i, r, c with
    | 0, 0, 0 => exact he 0
    | 0, 0, 1 => exact he 1
    | 0, 1, 0 => rw [hsymX 0 1 0, hsymY 0 1 0]; exact he 1
    | 0, 1, 1 => exact he 2
    | 0, 0, 2 => rw [hX0 0, hY0 0]
    | 0, 1, 2 => rw [hX0 1, hY0 1]
    | 0, 2, 2 => rw [hX0 2, hY0 2]
    | 0, 2, 0 => rw [hsymX 0 2 0, hsymY 0 2 0, hX0 0, hY0 0]
    | 0, 2, 1 => rw [hsymX 0 2 1, hsymY 0 2 1, hX0 1, hY0 1]
    | 1, 0, 0 => exact he 3
    | 1, 0, 1 => exact he 4
    | 1, 1, 0 => rw [hsymX 1 1 0, hsymY 1 1 0]; exact he 4
    | 1, 1, 1 => exact he 5
    | 1, 0, 2 => rw [hX1 0, hY1 0]
    | 1, 1, 2 => rw [hX1 1, hY1 1]
    | 1, 2, 2 => rw [hX1 2, hY1 2]
    | 1, 2, 0 => rw [hsymX 1 2 0, hsymY 1 2 0, hX1 0, hY1 0]
    | 1, 2, 1 => rw [hsymX 1 2 1, hsymY 1 2 1, hX1 1, hY1 1]
    | 2, 0, 0 => exact he 6
    | 2, 0, 1 => exact he 7
    | 2, 1, 0 => rw [hsymX 2 1 0, hsymY 2 1 0]; exact he 7
    | 2, 0, 2 => exact he 8
    | 2, 2, 0 => rw [hsymX 2 2 0, hsymY 2 2 0]; exact he 8
    | 2, 1, 1 => exact he 9
    | 2, 1, 2 => exact he 10
    | 2, 2, 1 => rw [hsymX 2 2 1, hsymY 2 2 1]; exact he 10
    | 2, 2, 2 => exact he 11
  calc Fintype.card _
      ≤ Fintype.card (Fin 12 → ZMod p) := Fintype.card_le_of_injective f hinj
    _ = p ^ 12 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Unconditional Codimension-2 Nodal Locus Bound**: for EVERY prime `p ≥ 2`, the nodal
codimension-2 locus `Z_p ⊂ V(𝔽_p)` has cardinality at most `(p^2 + p + 1)^2 * p^12`. -/
theorem card_nodalCodim2_le (p : ℕ) [Fact p.Prime] :
    Fintype.card {M : SymTriple (ZMod p) // IsInNodalCodim2 M.1} ≤
      (p ^ 2 + p + 1) ^ 2 * p ^ 12 := by
  classical
  let S := projPlaneReps (ZMod p) ×ˢ projPlaneReps (ZMod p)
  let Q : (Fin 3 → ZMod p) × (Fin 3 → ZMod p) → SymTriple (ZMod p) → Prop :=
    fun vh M => ∀ a : Fin 3 → ZMod p, a ⬝ᵥ vh.2 = 0 →
      (a 0 • M.1 0 + a 1 • M.1 1 + a 2 • M.1 2) *ᵥ vh.1 = 0
  have hcover : ∀ M : SymTriple (ZMod p), IsInNodalCodim2 M.1 → ∃ vh ∈ S, Q vh M := by
    intro M hZ
    rw [isInNodalCodim2_iff_hyperplane] at hZ
    obtain ⟨v, h, hv, hh, hkill⟩ := hZ
    obtain ⟨rv, hrv, cv, hcv, rfl⟩ := exists_projPlaneRep_smul hv
    obtain ⟨rh, hrh, ch, hch, rfl⟩ := exists_projPlaneRep_smul hh
    refine ⟨(rv, rh), Finset.mem_product.mpr ⟨hrv, hrh⟩, ?_⟩
    intro a ha
    have ha' : a ⬝ᵥ (ch • rh) = 0 := by rw [dotProduct_smul, ha, smul_zero]
    have hk := hkill a ha'
    rw [Matrix.mulVec_smul] at hk
    exact (smul_eq_zero.mp hk).resolve_left hcv
  have hbound : ∀ vh ∈ S, Fintype.card {M : SymTriple (ZMod p) // Q vh M} ≤ p ^ 12 := by
    intro vh hvh
    obtain ⟨hrv, hrh⟩ := Finset.mem_product.mp hvh
    obtain ⟨g1, hg1det, hg10, hg11⟩ :=
      exists_sl3_first_two_rows_perp (projPlaneReps_ne_zero hrh)
    obtain ⟨g2, hg2det, hg2row⟩ := exists_sl3_row2 (projPlaneReps_ne_zero hrv)
    have hg1 : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
    have hg2 : g2.det ≠ 0 := by rw [hg2det]; exact one_ne_zero
    have hgt : g2.transpose *ᵥ ![0, 0, 1] = vh.1 := by
      ext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hg2row]
    have himp : ∀ M : SymTriple (ZMod p), Q vh M →
        (symTripleActEquiv hg1 hg2 M).1 0 *ᵥ ![0, 0, 1] = 0 ∧
        (symTripleActEquiv hg1 hg2 M).1 1 *ᵥ ![0, 0, 1] = 0 := by
      intro M hQM
      have hact : ∀ i : Fin 3, (symTripleActEquiv hg1 hg2 M).1 i *ᵥ ![0, 0, 1] =
          g2 *ᵥ ((g1 i 0 • M.1 0 + g1 i 1 • M.1 1 + g1 i 2 • M.1 2) *ᵥ vh.1) := by
        intro i
        change sl3Act g1 g2 M.1 i *ᵥ ![0, 0, 1] = _
        simp only [sl3Act, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, hgt, Matrix.mulVec_add, Matrix.mulVec_smul]
      refine ⟨?_, ?_⟩
      · rw [hact 0, hQM (fun j => g1 0 j) hg10, Matrix.mulVec_zero]
      · rw [hact 1, hQM (fun j => g1 1 j) hg11, Matrix.mulVec_zero]
    calc Fintype.card {M : SymTriple (ZMod p) // Q vh M}
        ≤ Fintype.card {M : SymTriple (ZMod p) //
            (symTripleActEquiv hg1 hg2 M).1 0 *ᵥ ![0, 0, 1] = 0 ∧
            (symTripleActEquiv hg1 hg2 M).1 1 *ᵥ ![0, 0, 1] = 0} :=
          card_subtype_le_of_imp himp
      _ = Fintype.card {N : SymTriple (ZMod p) //
            N.1 0 *ᵥ ![0, 0, 1] = 0 ∧ N.1 1 *ᵥ ![0, 0, 1] = 0} :=
          card_symTriple_sl3Act_eq hg1 hg2
            (fun N => N.1 0 *ᵥ ![0, 0, 1] = 0 ∧ N.1 1 *ᵥ ![0, 0, 1] = 0)
      _ ≤ p ^ 12 := card_nodal_normalForm_le p
  calc Fintype.card {M : SymTriple (ZMod p) // IsInNodalCodim2 M.1}
      ≤ S.card * p ^ 12 := card_subtype_le_of_cover_finset S Q (p ^ 12) hcover hbound
    _ ≤ (p ^ 2 + p + 1) ^ 2 * p ^ 12 := by
        have hS : S.card ≤ (p ^ 2 + p + 1) ^ 2 := by
          rw [Finset.card_product, sq]
          have hR := card_projPlaneReps_le (ZMod p)
          rw [ZMod.card] at hR
          exact Nat.mul_le_mul hR hR
        exact Nat.mul_le_mul_right _ hS

/-! ### Section 3: Elementary 4-Variable Quadratic Form and Apolar Form Zero-Count Bounds -/

private lemma card_quad1_le {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (a b c : k) (hab : a ≠ 0 ∨ b ≠ 0) :
    Fintype.card {t : k // a * t ^ 2 + b * t + c = 0} ≤ 2 := by
  rw [Fintype.card_subtype]
  by_cases hne : (Finset.univ.filter fun t : k => a * t ^ 2 + b * t + c = 0).Nonempty
  · obtain ⟨t0, ht0⟩ := hne
    rw [Finset.mem_filter] at ht0
    have h0 : a * t0 ^ 2 + b * t0 + c = 0 := ht0.2
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      have hsub : (Finset.univ.filter fun t : k => a * t ^ 2 + b * t + c = 0) ⊆ {t0} := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_singleton]
        have hdiff : b * (t - t0) = 0 := by
          have := sub_eq_zero.mpr (ht.2.trans h0.symm)
          rw [ha] at this
          linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hb)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Finset.univ.filter fun t : k => a * t ^ 2 + b * t + c = 0) ⊆
          {t0, -t0 - b / a} := by
        intro t ht
        rw [Finset.mem_filter] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hfac : (t - t0) * (a * (t + t0) + b) = 0 := by
          have := sub_eq_zero.mpr (ht.2.trans h0.symm)
          linear_combination this
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · refine Or.inr ?_
          field_simp [ha]
          linear_combination h2
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private def quad4 {k : Type*} [CommRing k]
    (a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 : k) (x : Fin 4 → k) : k :=
  a00 * x 0 ^ 2 + a11 * x 1 ^ 2 + a22 * x 2 ^ 2 + a33 * x 3 ^ 2 +
    a01 * x 0 * x 1 + a02 * x 0 * x 2 + a03 * x 0 * x 3 +
    a12 * x 1 * x 2 + a13 * x 1 * x 3 + a23 * x 2 * x 3

private lemma card_quad4_of_a00_ne_zero {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 : k) (ha00 : a00 ≠ 0) :
    Fintype.card {x : Fin 4 → k //
      quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x = 0} ≤ 2 * (Fintype.card k) ^ 3 := by
  let S : Finset (Fin 3 → k) := Finset.univ
  let Q : (Fin 3 → k) → (Fin 4 → k) → Prop := fun y x =>
    x 1 = y 0 ∧ x 2 = y 1 ∧ x 3 = y 2 ∧
      quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x = 0
  have hcover : ∀ x : Fin 4 → k,
      quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x = 0 →
      ∃ y ∈ S, Q y x := fun x hx =>
    ⟨![x 1, x 2, x 3], Finset.mem_univ _, rfl, rfl, rfl, hx⟩
  have hbound : ∀ y ∈ S, Fintype.card {x : Fin 4 → k // Q y x} ≤ 2 := by
    intro y _
    let b := a01 * y 0 + a02 * y 1 + a03 * y 2
    let c := a11 * y 0 ^ 2 + a22 * y 1 ^ 2 + a33 * y 2 ^ 2 +
      a12 * y 0 * y 1 + a13 * y 0 * y 2 + a23 * y 1 * y 2
    let g : {x : Fin 4 → k // Q y x} → {t : k // a00 * t ^ 2 + b * t + c = 0} :=
      fun x => ⟨x.1 0, by
        have hq := x.2.2.2.2
        rw [quad4, x.2.1, x.2.2.1, x.2.2.2.1] at hq
        linear_combination hq⟩
    have hinj : Function.Injective g := by
      intro x1 x2 h12
      have h0 : x1.1 0 = x2.1 0 := congrArg Subtype.val h12
      apply Subtype.ext; ext i
      match i with
      | 0 => exact h0
      | 1 => exact x1.2.1.trans x2.2.1.symm
      | 2 => exact x1.2.2.1.trans x2.2.2.1.symm
      | 3 => exact x1.2.2.2.1.trans x2.2.2.2.1.symm
    exact (Fintype.card_le_of_injective g hinj).trans (card_quad1_le a00 b c (Or.inl ha00))
  calc Fintype.card {x : Fin 4 → k //
          quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x = 0}
      ≤ S.card * 2 := card_subtype_le_of_cover_finset S Q 2 hcover hbound
    _ = 2 * (Fintype.card k) ^ 3 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm]

private lemma card_quad4_of_diag_zero_a01_ne_zero {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] (a01 a02 a03 a12 a13 a23 : k) (ha01 : a01 ≠ 0) :
    Fintype.card {x : Fin 4 → k //
      quad4 0 0 0 0 a01 a02 a03 a12 a13 a23 x = 0} ≤ 2 * (Fintype.card k) ^ 3 := by
  let L : (Fin 4 → k) → k := fun x => a01 * x 1 + a02 * x 2 + a03 * x 3
  let P1 : (Fin 4 → k) → Prop := fun x => L x = 0
  let P2 : (Fin 4 → k) → Prop := fun x =>
    L x ≠ 0 ∧ quad4 0 0 0 0 a01 a02 a03 a12 a13 a23 x = 0
  have himp : ∀ x : Fin 4 → k,
      quad4 0 0 0 0 a01 a02 a03 a12 a13 a23 x = 0 → P1 x ∨ P2 x := by
    intro x hx
    by_cases hL : L x = 0
    · exact Or.inl hL
    · exact Or.inr ⟨hL, hx⟩
  have h1 : Fintype.card {x : Fin 4 → k // P1 x} ≤ (Fintype.card k) ^ 3 := by
    let g : {x : Fin 4 → k // P1 x} → Fin 3 → k := fun x => ![x.1 0, x.1 2, x.1 3]
    have hinj : Function.Injective g := by
      intro x1 x2 h12
      have h0 : x1.1 0 = x2.1 0 := congrFun h12 0
      have h2 : x1.1 2 = x2.1 2 := congrFun h12 1
      have h3 : x1.1 3 = x2.1 3 := congrFun h12 2
      have h1eq : x1.1 1 = x2.1 1 := by
        have hx1 : a01 * x1.1 1 + a02 * x1.1 2 + a03 * x1.1 3 = 0 := x1.2
        have hx2 : a01 * x2.1 1 + a02 * x2.1 2 + a03 * x2.1 3 = 0 := x2.2
        have hmul : a01 * (x1.1 1 - x2.1 1) = 0 := by
          rw [h2, h3] at hx1; linear_combination hx1 - hx2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha01)
      apply Subtype.ext; ext i
      match i with | 0 => exact h0 | 1 => exact h1eq | 2 => exact h2 | 3 => exact h3
    calc Fintype.card {x : Fin 4 → k // P1 x}
        ≤ Fintype.card (Fin 3 → k) := Fintype.card_le_of_injective g hinj
      _ = (Fintype.card k) ^ 3 := by rw [Fintype.card_fun, Fintype.card_fin]
  have h2 : Fintype.card {x : Fin 4 → k // P2 x} ≤ (Fintype.card k) ^ 3 := by
    let g : {x : Fin 4 → k // P2 x} → Fin 3 → k := fun x => ![x.1 1, x.1 2, x.1 3]
    have hinj : Function.Injective g := by
      intro x1 x2 h12
      have h1eq : x1.1 1 = x2.1 1 := congrFun h12 0
      have h2eq : x1.1 2 = x2.1 2 := congrFun h12 1
      have h3eq : x1.1 3 = x2.1 3 := congrFun h12 2
      have h0eq : x1.1 0 = x2.1 0 := by
        have hq1 := x1.2.2; have hq2 := x2.2.2
        unfold quad4 at hq1 hq2
        have hmul : L x1.1 * (x1.1 0 - x2.1 0) = 0 := by
          simp only [L]
          rw [h1eq, h2eq, h3eq] at hq1 ⊢
          linear_combination hq1 - hq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left x1.2.1)
      apply Subtype.ext; ext i
      match i with | 0 => exact h0eq | 1 => exact h1eq | 2 => exact h2eq | 3 => exact h3eq
    calc Fintype.card {x : Fin 4 → k // P2 x}
        ≤ Fintype.card (Fin 3 → k) := Fintype.card_le_of_injective g hinj
      _ = (Fintype.card k) ^ 3 := by rw [Fintype.card_fun, Fintype.card_fin]
  calc Fintype.card {x : Fin 4 → k // quad4 0 0 0 0 a01 a02 a03 a12 a13 a23 x = 0}
      ≤ Fintype.card {x : Fin 4 → k // P1 x ∨ P2 x} := card_subtype_le_of_imp himp
    _ ≤ Fintype.card {x : Fin 4 → k // P1 x} + Fintype.card {x : Fin 4 → k // P2 x} :=
        card_subtype_or_le
    _ ≤ (Fintype.card k) ^ 3 + (Fintype.card k) ^ 3 := Nat.add_le_add h1 h2
    _ = 2 * (Fintype.card k) ^ 3 := by ring

private lemma card_quad4_zeros_le {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 : k)
    (hne : a00 ≠ 0 ∨ a11 ≠ 0 ∨ a22 ≠ 0 ∨ a33 ≠ 0 ∨
      a01 ≠ 0 ∨ a02 ≠ 0 ∨ a03 ≠ 0 ∨ a12 ≠ 0 ∨ a13 ≠ 0 ∨ a23 ≠ 0) :
    Fintype.card {x : Fin 4 → k //
      quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x = 0} ≤ 2 * (Fintype.card k) ^ 3 := by
  have hperm : ∀ (σ : Equiv.Perm (Fin 4)) (b00 b11 b22 b33 b01 b02 b03 b12 b13 b23 : k),
      (∀ x : Fin 4 → k,
        quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 (fun i => x (σ i)) =
          quad4 b00 b11 b22 b33 b01 b02 b03 b12 b13 b23 x) →
      Fintype.card {x : Fin 4 → k //
        quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 x = 0} =
      Fintype.card {x : Fin 4 → k //
        quad4 b00 b11 b22 b33 b01 b02 b03 b12 b13 b23 x = 0} := by
    intro σ b00 b11 b22 b33 b01 b02 b03 b12 b13 b23 heq
    let e : (Fin 4 → k) ≃ (Fin 4 → k) :=
      { toFun := fun x i => x (σ i)
        invFun := fun y i => y (σ.symm i)
        left_inv := fun x => funext fun i => by simp
        right_inv := fun y => funext fun i => by simp }
    exact (Fintype.card_congr (Equiv.subtypeEquiv e fun x => by
      change quad4 b00 b11 b22 b33 b01 b02 b03 b12 b13 b23 x = 0 ↔
        quad4 a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 (fun i => x (σ i)) = 0
      rw [heq x])).symm
  by_cases h00 : a00 ≠ 0
  · exact card_quad4_of_a00_ne_zero a00 a11 a22 a33 a01 a02 a03 a12 a13 a23 h00
  push Not at h00
  by_cases h11 : a11 ≠ 0
  · rw [hperm (Equiv.swap 0 1) a11 a00 a22 a33 a01 a12 a13 a02 a03 a23
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_a00_ne_zero _ _ _ _ _ _ _ _ _ _ h11
  push Not at h11
  by_cases h22 : a22 ≠ 0
  · rw [hperm (Equiv.swap 0 2) a22 a11 a00 a33 a12 a02 a23 a01 a13 a03
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_a00_ne_zero _ _ _ _ _ _ _ _ _ _ h22
  push Not at h22
  by_cases h33 : a33 ≠ 0
  · rw [hperm (Equiv.swap 0 3) a33 a11 a22 a00 a13 a23 a03 a12 a01 a02
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_a00_ne_zero _ _ _ _ _ _ _ _ _ _ h33
  push Not at h33
  subst h00 h11 h22 h33
  by_cases h01 : a01 ≠ 0
  · exact card_quad4_of_diag_zero_a01_ne_zero a01 a02 a03 a12 a13 a23 h01
  push Not at h01
  by_cases h02 : a02 ≠ 0
  · rw [hperm (Equiv.swap 1 2) 0 0 0 0 a02 a01 a03 a12 a23 a13
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_diag_zero_a01_ne_zero _ _ _ _ _ _ h02
  push Not at h02
  by_cases h03 : a03 ≠ 0
  · rw [hperm (Equiv.swap 1 3) 0 0 0 0 a03 a02 a01 a23 a13 a12
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_diag_zero_a01_ne_zero _ _ _ _ _ _ h03
  push Not at h03
  by_cases h12 : a12 ≠ 0
  · rw [hperm (Equiv.swap 0 2) 0 0 0 0 a12 a02 a23 a01 a13 a03
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_diag_zero_a01_ne_zero _ _ _ _ _ _ h12
  push Not at h12
  by_cases h13 : a13 ≠ 0
  · rw [hperm (Equiv.swap 0 3) 0 0 0 0 a13 a23 a03 a12 a01 a02
      (fun x => by simp only [quad4, Equiv.swap_apply_def]; simp; ring)]
    exact card_quad4_of_diag_zero_a01_ne_zero _ _ _ _ _ _ h13
  push Not at h13
  have h23 : a23 ≠ 0 := by
    rcases hne with h | h | h | h | h | h | h | h | h | h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd h01 h
    · exact absurd h02 h
    · exact absurd h03 h
    · exact absurd h12 h
    · exact absurd h13 h
    · exact h
  rw [hperm ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) 0 0 0 0 a23 a02 a12 a03 a13 a01
    (fun x => by simp only [quad4, Equiv.trans_apply, Equiv.swap_apply_def]; simp; ring)]
  exact card_quad4_of_diag_zero_a01_ne_zero _ _ _ _ _ _ h23

private def apolarQuad {R : Type*} [CommRing R] (A00 A01 A11 B00 B01 B11 : R)
    (x : Fin 4 → R) : R :=
  let c1 := x 0; let e1 := x 1; let c2 := x 2; let e2 := x 3
  let w0x := A11 * c1 - A01 * e1
  let w0y := -A01 * c1 + A00 * e1
  let w1x := A11 * c2 - A01 * e2 + B11 * c1 - B01 * e1
  let w1y := -A01 * c2 + A00 * e2 - B01 * c1 + B00 * e1
  let w2x := B11 * c2 - B01 * e2
  let w2y := -B01 * c2 + B00 * e2
  let d0 := A00 * A11 - A01 ^ 2
  let d1 := A00 * B11 + A11 * B00 - 2 * A01 * B01
  let d2 := B00 * B11 - B01 ^ 2
  d0 * (w1x * w2y - w1y * w2x) - d1 * (w0x * w2y - w0y * w2x) +
    d2 * (w0x * w1y - w0y * w1x)

private lemma two_mul_apolarQuad_eq_quad4 {R : Type*} [CommRing R]
    (A00 A01 A11 B00 B01 B11 : R) (x : Fin 4 → R) :
    let cx := A01 * B11 - A11 * B01
    let cy := A11 * B00 - A00 * B11
    let cz := A00 * B01 - A01 * B00
    let d0 := A00 * A11 - A01 ^ 2
    let d1 := A00 * B11 + A11 * B00 - 2 * A01 * B01
    let d2 := B00 * B11 - B01 ^ 2
    let disc := d1 ^ 2 - 4 * d0 * d2
    2 * apolarQuad A00 A01 A11 B00 B01 B11 x =
      quad4 (2 * d2 * cx) (2 * d2 * cz) (2 * d0 * cx) (2 * d0 * cz)
        (2 * d2 * cy) (-2 * d1 * cx) (-d1 * cy - disc)
        (-d1 * cy + disc) (-2 * d1 * cz) (2 * d0 * cy) x := by
  simp only [apolarQuad, quad4]
  ring

private lemma card_apolarQuad_zero_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A00 A01 A11 B00 B01 B11 : ZMod p)
    (hind : A01 * B11 - A11 * B01 ≠ 0 ∨ A11 * B00 - A00 * B11 ≠ 0 ∨
      A00 * B01 - A01 * B00 ≠ 0) :
    Fintype.card {x : Fin 4 → ZMod p // apolarQuad A00 A01 A11 B00 B01 B11 x = 0} ≤
      2 * p ^ 3 := by
  have hp_prime : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd; have hge := hp_prime.two_le; omega
  let cx := A01 * B11 - A11 * B01
  let cy := A11 * B00 - A00 * B11
  let cz := A00 * B01 - A01 * B00
  let d0 := A00 * A11 - A01 ^ 2
  let d1 := A00 * B11 + A11 * B00 - 2 * A01 * B01
  let d2 := B00 * B11 - B01 ^ 2
  let disc := d1 ^ 2 - 4 * d0 * d2
  have hne : 2 * d2 * cx ≠ 0 ∨ 2 * d2 * cz ≠ 0 ∨ 2 * d0 * cx ≠ 0 ∨ 2 * d0 * cz ≠ 0 ∨
      2 * d2 * cy ≠ 0 ∨ -2 * d1 * cx ≠ 0 ∨ -d1 * cy - disc ≠ 0 ∨
      -d1 * cy + disc ≠ 0 ∨ -2 * d1 * cz ≠ 0 ∨ 2 * d0 * cy ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hd2 : d2 = 0 := by
      rcases hind with hcx | hcy | hcz
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcx)).resolve_left h2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right hcy)).resolve_left h2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right hcz)).resolve_left h2
    have hd0 : d0 = 0 := by
      rcases hind with hcx | hcy | hcz
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hcx)).resolve_left h2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right hcy)).resolve_left h2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hcz)).resolve_left h2
    have hsum78 : (-2) * d1 * cy = 0 := by linear_combination h7 + h8
    have hneg2 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
    have hd1 : d1 = 0 := by
      rcases hind with hcx | hcy | hcz
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_right hcx)).resolve_left hneg2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum78).resolve_right hcy)).resolve_left hneg2
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp h9).resolve_right hcz)).resolve_left hneg2
    have hcx2 : cx ^ 2 = A11 * B11 * d1 - A11 ^ 2 * d2 - B11 ^ 2 * d0 := by
      simp only [cx, d0, d1, d2]; ring
    have hcz2 : cz ^ 2 = A00 * B00 * d1 - A00 ^ 2 * d2 - B00 ^ 2 * d0 := by
      simp only [cz, d0, d1, d2]; ring
    have hcy2 : cy ^ 2 = d1 ^ 2 - 4 * d0 * d2 + 4 * cx * cz := by
      simp only [cx, cy, cz, d0, d1, d2]; ring
    rw [hd0, hd1, hd2] at hcx2 hcz2 hcy2
    have hcx0 : cx = 0 := sq_eq_zero_iff.mp (by simpa using hcx2)
    have hcz0 : cz = 0 := sq_eq_zero_iff.mp (by simpa using hcz2)
    rw [hcx0, hcz0] at hcy2
    have hcy0 : cy = 0 := sq_eq_zero_iff.mp (by simpa using hcy2)
    rcases hind with h | h | h
    · exact h hcx0
    · exact h hcy0
    · exact h hcz0
  have heq : Fintype.card {x : Fin 4 → ZMod p // apolarQuad A00 A01 A11 B00 B01 B11 x = 0} =
      Fintype.card {x : Fin 4 → ZMod p //
        quad4 (2 * d2 * cx) (2 * d2 * cz) (2 * d0 * cx) (2 * d0 * cz)
          (2 * d2 * cy) (-2 * d1 * cx) (-d1 * cy - disc)
          (-d1 * cy + disc) (-2 * d1 * cz) (2 * d0 * cy) x = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [← two_mul_apolarQuad_eq_quad4 A00 A01 A11 B00 B01 B11 x]
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left h2⟩
  rw [heq]
  simpa [ZMod.card] using card_quad4_zeros_le _ _ _ _ _ _ _ _ _ _ hne

/-! ### Section 4: Rank-1 Slice Parametrization and Pieces 1, 2, 3 -/

private lemma exists_rank1_vec_of_adjugate_zero {k : Type*} [Field k]
    {S : Matrix (Fin 3) (Fin 3) k} (hSsym : S.transpose = S) (hSne : S ≠ 0)
    (hSadj : S.adjugate = 0) :
    ∃ (v : Fin 3 → k) (u : k), v ≠ 0 ∧ u ≠ 0 ∧ S = u • Matrix.vecMulVec v v := by
  have hsym : ∀ r c, S r c = S c r := fun r c => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSsym c) r
  have hadj : ∀ r c, S.adjugate r c = 0 := fun r c => by rw [hSadj]; rfl
  have hdiag : S 0 0 ≠ 0 ∨ S 1 1 ≠ 0 ∨ S 2 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h00, h11, h22⟩
    have h12 : S 1 2 = 0 := by
      have h := hadj 0 0
      rw [Matrix.adjugate_fin_three] at h
      simp only [Matrix.of_apply, Matrix.cons_val, h11, h22, hsym 2 1] at h
      exact sq_eq_zero_iff.mp (show S 1 2 ^ 2 = 0 by linear_combination -h)
    have h02 : S 0 2 = 0 := by
      have h := hadj 1 1
      rw [Matrix.adjugate_fin_three] at h
      simp only [Matrix.of_apply, Matrix.cons_val, h00, h22, hsym 2 0] at h
      exact sq_eq_zero_iff.mp (show S 0 2 ^ 2 = 0 by linear_combination -h)
    have h01 : S 0 1 = 0 := by
      have h := hadj 2 2
      rw [Matrix.adjugate_fin_three] at h
      simp only [Matrix.of_apply, Matrix.cons_val, h00, h11, hsym 1 0] at h
      exact sq_eq_zero_iff.mp (show S 0 1 ^ 2 = 0 by linear_combination -h)
    apply hSne; ext r c
    match r, c with
    | 0, 0 => exact h00 | 1, 1 => exact h11 | 2, 2 => exact h22
    | 0, 1 => exact h01 | 1, 0 => rw [hsym 1 0]; exact h01
    | 0, 2 => exact h02 | 2, 0 => rw [hsym 2 0]; exact h02
    | 1, 2 => exact h12 | 2, 1 => rw [hsym 2 1]; exact h12
  have hminor : ∀ r c k0 : Fin 3, S k0 k0 * S r c = S k0 r * S k0 c := by
    intro r c k0
    have h00 := hadj 0 0; have h01 := hadj 0 1; have h02 := hadj 0 2
    have h11 := hadj 1 1; have h12 := hadj 1 2; have h22 := hadj 2 2
    rw [Matrix.adjugate_fin_three] at h00 h01 h02 h11 h12 h22
    simp only [Matrix.of_apply, Matrix.cons_val,
      hsym 1 0, hsym 2 0, hsym 2 1] at h00 h01 h02 h11 h12 h22
    match k0, r, c with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
      ring
    | 0, 1, 0 | 0, 2, 0 | 1, 0, 1 | 1, 2, 1 | 2, 0, 2 | 2, 1, 2 =>
      simp only [hsym 1 0, hsym 2 0, hsym 2 1]; ring
    | 0, 1, 1 => linear_combination h22
    | 0, 2, 2 => linear_combination h11
    | 0, 1, 2 => linear_combination -h12
    | 0, 2, 1 => simp only [hsym 2 1]; linear_combination -h12
    | 1, 0, 0 => simp only [hsym 1 0]; linear_combination h22
    | 1, 2, 2 => linear_combination h00
    | 1, 0, 2 => simp only [hsym 1 0]; linear_combination -h02
    | 1, 2, 0 => simp only [hsym 1 0, hsym 2 0]; linear_combination -h02
    | 2, 0, 0 => simp only [hsym 2 0]; linear_combination h11
    | 2, 1, 1 => simp only [hsym 2 1]; linear_combination h00
    | 2, 0, 1 => simp only [hsym 2 0, hsym 2 1]; linear_combination -h01
    | 2, 1, 0 => simp only [hsym 1 0, hsym 2 0, hsym 2 1]; linear_combination -h01
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin 3, S k0 k0 ≠ 0 := by
    rcases hdiag with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let u : k := S k0 k0
  let v : Fin 3 → k := fun j => u⁻¹ * S k0 j
  have hv : v ≠ 0 := fun h => by
    have hk := congrFun h k0
    simp only [v, Pi.zero_apply] at hk
    exact one_ne_zero (by rwa [inv_mul_cancel₀ hk0] at hk)
  refine ⟨v, u, hv, hk0, ?_⟩
  ext r c
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, v, u]
  have hm := hminor r c k0
  field_simp [hk0]
  linear_combination hm

private def rank1ParamSet (p : ℕ) [Fact p.Prime] :
    Finset ((Fin 3 → ZMod p) × (Fin 3 → ZMod p) × ZMod p) :=
  projPlaneReps (ZMod p) ×ˢ (projPlaneReps (ZMod p) ×ˢ (Finset.univ.erase (0 : ZMod p)))

private lemma card_rank1ParamSet_le (p : ℕ) [Fact p.Prime] :
    (rank1ParamSet p).card ≤ (p ^ 2 + p + 1) * (p ^ 3 - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hR := card_projPlaneReps_le (ZMod p)
  rw [ZMod.card] at hR
  have hU : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hmul : (p ^ 2 + p + 1) * (p - 1) = p ^ 3 - 1 := by
    have hp1 : 1 ≤ p := hp_prime.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp_prime.pos
    zify [hp1, hp3]; ring
  unfold rank1ParamSet
  rw [Finset.card_product, Finset.card_product, hU, ← hmul]
  exact Nat.mul_le_mul hR (Nat.mul_le_mul_right _ hR)

/-- Given `(rw, rv, u) ∈ rank1ParamSet p`, constructs explicit `(g1, g2) ∈ SL_3(ZMod p)^2`
carrying any triple with `rw · M = u • (rv ⊗ rv)` to normal form `N 2 = diag(0, 0, u)`. -/
private lemma exists_sl3_of_rank1Param {p : ℕ} [Fact p.Prime]
    {rw_ rv : Fin 3 → ZMod p} (hrw : rw_ ≠ 0) (hrv : rv ≠ 0) :
    ∃ g1 g2 : Matrix (Fin 3) (Fin 3) (ZMod p),
      g1.det = 1 ∧ g2.det = 1 ∧
      (∀ M : MatTriple (ZMod p), ∀ u : ZMod p,
        rw_ 0 • M 0 + rw_ 1 • M 1 + rw_ 2 • M 2 = u • Matrix.vecMulVec rv rv →
        sl3Act g1 g2 M 2 = Matrix.diagonal ![0, 0, u]) := by
  obtain ⟨g1, hg1det, hg1row⟩ := exists_sl3_row2 hrw
  obtain ⟨Q, hQdet, hQcol⟩ := exists_sl3_col2 hrv
  let g2 : Matrix (Fin 3) (Fin 3) (ZMod p) := Q⁻¹
  have hg2det : g2.det = 1 := by
    rw [Matrix.det_nonsing_inv, hQdet, Ring.inverse_one]
  have hQne : Q.det ≠ 0 := by rw [hQdet]; exact one_ne_zero
  have hg2v : g2 *ᵥ rv = ![0, 0, 1] := by
    have hQe : Q *ᵥ ![0, 0, 1] = rv := by
      ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← hQcol]
    rw [← hQe, Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero' hQne, Matrix.one_mulVec]
  refine ⟨g1, g2, hg1det, hg2det, fun M u hS => ?_⟩
  have hact2 : sl3Act g1 g2 M 2 =
      g2 * (rw_ 0 • M 0 + rw_ 1 • M 1 + rw_ 2 • M 2) * g2.transpose := by
    simp only [sl3Act, Fin.sum_univ_three, ← hg1row, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hact2, hS, Matrix.mul_smul, Matrix.smul_mul]
  ext r c
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_three]
  have hr : g2 r 0 * rv 0 + g2 r 1 * rv 1 + g2 r 2 * rv 2 = (![0, 0, 1] : Fin 3 → ZMod p) r := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hg2v r
  have hc : g2 c 0 * rv 0 + g2 c 1 * rv 1 + g2 c 2 * rv 2 = (![0, 0, 1] : Fin 3 → ZMod p) c := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hg2v c
  have hfact :
      (g2 r 0 * (rv 0 * rv 0) + g2 r 1 * (rv 1 * rv 0) + g2 r 2 * (rv 2 * rv 0)) * g2 c 0 +
      (g2 r 0 * (rv 0 * rv 1) + g2 r 1 * (rv 1 * rv 1) + g2 r 2 * (rv 2 * rv 1)) * g2 c 1 +
      (g2 r 0 * (rv 0 * rv 2) + g2 r 1 * (rv 1 * rv 2) + g2 r 2 * (rv 2 * rv 2)) * g2 c 2 =
      (g2 r 0 * rv 0 + g2 r 1 * rv 1 + g2 r 2 * rv 2) *
        (g2 c 0 * rv 0 + g2 c 1 * rv 1 + g2 c 2 * rv 2) := by ring
  rw [hfact, hr, hc]
  match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp

/-- **Rank-1 Slice Cardinality Bound**: for every prime `p`, the number of triples `M ∈ V(𝔽_p)`
admitting a rank-1 linear combination `w 0 • M 0 + w 1 • M 1 + w 2 • M 2` (`adj = 0, ≠ 0`) is at
most `(p^2 + p + 1) * (p^3 - 1) * p^12`. -/
theorem card_rank1_slice_le (p : ℕ) [Fact p.Prime] :
    Fintype.card {M : SymTriple (ZMod p) //
      ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
        (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
        w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0} ≤
      (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 12 := by
  classical
  let Q : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p) × ZMod p) → SymTriple (ZMod p) → Prop :=
    fun q M => q.1 0 • M.1 0 + q.1 1 • M.1 1 + q.1 2 • M.1 2 = q.2.2 • Matrix.vecMulVec q.2.1 q.2.1
  have hcover : ∀ M : SymTriple (ZMod p),
      (∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
        (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
        w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0) →
      ∃ q ∈ rank1ParamSet p, Q q M := by
    rintro M ⟨w, hw, hadj, hne⟩
    obtain ⟨rw_, hrw, cw, hcw, rfl⟩ := exists_projPlaneRep_smul hw
    let S : Matrix (Fin 3) (Fin 3) (ZMod p) := rw_ 0 • M.1 0 + rw_ 1 • M.1 1 + rw_ 2 • M.1 2
    have hcwS : (cw • rw_) 0 • M.1 0 + (cw • rw_) 1 • M.1 1 + (cw • rw_) 2 • M.1 2 = cw • S := by
      simp only [S, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
    rw [hcwS] at hadj hne
    have hSne : S ≠ 0 := fun h => hne (by rw [h, smul_zero])
    have hSadj : S.adjugate = 0 := by
      have hsc : (cw • S).adjugate = cw ^ 2 • S.adjugate := by
        ext i j; rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp only [Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsc] at hadj
      exact (smul_eq_zero.mp hadj).resolve_left (pow_ne_zero 2 hcw)
    have hSsym : S.transpose = S := by
      simp only [S, Matrix.transpose_add, Matrix.transpose_smul, M.2 0, M.2 1, M.2 2]
    obtain ⟨v, u, hv, hu, hSuv⟩ := exists_rank1_vec_of_adjugate_zero hSsym hSne hSadj
    obtain ⟨rv, hrv, cv, hcv, rfl⟩ := exists_projPlaneRep_smul hv
    let u' : ZMod p := u * cv ^ 2
    have hu' : u' ≠ 0 := mul_ne_zero hu (pow_ne_zero 2 hcv)
    refine ⟨(rw_, rv, u'), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hrw, Finset.mem_product.mpr
        ⟨hrv, Finset.mem_erase.mpr ⟨hu', Finset.mem_univ _⟩⟩⟩
    · change S = u' • Matrix.vecMulVec rv rv
      rw [hSuv]; ext r c
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, u']
      ring
  have hbound : ∀ q ∈ rank1ParamSet p,
      Fintype.card {M : SymTriple (ZMod p) // Q q M} ≤ p ^ 12 := by
    intro q hq
    obtain ⟨hrw, hrvu⟩ := Finset.mem_product.mp hq
    obtain ⟨hrv, _⟩ := Finset.mem_product.mp hrvu
    obtain ⟨g1, g2, hg1det, hg2det, hact⟩ :=
      exists_sl3_of_rank1Param (projPlaneReps_ne_zero hrw) (projPlaneReps_ne_zero hrv)
    have hg1 : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
    have hg2 : g2.det ≠ 0 := by rw [hg2det]; exact one_ne_zero
    calc Fintype.card {M : SymTriple (ZMod p) // Q q M}
        ≤ Fintype.card {M : SymTriple (ZMod p) //
            (symTripleActEquiv hg1 hg2 M).1 2 = Matrix.diagonal ![0, 0, q.2.2]} :=
          card_subtype_le_of_imp (fun M hQM => hact M.1 q.2.2 hQM)
      _ = Fintype.card {N : SymTriple (ZMod p) // N.1 2 = Matrix.diagonal ![0, 0, q.2.2]} :=
          card_symTriple_sl3Act_eq hg1 hg2 (fun N => N.1 2 = Matrix.diagonal ![0, 0, q.2.2])
      _ ≤ p ^ 12 := by
          let f : {N : SymTriple (ZMod p) // N.1 2 = Matrix.diagonal ![0, 0, q.2.2]} →
              Fin 2 → Fin 6 → ZMod p :=
            fun N i => vec6OfSymMat (N.1.1 ⟨i.1, by omega⟩)
          have hinj : Function.Injective f := by
            intro X Y hXY
            have h0 : X.1.1 0 = Y.1.1 0 := by
              rw [← symMatOfVec6_vec6OfSymMat (X.1.2 0), ← symMatOfVec6_vec6OfSymMat (Y.1.2 0)]
              exact congrArg symMatOfVec6 (congrFun hXY 0)
            have h1 : X.1.1 1 = Y.1.1 1 := by
              rw [← symMatOfVec6_vec6OfSymMat (X.1.2 1), ← symMatOfVec6_vec6OfSymMat (Y.1.2 1)]
              exact congrArg symMatOfVec6 (congrFun hXY 1)
            apply Subtype.ext; apply Subtype.ext; ext i r c
            match i with
            | 0 => rw [h0]
            | 1 => rw [h1]
            | 2 => rw [X.2, Y.2]
          calc Fintype.card _
              ≤ Fintype.card (Fin 2 → Fin 6 → ZMod p) := Fintype.card_le_of_injective f hinj
            _ = p ^ 12 := by
                rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
                  Fintype.card_fin]; ring
  calc Fintype.card _
      ≤ (rank1ParamSet p).card * p ^ 12 :=
        card_subtype_le_of_cover_finset (rank1ParamSet p) Q (p ^ 12) hcover hbound
    _ ≤ (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 12 :=
        Nat.mul_le_mul_right _ (card_rank1ParamSet_le p)

/-- Cardinality bound for linearly dependent symmetric triples (Piece 1). -/
theorem card_piece1_le (p : ℕ) [Fact p.Prime] :
    Fintype.card {M : SymTriple (ZMod p) //
      ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧ w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 = 0} ≤
      (p ^ 2 + p + 1) * p ^ 12 := by
  classical
  let Q : (Fin 3 → ZMod p) → SymTriple (ZMod p) → Prop :=
    fun r M => r 0 • M.1 0 + r 1 • M.1 1 + r 2 • M.1 2 = 0
  have hcover : ∀ M : SymTriple (ZMod p),
      (∃ w : Fin 3 → ZMod p, w ≠ 0 ∧ w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 = 0) →
      ∃ r ∈ projPlaneReps (ZMod p), Q r M := by
    rintro M ⟨w, hw, hzero⟩
    obtain ⟨r, hr, c, hc, rfl⟩ := exists_projPlaneRep_smul hw
    refine ⟨r, hr, ?_⟩
    have hfac : c • (r 0 • M.1 0 + r 1 • M.1 1 + r 2 • M.1 2) = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul] using hzero
    exact (smul_eq_zero.mp hfac).resolve_left hc
  have hbound : ∀ r ∈ projPlaneReps (ZMod p),
      Fintype.card {M : SymTriple (ZMod p) // Q r M} ≤ p ^ 12 := by
    intro r hr
    obtain ⟨g1, hg1det, hg1row⟩ := exists_sl3_row2 (projPlaneReps_ne_zero hr)
    have hg1 : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
    have hg2 : (1 : Matrix (Fin 3) (Fin 3) (ZMod p)).det ≠ 0 := by simp
    have himp : ∀ M : SymTriple (ZMod p), Q r M → (symTripleActEquiv hg1 hg2 M).1 2 = 0 := by
      intro M hQM
      change sl3Act g1 1 M.1 2 = 0
      simpa [sl3Act, Fin.sum_univ_three, ← hg1row] using hQM
    calc Fintype.card {M : SymTriple (ZMod p) // Q r M}
        ≤ Fintype.card {M : SymTriple (ZMod p) // (symTripleActEquiv hg1 hg2 M).1 2 = 0} :=
          card_subtype_le_of_imp himp
      _ = Fintype.card {N : SymTriple (ZMod p) // N.1 2 = 0} :=
          card_symTriple_sl3Act_eq hg1 hg2 (fun N => N.1 2 = 0)
      _ ≤ p ^ 12 := by
          let f : {N : SymTriple (ZMod p) // N.1 2 = 0} → Fin 2 → Fin 6 → ZMod p :=
            fun N i => vec6OfSymMat (N.1.1 ⟨i.1, by omega⟩)
          have hinj : Function.Injective f := by
            intro X Y hXY
            have h0 : X.1.1 0 = Y.1.1 0 := by
              rw [← symMatOfVec6_vec6OfSymMat (X.1.2 0), ← symMatOfVec6_vec6OfSymMat (Y.1.2 0)]
              exact congrArg symMatOfVec6 (congrFun hXY 0)
            have h1 : X.1.1 1 = Y.1.1 1 := by
              rw [← symMatOfVec6_vec6OfSymMat (X.1.2 1), ← symMatOfVec6_vec6OfSymMat (Y.1.2 1)]
              exact congrArg symMatOfVec6 (congrFun hXY 1)
            apply Subtype.ext; apply Subtype.ext; ext i r c
            match i with
            | 0 => rw [h0]
            | 1 => rw [h1]
            | 2 => rw [X.2, Y.2]
          calc Fintype.card _
              ≤ Fintype.card (Fin 2 → Fin 6 → ZMod p) := Fintype.card_le_of_injective f hinj
            _ = p ^ 12 := by
                rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
                  Fintype.card_fin]; ring
  calc Fintype.card _
      ≤ (projPlaneReps (ZMod p)).card * p ^ 12 :=
        card_subtype_le_of_cover_finset (projPlaneReps (ZMod p)) Q (p ^ 12) hcover hbound
    _ ≤ (p ^ 2 + p + 1) * p ^ 12 := by
        have hR := card_projPlaneReps_le (ZMod p); rw [ZMod.card] at hR
        exact Nat.mul_le_mul_right _ hR

private lemma card_rank1_sing_normalForm_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : ZMod p) :
    Fintype.card {N : SymTriple (ZMod p) //
      N.1 2 = Matrix.diagonal ![0, 0, u] ∧
      ((N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 = 0 ∧
        N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 = 0 ∧
        N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 = 0) ∨
       ((N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 ≠ 0 ∨
         N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 ≠ 0 ∨
         N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 ≠ 0) ∧
        apolarForm N.1 = 0))} ≤
      (p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11 := by
  classical
  let P2 : SymTriple (ZMod p) → Prop := fun N =>
    N.1 2 = Matrix.diagonal ![0, 0, u] ∧
    N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 = 0 ∧
    N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 = 0 ∧
    N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 = 0
  let P3 : SymTriple (ZMod p) → Prop := fun N =>
    N.1 2 = Matrix.diagonal ![0, 0, u] ∧
    (N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 ≠ 0 ∨
     N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 ≠ 0 ∨
     N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 ≠ 0) ∧
    apolarForm N.1 = 0
  have hP2 : Fintype.card {N : SymTriple (ZMod p) // P2 N} ≤ (p ^ 4 + p ^ 3) * p ^ 6 := by
    let P2a : SymTriple (ZMod p) → Prop := fun N =>
      P2 N ∧ N.1 0 0 0 = 0 ∧ N.1 0 0 1 = 0 ∧ N.1 0 1 1 = 0
    let P2b : SymTriple (ZMod p) → Prop := fun N =>
      P2 N ∧ ∃ c : ZMod p,
        N.1 1 0 0 = c * N.1 0 0 0 ∧ N.1 1 0 1 = c * N.1 0 0 1 ∧ N.1 1 1 1 = c * N.1 0 1 1
    have hsplit : ∀ N : SymTriple (ZMod p), P2 N → P2a N ∨ P2b N := by
      intro N hN
      by_cases h0 : N.1 0 0 0 = 0 ∧ N.1 0 0 1 = 0 ∧ N.1 0 1 1 = 0
      · exact Or.inl ⟨hN, h0⟩
      · refine Or.inr ⟨hN, ?_⟩
        obtain ⟨_, hcx, hcy, hcz⟩ := hN
        by_cases ha0 : N.1 0 0 0 ≠ 0
        · refine ⟨N.1 1 0 0 / N.1 0 0 0, by field_simp [ha0], ?_, ?_⟩
          · field_simp [ha0]; linear_combination hcz
          · field_simp [ha0]; linear_combination -hcy
        · push Not at ha0
          by_cases ha1 : N.1 0 0 1 ≠ 0
          · refine ⟨N.1 1 0 1 / N.1 0 0 1, ?_, by field_simp [ha1], ?_⟩
            · rw [ha0, mul_zero]; rw [ha0, zero_mul, zero_sub] at hcz
              exact (mul_eq_zero.mp (neg_eq_zero.mp hcz)).resolve_left ha1
            · field_simp [ha1]; linear_combination hcx
          · push Not at ha1
            have ha2 : N.1 0 1 1 ≠ 0 := fun h => h0 ⟨ha0, ha1, h⟩
            refine ⟨N.1 1 1 1 / N.1 0 1 1, ?_, ?_, by field_simp [ha2]⟩
            · rw [ha0, mul_zero]; rw [ha0, zero_mul, sub_zero] at hcy
              exact (mul_eq_zero.mp hcy).resolve_left ha2
            · rw [ha1, mul_zero]; rw [ha1, zero_mul, zero_sub] at hcx
              exact (mul_eq_zero.mp (neg_eq_zero.mp hcx)).resolve_left ha2
    have ha : Fintype.card {N : SymTriple (ZMod p) // P2a N} ≤ p ^ 9 := by
      let f : {N : SymTriple (ZMod p) // P2a N} → Fin 9 → ZMod p :=
        fun N => ![N.1.1 1 0 0, N.1.1 1 0 1, N.1.1 1 1 1,
                   N.1.1 0 0 2, N.1.1 0 1 2, N.1.1 0 2 2,
                   N.1.1 1 0 2, N.1.1 1 1 2, N.1.1 1 2 2]
      have hinj : Function.Injective f := by
        intro X Y hXY
        have he : ∀ k : Fin 9, f X k = f Y k := fun k => congrFun hXY k
        have hsymX : ∀ i r c, X.1.1 i r c = X.1.1 i c r := fun i r c => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (X.1.2 i) c) r
        have hsymY : ∀ i r c, Y.1.1 i r c = Y.1.1 i c r := fun i r c => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (Y.1.2 i) c) r
        apply Subtype.ext; apply Subtype.ext; ext i r c
        match i, r, c with
        | 0, 0, 0 => rw [X.2.2.1, Y.2.2.1]
        | 0, 0, 1 => rw [X.2.2.2.1, Y.2.2.2.1]
        | 0, 1, 0 => rw [hsymX 0 1 0, hsymY 0 1 0, X.2.2.2.1, Y.2.2.2.1]
        | 0, 1, 1 => rw [X.2.2.2.2, Y.2.2.2.2]
        | 0, 0, 2 => exact he 3
        | 0, 2, 0 => rw [hsymX 0 2 0, hsymY 0 2 0]; exact he 3
        | 0, 1, 2 => exact he 4
        | 0, 2, 1 => rw [hsymX 0 2 1, hsymY 0 2 1]; exact he 4
        | 0, 2, 2 => exact he 5
        | 1, 0, 0 => exact he 0
        | 1, 0, 1 => exact he 1
        | 1, 1, 0 => rw [hsymX 1 1 0, hsymY 1 1 0]; exact he 1
        | 1, 1, 1 => exact he 2
        | 1, 0, 2 => exact he 6
        | 1, 2, 0 => rw [hsymX 1 2 0, hsymY 1 2 0]; exact he 6
        | 1, 1, 2 => exact he 7
        | 1, 2, 1 => rw [hsymX 1 2 1, hsymY 1 2 1]; exact he 7
        | 1, 2, 2 => exact he 8
        | 2, _, _ => rw [X.2.1.1, Y.2.1.1]
      calc Fintype.card _ ≤ Fintype.card (Fin 9 → ZMod p) := Fintype.card_le_of_injective f hinj
        _ = p ^ 9 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hb : Fintype.card {N : SymTriple (ZMod p) // P2b N} ≤ p ^ 10 := by
      let Qb : ZMod p → SymTriple (ZMod p) → Prop := fun c N =>
        N.1 2 = Matrix.diagonal ![0, 0, u] ∧
        N.1 1 0 0 = c * N.1 0 0 0 ∧ N.1 1 0 1 = c * N.1 0 0 1 ∧ N.1 1 1 1 = c * N.1 0 1 1
      have hcov : ∀ N : SymTriple (ZMod p), P2b N → ∃ c ∈ (Finset.univ : Finset (ZMod p)), Qb c N :=
        fun N ⟨hP2, c, hc⟩ => ⟨c, Finset.mem_univ _, hP2.1, hc⟩
      have hbnd : ∀ c ∈ (Finset.univ : Finset (ZMod p)),
          Fintype.card {N : SymTriple (ZMod p) // Qb c N} ≤ p ^ 9 := by
        intro c _
        let f : {N : SymTriple (ZMod p) // Qb c N} → Fin 9 → ZMod p :=
          fun N => ![N.1.1 0 0 0, N.1.1 0 0 1, N.1.1 0 1 1,
                     N.1.1 0 0 2, N.1.1 0 1 2, N.1.1 0 2 2,
                     N.1.1 1 0 2, N.1.1 1 1 2, N.1.1 1 2 2]
        have hinj : Function.Injective f := by
          intro X Y hXY
          have he : ∀ k : Fin 9, f X k = f Y k := fun k => congrFun hXY k
          have hsymX : ∀ i r c', X.1.1 i r c' = X.1.1 i c' r := fun i r c' => by
            simpa [Matrix.transpose_apply] using congrFun (congrFun (X.1.2 i) c') r
          have hsymY : ∀ i r c', Y.1.1 i r c' = Y.1.1 i c' r := fun i r c' => by
            simpa [Matrix.transpose_apply] using congrFun (congrFun (Y.1.2 i) c') r
          apply Subtype.ext; apply Subtype.ext; ext i r c'
          match i, r, c' with
          | 0, 0, 0 => exact he 0
          | 0, 0, 1 => exact he 1
          | 0, 1, 0 => rw [hsymX 0 1 0, hsymY 0 1 0]; exact he 1
          | 0, 1, 1 => exact he 2
          | 0, 0, 2 => exact he 3
          | 0, 2, 0 => rw [hsymX 0 2 0, hsymY 0 2 0]; exact he 3
          | 0, 1, 2 => exact he 4
          | 0, 2, 1 => rw [hsymX 0 2 1, hsymY 0 2 1]; exact he 4
          | 0, 2, 2 => exact he 5
          | 1, 0, 0 => rw [X.2.2.1, Y.2.2.1]; exact congrArg (c * ·) (he 0)
          | 1, 0, 1 => rw [X.2.2.2.1, Y.2.2.2.1]; exact congrArg (c * ·) (he 1)
          | 1, 1, 0 =>
            rw [hsymX 1 1 0, hsymY 1 1 0, X.2.2.2.1, Y.2.2.2.1]; exact congrArg (c * ·) (he 1)
          | 1, 1, 1 => rw [X.2.2.2.2, Y.2.2.2.2]; exact congrArg (c * ·) (he 2)
          | 1, 0, 2 => exact he 6
          | 1, 2, 0 => rw [hsymX 1 2 0, hsymY 1 2 0]; exact he 6
          | 1, 1, 2 => exact he 7
          | 1, 2, 1 => rw [hsymX 1 2 1, hsymY 1 2 1]; exact he 7
          | 1, 2, 2 => exact he 8
          | 2, _, _ => rw [X.2.1, Y.2.1]
        calc Fintype.card _ ≤ Fintype.card (Fin 9 → ZMod p) := Fintype.card_le_of_injective f hinj
          _ = p ^ 9 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      calc Fintype.card _ ≤ (Finset.univ : Finset (ZMod p)).card * p ^ 9 :=
            card_subtype_le_of_cover_finset Finset.univ Qb (p ^ 9) hcov hbnd
        _ = p ^ 10 := by rw [Finset.card_univ, ZMod.card]; ring
    calc Fintype.card {N : SymTriple (ZMod p) // P2 N}
        ≤ Fintype.card {N : SymTriple (ZMod p) // P2a N ∨ P2b N} :=
          card_subtype_le_of_imp hsplit
      _ ≤ Fintype.card {N : SymTriple (ZMod p) // P2a N} +
            Fintype.card {N : SymTriple (ZMod p) // P2b N} := card_subtype_or_le
      _ ≤ p ^ 9 + p ^ 10 := Nat.add_le_add ha hb
      _ = (p ^ 4 + p ^ 3) * p ^ 6 := by ring
  have hP3 : Fintype.card {N : SymTriple (ZMod p) // P3 N} ≤ 2 * p ^ 11 := by
    let S : Finset (Fin 8 → ZMod p) := Finset.univ.filter fun v =>
      v 1 * v 5 - v 2 * v 4 ≠ 0 ∨ v 2 * v 3 - v 0 * v 5 ≠ 0 ∨ v 0 * v 4 - v 1 * v 3 ≠ 0
    let Q3 : (Fin 8 → ZMod p) → SymTriple (ZMod p) → Prop := fun v N =>
      N.1 2 = Matrix.diagonal ![0, 0, u] ∧
      N.1 0 0 0 = v 0 ∧ N.1 0 0 1 = v 1 ∧ N.1 0 1 1 = v 2 ∧
      N.1 1 0 0 = v 3 ∧ N.1 1 0 1 = v 4 ∧ N.1 1 1 1 = v 5 ∧
      N.1 0 2 2 = v 6 ∧ N.1 1 2 2 = v 7 ∧ apolarForm N.1 = 0
    have hcov : ∀ N : SymTriple (ZMod p), P3 N → ∃ v ∈ S, Q3 v N := by
      intro N ⟨hN2, hind, hap⟩
      refine ⟨![N.1 0 0 0, N.1 0 0 1, N.1 0 1 1, N.1 1 0 0, N.1 1 0 1, N.1 1 1 1,
                N.1 0 2 2, N.1 1 2 2], ?_, hN2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hap⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
    have hbnd : ∀ v ∈ S, Fintype.card {N : SymTriple (ZMod p) // Q3 v N} ≤ 2 * p ^ 3 := by
      intro v hv
      have hind := (Finset.mem_filter.mp hv).2
      let g : {N : SymTriple (ZMod p) // Q3 v N} →
          {x : Fin 4 → ZMod p // apolarQuad (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) x = 0} :=
        fun N => ⟨![N.1.1 0 0 2, N.1.1 0 1 2, N.1.1 1 0 2, N.1.1 1 1 2], by
          have hap := N.2.2.2.2.2.2.2.2.2.2
          have h0 := N.2.2.1; have h1 := N.2.2.2.1; have h2 := N.2.2.2.2.1
          have h3 := N.2.2.2.2.2.1; have h4 := N.2.2.2.2.2.2.1; have h5 := N.2.2.2.2.2.2.2.1
          simpa [apolarQuad, apolarForm, h0, h1, h2, h3, h4, h5] using hap⟩
      have hinj : Function.Injective g := by
        intro X Y hXY
        have he : ∀ k : Fin 4, (g X).1 k = (g Y).1 k := fun k =>
          congrFun (congrArg Subtype.val hXY) k
        have hsymX : ∀ i r c, X.1.1 i r c = X.1.1 i c r := fun i r c => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (X.1.2 i) c) r
        have hsymY : ∀ i r c, Y.1.1 i r c = Y.1.1 i c r := fun i r c => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (Y.1.2 i) c) r
        apply Subtype.ext; apply Subtype.ext; ext i r c
        match i, r, c with
        | 0, 0, 0 => exact X.2.2.1.trans Y.2.2.1.symm
        | 0, 0, 1 => exact X.2.2.2.1.trans Y.2.2.2.1.symm
        | 0, 1, 0 => rw [hsymX 0 1 0, hsymY 0 1 0]; exact X.2.2.2.1.trans Y.2.2.2.1.symm
        | 0, 1, 1 => exact X.2.2.2.2.1.trans Y.2.2.2.2.1.symm
        | 0, 0, 2 => exact he 0
        | 0, 2, 0 => rw [hsymX 0 2 0, hsymY 0 2 0]; exact he 0
        | 0, 1, 2 => exact he 1
        | 0, 2, 1 => rw [hsymX 0 2 1, hsymY 0 2 1]; exact he 1
        | 0, 2, 2 => exact X.2.2.2.2.2.2.2.2.1.trans Y.2.2.2.2.2.2.2.2.1.symm
        | 1, 0, 0 => exact X.2.2.2.2.2.1.trans Y.2.2.2.2.2.1.symm
        | 1, 0, 1 => exact X.2.2.2.2.2.2.1.trans Y.2.2.2.2.2.2.1.symm
        | 1, 1, 0 => rw [hsymX 1 1 0, hsymY 1 1 0]; exact X.2.2.2.2.2.2.1.trans Y.2.2.2.2.2.2.1.symm
        | 1, 1, 1 => exact X.2.2.2.2.2.2.2.1.trans Y.2.2.2.2.2.2.2.1.symm
        | 1, 0, 2 => exact he 2
        | 1, 2, 0 => rw [hsymX 1 2 0, hsymY 1 2 0]; exact he 2
        | 1, 1, 2 => exact he 3
        | 1, 2, 1 => rw [hsymX 1 2 1, hsymY 1 2 1]; exact he 3
        | 1, 2, 2 => exact X.2.2.2.2.2.2.2.2.2.1.trans Y.2.2.2.2.2.2.2.2.2.1.symm
        | 2, a, b => exact congrFun (congrFun (X.2.1.trans Y.2.1.symm) a) b
      exact (Fintype.card_le_of_injective g hinj).trans
        (card_apolarQuad_zero_le hp2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) hind)
    calc Fintype.card {N : SymTriple (ZMod p) // P3 N}
        ≤ S.card * (2 * p ^ 3) := card_subtype_le_of_cover_finset S Q3 (2 * p ^ 3) hcov hbnd
      _ ≤ (Fintype.card (Fin 8 → ZMod p)) * (2 * p ^ 3) :=
          Nat.mul_le_mul_right _ (Finset.card_le_univ S)
      _ = 2 * p ^ 11 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; ring
  calc Fintype.card _
      ≤ Fintype.card {N : SymTriple (ZMod p) // P2 N ∨ P3 N} :=
        card_subtype_le_of_imp (fun N ⟨h1, h2⟩ => h2.elim (fun a => Or.inl ⟨h1, a⟩)
          (fun b => Or.inr ⟨h1, b⟩))
    _ ≤ Fintype.card {N : SymTriple (ZMod p) // P2 N} +
          Fintype.card {N : SymTriple (ZMod p) // P3 N} := card_subtype_or_le
    _ ≤ (p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11 := Nat.add_le_add hP2 hP3

/-- Cardinality bound for singular triples admitting a rank-1 slice (Pieces 2 and 3). -/
theorem card_pieces23_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Fintype.card {M : SymTriple (ZMod p) //
      IsA4Sing p M.1 ∧
      ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
        (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
        w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0} ≤
      (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) := by
  classical
  let Q : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p) × ZMod p) → SymTriple (ZMod p) → Prop :=
    fun q M => IsA4Sing p M.1 ∧
      q.1 0 • M.1 0 + q.1 1 • M.1 1 + q.1 2 • M.1 2 = q.2.2 • Matrix.vecMulVec q.2.1 q.2.1
  have hcover : ∀ M : SymTriple (ZMod p),
      (IsA4Sing p M.1 ∧ ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
        (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
        w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0) →
      ∃ q ∈ rank1ParamSet p, Q q M := by
    rintro M ⟨hSing, w, hw, hadj, hne⟩
    obtain ⟨rw_, hrw, cw, hcw, rfl⟩ := exists_projPlaneRep_smul hw
    let S : Matrix (Fin 3) (Fin 3) (ZMod p) := rw_ 0 • M.1 0 + rw_ 1 • M.1 1 + rw_ 2 • M.1 2
    have hcwS : (cw • rw_) 0 • M.1 0 + (cw • rw_) 1 • M.1 1 + (cw • rw_) 2 • M.1 2 = cw • S := by
      simp only [S, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
    rw [hcwS] at hadj hne
    have hSne : S ≠ 0 := fun h => hne (by rw [h, smul_zero])
    have hSadj : S.adjugate = 0 := by
      have hsc : (cw • S).adjugate = cw ^ 2 • S.adjugate := by
        ext i j; rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp only [Matrix.of_apply, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsc] at hadj
      exact (smul_eq_zero.mp hadj).resolve_left (pow_ne_zero 2 hcw)
    have hSsym : S.transpose = S := by
      simp only [S, Matrix.transpose_add, Matrix.transpose_smul, M.2 0, M.2 1, M.2 2]
    obtain ⟨v, u, hv, hu, hSuv⟩ := exists_rank1_vec_of_adjugate_zero hSsym hSne hSadj
    obtain ⟨rv, hrv, cv, hcv, rfl⟩ := exists_projPlaneRep_smul hv
    let u' : ZMod p := u * cv ^ 2
    have hu' : u' ≠ 0 := mul_ne_zero hu (pow_ne_zero 2 hcv)
    refine ⟨(rw_, rv, u'), ?_, hSing, ?_⟩
    · exact Finset.mem_product.mpr ⟨hrw, Finset.mem_product.mpr
        ⟨hrv, Finset.mem_erase.mpr ⟨hu', Finset.mem_univ _⟩⟩⟩
    · change S = u' • Matrix.vecMulVec rv rv
      rw [hSuv]; ext r c
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, u']
      ring
  have hbound : ∀ q ∈ rank1ParamSet p,
      Fintype.card {M : SymTriple (ZMod p) // Q q M} ≤ (p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11 := by
    intro q hq
    obtain ⟨hrw, hrvu⟩ := Finset.mem_product.mp hq
    obtain ⟨hrv, hu⟩ := Finset.mem_product.mp hrvu
    have hune : q.2.2 ≠ 0 := (Finset.mem_erase.mp hu).1
    obtain ⟨g1, g2, hg1det, hg2det, hact⟩ :=
      exists_sl3_of_rank1Param (projPlaneReps_ne_zero hrw) (projPlaneReps_ne_zero hrv)
    have hg1 : g1.det ≠ 0 := by rw [hg1det]; exact one_ne_zero
    have hg2 : g2.det ≠ 0 := by rw [hg2det]; exact one_ne_zero
    let Tpred : SymTriple (ZMod p) → Prop := fun N =>
      N.1 2 = Matrix.diagonal ![0, 0, q.2.2] ∧
      ((N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 = 0 ∧
        N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 = 0 ∧
        N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 = 0) ∨
       ((N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 ≠ 0 ∨
         N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 ≠ 0 ∨
         N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 ≠ 0) ∧
        apolarForm N.1 = 0))
    have himp : ∀ M : SymTriple (ZMod p), Q q M → Tpred (symTripleActEquiv hg1 hg2 M) := by
      intro M ⟨hSing, hQM⟩
      let N := symTripleActEquiv hg1 hg2 M
      have hN2 : N.1 2 = Matrix.diagonal ![0, 0, q.2.2] := hact M.1 q.2.2 hQM
      refine ⟨hN2, ?_⟩
      by_cases hdep :
          N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 = 0 ∧
          N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 = 0 ∧
          N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 = 0
      · exact Or.inl hdep
      · refine Or.inr ⟨?_, ?_⟩
        · by_contra hno; push Not at hno; exact hdep hno
        · -- Pick symmetric W2 with det3Block W2 (N.1 0) (N.1 1) ≠ 0:
          have hexE : ∃ E : Matrix (Fin 3) (Fin 3) (ZMod p),
              E.transpose = E ∧ det3Block E (N.1 0) (N.1 1) ≠ 0 := by
            by_cases hcx : N.1 0 0 1 * N.1 1 1 1 - N.1 0 1 1 * N.1 1 0 1 ≠ 0
            · refine ⟨Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
                by ext r c; match r, c with
                  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl, ?_⟩
              simpa [det3Block, Matrix.det_fin_three] using hcx
            · by_cases hcy : N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 ≠ 0
              · refine ⟨Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]],
                  by ext r c; match r, c with
                    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl, ?_⟩
                have hdet : det3Block (Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]])
                    (N.1 0) (N.1 1) = N.1 0 1 1 * N.1 1 0 0 - N.1 0 0 0 * N.1 1 1 1 := by
                  simp [det3Block, Matrix.det_fin_three]; ring
                rw [hdet]; exact hcy
              · have hcz : N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 ≠ 0 := by
                  intro h; push Not at hcx hcy; exact hdep ⟨hcx, hcy, h⟩
                refine ⟨Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]],
                  by ext r c; match r, c with
                    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl, ?_⟩
                have hdet : det3Block (Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]])
                    (N.1 0) (N.1 1) = N.1 0 0 0 * N.1 1 0 1 - N.1 0 0 1 * N.1 1 0 0 := by
                  simp [det3Block, Matrix.det_fin_three]
                rw [hdet]; exact hcz
          obtain ⟨E, hEsym, hEdet⟩ := hexE
          let WN : SymTriple (ZMod p) := ⟨![0, 0, E], fun i => match i with
            | 0 => Matrix.transpose_zero | 1 => Matrix.transpose_zero | 2 => hEsym⟩
          let WM : SymTriple (ZMod p) := (symTripleActEquiv hg1 hg2).symm WN
          have hder0 : derivA4 N.1 WN.1 = 0 := by
            have hWN : WN.1 = sl3Act g1 g2 WM.1 :=
              congrArg Subtype.val ((symTripleActEquiv hg1 hg2).apply_symm_apply WN).symm
            rw [hWN]
            change derivA4 (sl3Act g1 g2 M.1) (sl3Act g1 g2 WM.1) = 0
            rw [derivA4_sl3Act g1 g2 M.2 WM.2, hg1det, hg2det]
            simp [hSing.2 WM]
          rw [derivA4_rank1_normalForm q.2.2 hN2] at hder0
          have hu3 : q.2.2 ^ 3 ≠ 0 := pow_ne_zero 3 hune
          have hprod : q.2.2 ^ 3 * apolarForm N.1 = 0 :=
            (mul_eq_zero.mp hder0).resolve_right hEdet
          exact (mul_eq_zero.mp hprod).resolve_left hu3
    calc Fintype.card {M : SymTriple (ZMod p) // Q q M}
        ≤ Fintype.card {M : SymTriple (ZMod p) // Tpred (symTripleActEquiv hg1 hg2 M)} :=
          card_subtype_le_of_imp himp
      _ = Fintype.card {N : SymTriple (ZMod p) // Tpred N} :=
          card_symTriple_sl3Act_eq hg1 hg2 Tpred
      _ ≤ (p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11 := card_rank1_sing_normalForm_le hp2 q.2.2
  calc Fintype.card _
      ≤ (rank1ParamSet p).card * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) :=
        card_subtype_le_of_cover_finset (rank1ParamSet p) Q _ hcover hbound
    _ ≤ (p ^ 2 + p + 1) * (p ^ 3 - 1) * ((p ^ 4 + p ^ 3) * p ^ 6 + 2 * p ^ 11) :=
        Nat.mul_le_mul_right _ (card_rank1ParamSet_le p)

end

end Papers.bhargava_ho_line2180_disproof
