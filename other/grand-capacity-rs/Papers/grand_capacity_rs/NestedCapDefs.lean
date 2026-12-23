module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Tactic

/-!
# Reed-Solomon Definitions, Polynomial Tower `Poly1 .. Poly4`, and Evaluation Maps

Core Reed-Solomon list-decoding and correlated-agreement primitives (`CharGt`, `agreeSet`,
`hammingDist`, `rsList`, `HasPairCA`, `HasCA`, `badAffineShifts`), the nested polynomial ring
tower `Poly1 .. Poly4` with additive degree gradings, and evaluation homomorphisms.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Characteristic Condition and Reed-Solomon Definitions -/

/-- Minimal characteristic hypothesis `char(F) = 0` or `char(F) >= K` (i.e. `char(F) > K - 1`). -/
@[expose] def CharGt (F : Type*) [Semiring F] (K : ℕ) : Prop :=
  ringChar F = 0 ∨ K ≤ ringChar F

lemma CharGt.mono {F : Type*} [Semiring F] {K₁ K₂ : ℕ}
    (h : K₁ ≤ K₂) (hK : CharGt F K₂) : CharGt F K₁ := by
  rcases hK with h0 | hle
  · exact Or.inl h0
  · exact Or.inr (h.trans hle)

lemma CharGt.natCast_ne_zero {F : Type*} [Field F] {K k : ℕ}
    (hK : CharGt F K) (hk_pos : 1 ≤ k) (hk_lt : k < K) : (k : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ k := (ringChar.spec F k).mp h0
  rcases hK with hchar0 | hcharK
  · rw [hchar0, zero_dvd_iff] at hdvd
    omega
  · have hle : ringChar F ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega

lemma CharGt.factorial_ne_zero {F : Type*} [Field F] {K k : ℕ}
    (hK : CharGt F K) (hk : k < K) : ((k.factorial : ℕ) : F) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (hK.natCast_ne_zero (by omega) hk) (ih (by omega))

lemma CharGt.of_ringHom {F E : Type*} [Field F] [Field E] (φ : F →+* E) {K : ℕ}
    (hK : CharGt F K) : CharGt E K := by
  have heq : ringChar E = ringChar F := by
    apply ringChar.eq_iff.mpr
    constructor
    intro n
    rw [← ringChar.spec F n]
    constructor
    · intro h
      apply φ.injective
      simpa [map_natCast, map_zero] using h
    · intro h
      simpa [map_natCast, map_zero] using congrArg φ h
  unfold CharGt at *
  rwa [heq]

lemma CharGt.algebraicClosure {F : Type*} [Field F] {K : ℕ}
    (hK : CharGt F K) : CharGt (AlgebraicClosure F) K :=
  hK.of_ringHom (algebraMap F (AlgebraicClosure F))

section RSDefs

variable {F : Type*} [Field F] [DecidableEq F]

/-- Evaluation agreement set `{x ∈ D | f(x) = u(x)}`. -/
@[expose] def agreeSet (D : Finset F) (u : F → F) (f : F[X]) : Finset F :=
  D.filter fun x => f.eval x = u x

/-- Hamming distance `|{x ∈ D | f(x) ≠ u(x)}|`. -/
@[expose] def hammingDist (D : Finset F) (u : F → F) (f : F[X]) : ℕ :=
  (D.filter fun x => f.eval x ≠ u x).card

lemma agreeSet_add_hammingDist (D : Finset F) (u : F → F) (f : F[X]) :
    (agreeSet D u f).card + hammingDist D u f = D.card := by
  have hd : Disjoint (agreeSet D u f) (D.filter fun x => f.eval x ≠ u x) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hun : agreeSet D u f ∪ D.filter (fun x => f.eval x ≠ u x) = D := by
    ext x
    simp only [agreeSet, Finset.mem_union, Finset.mem_filter]
    by_cases h : f.eval x = u x <;> simp [h]
  unfold hammingDist
  rw [← Finset.card_union_of_disjoint hd, hun]

lemma hammingDist_le_iff_agree_ge (D : Finset F) (u : F → F) (f : F[X]) {T : ℕ} (hT : T ≤ D.card) :
    hammingDist D u f ≤ D.card - T ↔ T ≤ (agreeSet D u f).card := by
  have hsum := agreeSet_add_hammingDist D u f
  omega

/-- Reed-Solomon codewords of degree `< K` agreeing with `u` on at least `T` points of `D`. -/
@[expose] def rsList (D : Finset F) (K T : ℕ) (u : F → F) : Set F[X] :=
  {f : F[X] | f.natDegree < K ∧ T ≤ (agreeSet D u f).card}

/-- Correlated agreement for a pair of words `(u₀, u₁)` on at least `T` points of `D`. -/
@[expose] def HasPairCA (D : Finset F) (K T : ℕ) (u₀ u₁ : F → F) : Prop :=
  ∃ S ⊆ D, T ≤ S.card ∧ ∃ f₀ f₁ : F[X],
    f₀.natDegree < K ∧ f₁.natDegree < K ∧
    ∀ x ∈ S, f₀.eval x = u₀ x ∧ f₁.eval x = u₁ x

/-- Correlated agreement for an `m`-tuple of words `u : Fin m → F → F` on at least `T` points. -/
@[expose] def HasCA {m : ℕ} (D : Finset F) (K T : ℕ) (u : Fin m → F → F) : Prop :=
  ∃ S ⊆ D, T ≤ S.card ∧ ∃ f : Fin m → F[X],
    (∀ i, (f i).natDegree < K) ∧
    ∀ i, ∀ x ∈ S, (f i).eval x = u i x

/-- Affine shifts `z ∈ F` for which `u₀ + z u₁` has agreement `≥ T` with `RS[D, K]`. -/
@[expose]
noncomputable def badAffineShifts [Fintype F] (D : Finset F) (K T : ℕ) (u₀ u₁ : F → F) : Finset F :=
  by
    classical
    exact Finset.univ.filter fun z : F =>
      ∃ f : F[X], f.natDegree < K ∧ T ≤ (agreeSet D (fun x => u₀ x + z * u₁ x) f).card

end RSDefs

/-! ## Section 2: Nested Polynomial Tower and Additive Gradings -/

/-- Univariate polynomial ring `R[z]`. -/
abbrev Poly1 (R : Type*) [Semiring R] := R[X]

/-- Bivariate polynomial ring `R[z][y₀]`. -/
abbrev Poly2 (R : Type*) [Semiring R] := (Poly1 R)[X]

/-- Trivariate polynomial ring `R[z][y₀][y₁]`. -/
abbrev Poly3 (R : Type*) [Semiring R] := (Poly2 R)[X]

/-- Four-variable jet polynomial ring `R[z][X][Y₀][Y₁]`. -/
abbrev Poly4 (R : Type*) [Semiring R] := (((R[X])[X])[X])[X]

noncomputable section Gradings

variable {R : Type*} [CommRing R]

/-- Maximum `z`-degree of a bivariate polynomial `H ∈ R[z][y₀]`. -/
@[expose] def degZ2 (H : Poly2 R) : ℕ :=
  H.support.sup fun i => (H.coeff i).natDegree

/-- `y₀`-degree of `H ∈ R[z][y₀]`. -/
@[expose] def degY0_2 (H : Poly2 R) : ℕ := H.natDegree

/-- Maximum `z`-degree of a trivariate polynomial `P ∈ R[z][y₀][y₁]`. -/
@[expose] def degZ3 (P : Poly3 R) : ℕ :=
  P.support.sup fun i => degZ2 (P.coeff i)

/-- `y₁`-degree of `P ∈ R[z][y₀][y₁]`. -/
@[expose] def degY1P3 (P : Poly3 R) : ℕ := P.natDegree

/-- Total `(y₀, y₁)`-degree `w₀(P) = max (i₀ + i₁)` of `P ∈ R[z][y₀][y₁]`. -/
@[expose] def degTot3 (P : Poly3 R) : ℕ :=
  P.support.sup fun i₁ => (P.coeff i₁).support.sup fun i₀ => i₀ + i₁

/-- Maximum `z`-degree of `G ∈ R[z][X][Y₀][Y₁]`. -/
@[expose] def degZ4 (G : Poly4 R) : ℕ :=
  G.support.sup fun i₁ =>
    (G.coeff i₁).support.sup fun i₀ =>
      ((G.coeff i₁).coeff i₀).support.sup fun ix =>
        (((G.coeff i₁).coeff i₀).coeff ix).natDegree

/-- `Y₁`-degree of `G ∈ R[z][X][Y₀][Y₁]`. -/
@[expose] def degY1P4 (G : Poly4 R) : ℕ := G.natDegree

/-- Total `(Y₀, Y₁)`-degree `w₀(G) = max (i₀ + i₁)` of `G ∈ R[z][X][Y₀][Y₁]`. -/
@[expose] def degTot4 (G : Poly4 R) : ℕ :=
  G.support.sup fun i₁ => (G.coeff i₁).support.sup fun i₀ => i₀ + i₁

/-- Weighted `(1, Kstep, Kstep - 1)`-degree of `G ∈ R[z][X][Y₀][Y₁]`. -/
@[expose] def wdeg4 (Kstep : ℕ) (G : Poly4 R) : ℕ :=
  G.support.sup fun i₁ =>
    (G.coeff i₁).support.sup fun i₀ =>
      ((G.coeff i₁).coeff i₀).support.sup fun ix =>
        ix + Kstep * i₀ + (Kstep - 1) * i₁

/-- Maximum `z`-degree of `P ∈ R[z][X]`. -/
@[expose] def degZZX (p : (Poly1 R)[X]) : ℕ :=
  p.support.sup fun ix => (p.coeff ix).natDegree

lemma degZ2_zero : degZ2 (0 : Poly2 R) = 0 := by simp [degZ2]
lemma degZ3_zero : degZ3 (0 : Poly3 R) = 0 := by simp [degZ3]
lemma degTot3_zero : degTot3 (0 : Poly3 R) = 0 := by simp [degTot3]
lemma degZ4_zero : degZ4 (0 : Poly4 R) = 0 := by simp [degZ4]
lemma degTot4_zero : degTot4 (0 : Poly4 R) = 0 := by simp [degTot4]
lemma wdeg4_zero (Kstep : ℕ) : wdeg4 Kstep (0 : Poly4 R) = 0 := by simp [wdeg4]

lemma degZ2_le_iff {H : Poly2 R} {d : ℕ} :
    degZ2 H ≤ d ↔ ∀ i, (H.coeff i).natDegree ≤ d := by
  simp only [degZ2, Finset.sup_le_iff, mem_support_iff, ne_eq]
  constructor
  · intro h i
    by_cases hc : H.coeff i = 0
    · simp [hc]
    · exact h i hc
  · intro h i _; exact h i

lemma degZ3_le_iff {P : Poly3 R} {d : ℕ} :
    degZ3 P ≤ d ↔ ∀ i₁ i₀, ((P.coeff i₁).coeff i₀).natDegree ≤ d := by
  simp only [degZ3, Finset.sup_le_iff, mem_support_iff, ne_eq, degZ2_le_iff]
  constructor
  · intro h i₁ i₀
    by_cases hc : P.coeff i₁ = 0
    · simp [hc]
    · exact h i₁ hc i₀
  · intro h i₁ _ i₀; exact h i₁ i₀

lemma degTot3_le_iff {P : Poly3 R} {L : ℕ} :
    degTot3 P ≤ L ↔ ∀ i₁ i₀, (P.coeff i₁).coeff i₀ ≠ 0 → i₀ + i₁ ≤ L := by
  simp only [degTot3, Finset.sup_le_iff, mem_support_iff, ne_eq]
  constructor
  · intro h i₁ i₀ hne
    have h1 : P.coeff i₁ ≠ 0 := fun hz => hne (by simp [hz])
    exact h i₁ h1 i₀ hne
  · intro h i₁ _ i₀ hne; exact h i₁ i₀ hne

lemma degZ4_le_iff {G : Poly4 R} {d : ℕ} :
    degZ4 G ≤ d ↔ ∀ i₁ i₀ ix, (((G.coeff i₁).coeff i₀).coeff ix).natDegree ≤ d := by
  simp only [degZ4, Finset.sup_le_iff, mem_support_iff, ne_eq]
  constructor
  · intro h i₁ i₀ ix
    by_cases h1 : G.coeff i₁ = 0
    · simp [h1]
    · by_cases h0 : (G.coeff i₁).coeff i₀ = 0
      · simp [h0]
      · by_cases hx : ((G.coeff i₁).coeff i₀).coeff ix = 0
        · simp [hx]
        · exact h i₁ h1 i₀ h0 ix hx
  · intro h i₁ _ i₀ _ ix _; exact h i₁ i₀ ix

lemma degTot4_le_iff {G : Poly4 R} {L : ℕ} :
    degTot4 G ≤ L ↔ ∀ i₁ i₀, (G.coeff i₁).coeff i₀ ≠ 0 → i₀ + i₁ ≤ L := by
  simp only [degTot4, Finset.sup_le_iff, mem_support_iff, ne_eq]
  constructor
  · intro h i₁ i₀ hne
    have h1 : G.coeff i₁ ≠ 0 := fun hz => hne (by simp [hz])
    exact h i₁ h1 i₀ hne
  · intro h i₁ _ i₀ hne; exact h i₁ i₀ hne

lemma wdeg4_le_iff {Kstep : ℕ} {G : Poly4 R} {W : ℕ} :
    wdeg4 Kstep G ≤ W ↔
      ∀ i₁ i₀ ix, ((G.coeff i₁).coeff i₀).coeff ix ≠ 0 →
        ix + Kstep * i₀ + (Kstep - 1) * i₁ ≤ W := by
  simp only [wdeg4, Finset.sup_le_iff, mem_support_iff, ne_eq]
  constructor
  · intro h i₁ i₀ ix hne
    have h0 : (G.coeff i₁).coeff i₀ ≠ 0 := fun hz => hne (by simp [hz])
    have h1 : G.coeff i₁ ≠ 0 := fun hz => h0 (by simp [hz])
    exact h i₁ h1 i₀ h0 ix hne
  · intro h i₁ _ i₀ _ ix hne; exact h i₁ i₀ ix hne

lemma degY1_3_le_degTot3 (P : Poly3 R) : degY1P3 P ≤ degTot3 P := by
  by_cases hP : P = 0
  · simp [hP, degY1P3, degTot3]
  · have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have ⟨i₀, hi₀⟩ : ∃ i₀, (P.coeff P.natDegree).coeff i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hlc (support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        mem_support_iff.mp hi (hall i)))
    have h := degTot3_le_iff.mp (le_refl (degTot3 P)) P.natDegree i₀ hi₀
    exact le_trans (Nat.le_add_left _ _) h

lemma degY1_4_le_degTot4 (G : Poly4 R) : degY1P4 G ≤ degTot4 G := by
  by_cases hG : G = 0
  · simp [hG, degY1P4, degTot4]
  · have hlc : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have ⟨i₀, hi₀⟩ : ∃ i₀, (G.coeff G.natDegree).coeff i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hlc (support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        mem_support_iff.mp hi (hall i)))
    have h := degTot4_le_iff.mp (le_refl (degTot4 G)) G.natDegree i₀ hi₀
    exact le_trans (Nat.le_add_left _ _) h

lemma degZ2_add_le (A B : Poly2 R) : degZ2 (A + B) ≤ max (degZ2 A) (degZ2 B) := by
  rw [degZ2_le_iff]
  intro i
  rw [coeff_add]
  exact le_trans (natDegree_add_le _ _)
    (max_le_max (degZ2_le_iff.mp le_rfl i) (degZ2_le_iff.mp le_rfl i))

lemma degZ2_neg (A : Poly2 R) : degZ2 (-A) = degZ2 A := by
  apply le_antisymm
  · rw [degZ2_le_iff]; intro i; rw [coeff_neg, natDegree_neg]; exact degZ2_le_iff.mp le_rfl i
  · rw [degZ2_le_iff]; intro i
    have := degZ2_le_iff.mp (le_refl (degZ2 (-A))) i
    rwa [coeff_neg, natDegree_neg] at this

lemma degZ2_sub_le (A B : Poly2 R) : degZ2 (A - B) ≤ max (degZ2 A) (degZ2 B) := by
  rw [sub_eq_add_neg]
  simpa [degZ2_neg] using degZ2_add_le A (-B)

lemma degZ2_mul_le (A B : Poly2 R) : degZ2 (A * B) ≤ degZ2 A + degZ2 B := by
  rw [degZ2_le_iff]
  intro i
  rw [coeff_mul]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro p _
  exact le_trans (natDegree_mul_le)
    (Nat.add_le_add (degZ2_le_iff.mp le_rfl p.1) (degZ2_le_iff.mp le_rfl p.2))

lemma degZ3_add_le (A B : Poly3 R) : degZ3 (A + B) ≤ max (degZ3 A) (degZ3 B) := by
  rw [degZ3_le_iff]
  intro i₁ i₀
  rw [coeff_add, coeff_add]
  exact le_trans (natDegree_add_le _ _)
    (max_le_max (degZ3_le_iff.mp le_rfl i₁ i₀) (degZ3_le_iff.mp le_rfl i₁ i₀))

lemma degZ3_neg (A : Poly3 R) : degZ3 (-A) = degZ3 A := by
  apply le_antisymm
  · rw [degZ3_le_iff]; intro i₁ i₀; simp only [coeff_neg,
    natDegree_neg]; exact degZ3_le_iff.mp le_rfl i₁ i₀
  · rw [degZ3_le_iff]; intro i₁ i₀
    have := degZ3_le_iff.mp (le_refl (degZ3 (-A))) i₁ i₀
    simpa only [coeff_neg, natDegree_neg] using this

lemma degZ3_sub_le (A B : Poly3 R) : degZ3 (A - B) ≤ max (degZ3 A) (degZ3 B) := by
  rw [sub_eq_add_neg]; simpa [degZ3_neg] using degZ3_add_le A (-B)

lemma degZ3_mul_le (A B : Poly3 R) : degZ3 (A * B) ≤ degZ3 A + degZ3 B := by
  rw [degZ3_le_iff]
  intro i₁ i₀
  rw [coeff_mul, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro p _
  dsimp only [Function.comp_apply]
  rw [coeff_mul]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro q _
  dsimp only [Function.comp_apply]
  exact le_trans natDegree_mul_le
    (Nat.add_le_add (degZ3_le_iff.mp le_rfl p.1 q.1) (degZ3_le_iff.mp le_rfl p.2 q.2))

lemma degZ3_pow_le (A : Poly3 R) (k : ℕ) : degZ3 (A ^ k) ≤ k * degZ3 A := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, degZ3_le_iff]
    intro i₁ i₀
    by_cases h1 : i₁ = 0
    · subst h1
      by_cases h0 : i₀ = 0
      · subst h0; simp
      · simp [coeff_one, h0]
    · simp [coeff_one, h1]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (degZ3_mul_le _ _) (Nat.add_le_add_right ih _)

lemma degTot3_add_le (A B : Poly3 R) : degTot3 (A + B) ≤ max (degTot3 A) (degTot3 B) := by
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  rw [coeff_add, coeff_add] at hne
  by_cases hA : (A.coeff i₁).coeff i₀ = 0
  · rw [hA, zero_add] at hne
    exact le_trans (degTot3_le_iff.mp le_rfl i₁ i₀ hne) (le_max_right _ _)
  · exact le_trans (degTot3_le_iff.mp le_rfl i₁ i₀ hA) (le_max_left _ _)

lemma degTot3_neg (A : Poly3 R) : degTot3 (-A) = degTot3 A := by
  apply le_antisymm
  · rw [degTot3_le_iff]; intro i₁ i₀ hne
    rw [coeff_neg, coeff_neg, neg_ne_zero] at hne
    exact degTot3_le_iff.mp le_rfl i₁ i₀ hne
  · rw [degTot3_le_iff]; intro i₁ i₀ hne
    have hne' : ((-A).coeff i₁).coeff i₀ ≠ 0 := by simpa
    exact degTot3_le_iff.mp le_rfl i₁ i₀ hne'

lemma degTot3_sub_le (A B : Poly3 R) : degTot3 (A - B) ≤ max (degTot3 A) (degTot3 B) := by
  rw [sub_eq_add_neg]; simpa [degTot3_neg] using degTot3_add_le A (-B)

lemma degTot3_mul_le (A B : Poly3 R) : degTot3 (A * B) ≤ degTot3 A + degTot3 B := by
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  rw [coeff_mul, finsetSum_coeff] at hne
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [coeff_mul] at hpne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  have hA : (A.coeff p.1).coeff q.1 ≠ 0 := left_ne_zero_of_mul hqne
  have hB : (B.coeff p.2).coeff q.2 ≠ 0 := right_ne_zero_of_mul hqne
  have h1 := degTot3_le_iff.mp le_rfl p.1 q.1 hA
  have h2 := degTot3_le_iff.mp le_rfl p.2 q.2 hB
  rw [Finset.mem_antidiagonal] at hp hq
  omega

lemma degTot3_pow_le (A : Poly3 R) (k : ℕ) : degTot3 (A ^ k) ≤ k * degTot3 A := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, degTot3_le_iff]
    intro i₁ i₀ hne
    by_cases h1 : i₁ = 0
    · subst h1
      by_cases h0 : i₀ = 0
      · subst h0; simp
      · simp [coeff_one, h0] at hne
    · simp [coeff_one, h1] at hne
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (degTot3_mul_le _ _) (Nat.add_le_add_right ih _)

lemma degY1_3_pow_le (A : Poly3 R) (k : ℕ) : degY1P3 (A ^ k) ≤ k * degY1P3 A :=
  natDegree_pow_le

lemma degZ3_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly3 R) (d : ℕ)
    (h : ∀ i ∈ s, degZ3 (f i) ≤ d) : degZ3 (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp [degZ3_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (degZ3_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma degTot3_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly3 R) (L : ℕ)
    (h : ∀ i ∈ s, degTot3 (f i) ≤ L) : degTot3 (∑ i ∈ s, f i) ≤ L := by
  classical
  induction s using Finset.induction with
  | empty => simp [degTot3_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (degTot3_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma degY1_3_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly3 R) (B : ℕ)
    (h : ∀ i ∈ s, degY1P3 (f i) ≤ B) : degY1P3 (∑ i ∈ s, f i) ≤ B := by
  exact le_trans (natDegree_sum_le s f) (Finset.sup_le h)

lemma degZ3_C_C_C (c : R) : degZ3 (C (C (C c))) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ3_le_iff]
  intro i₁ i₀
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [coeff_C, h0]
  · simp [coeff_C, h1]

lemma degTot3_C_C_C (c : R) : degTot3 (C (C (C c))) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h0 : i₀ = 0
    · subst h0; simp
    · simp [coeff_C, h0] at hne
  · simp [coeff_C, h1] at hne

/-- Strict additivity of `degZ2` on nonzero products over an integral domain. -/
lemma degZ2_mul_eq [IsDomain R] {A B : Poly2 R} (hA : A ≠ 0) (hB : B ≠ 0) :
    degZ2 (A * B) = degZ2 A + degZ2 B := by
  apply le_antisymm (degZ2_mul_le A B)
  -- Pick the maximal y₀-index attaining degZ2 in A and B
  let sA := A.support.filter fun i => (A.coeff i).natDegree = degZ2 A
  let sB := B.support.filter fun j => (B.coeff j).natDegree = degZ2 B
  have hsA : sA.Nonempty := by
    have hsup := Finset.exists_mem_eq_sup A.support (support_nonempty.mpr hA)
      (fun i => (A.coeff i).natDegree)
    rcases hsup with ⟨i, hi, heq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  have hsB : sB.Nonempty := by
    have hsup := Finset.exists_mem_eq_sup B.support (support_nonempty.mpr hB)
      (fun j => (B.coeff j).natDegree)
    rcases hsup with ⟨j, hj, heq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
  let iM := sA.max' hsA
  let jM := sB.max' hsB
  have hiM := Finset.mem_filter.mp (Finset.max'_mem sA hsA)
  have hjM := Finset.mem_filter.mp (Finset.max'_mem sB hsB)
  have hAi : A.coeff iM ≠ 0 := mem_support_iff.mp hiM.1
  have hBj : B.coeff jM ≠ 0 := mem_support_iff.mp hjM.1
  have hcoeff_ne : (((A * B).coeff (iM + jM)).coeff (degZ2 A + degZ2 B)) ≠ 0 := by
    rw [coeff_mul, finsetSum_coeff]
    rw [Finset.sum_eq_single (iM, jM)]
    · rw [← hiM.2, ← hjM.2, coeff_mul_degree_add_degree]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hAi) (leadingCoeff_ne_zero.mpr hBj)
    · intro pq hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      by_cases hz1 : A.coeff pq.1 = 0
      · simp [hz1]
      · by_cases hz2 : B.coeff pq.2 = 0
        · simp [hz2]
        · apply coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt natDegree_mul_le ?_
          have hdegA : (A.coeff pq.1).natDegree ≤ degZ2 A := degZ2_le_iff.mp le_rfl pq.1
          have hdegB : (B.coeff pq.2).natDegree ≤ degZ2 B := degZ2_le_iff.mp le_rfl pq.2
          by_contra hge
          push Not at hge
          have h1 : (A.coeff pq.1).natDegree = degZ2 A := by omega
          have h2 : (B.coeff pq.2).natDegree = degZ2 B := by omega
          have hle1 : pq.1 ≤ iM :=
            Finset.le_max' sA pq.1 (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hz1, h1⟩)
          have hle2 : pq.2 ≤ jM :=
            Finset.le_max' sB pq.2 (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hz2, h2⟩)
          exact hne (Prod.ext (by omega) (by omega))
    · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
  have hle : degZ2 A + degZ2 B ≤ ((A * B).coeff (iM + jM)).natDegree :=
    le_natDegree_of_ne_zero hcoeff_ne
  exact le_trans hle (degZ2_le_iff.mp le_rfl (iM + jM))

/-- Strict additivity of `degZ4` on nonzero products over an integral domain. -/
lemma degZ4_mul_le (A B : Poly4 R) : degZ4 (A * B) ≤ degZ4 A + degZ4 B := by
  rw [degZ4_le_iff]
  intro i₁ i₀ ix
  rw [coeff_mul, finsetSum_coeff, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro p _
  dsimp only [Function.comp_apply]
  rw [coeff_mul, finsetSum_coeff]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro q _
  dsimp only [Function.comp_apply]
  rw [coeff_mul]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro r _
  dsimp only [Function.comp_apply]
  exact le_trans natDegree_mul_le
    (Nat.add_le_add (degZ4_le_iff.mp le_rfl p.1 q.1 r.1) (degZ4_le_iff.mp le_rfl p.2 q.2 r.2))

lemma degZ4_mul_eq [IsDomain R] {A B : Poly4 R} (hA : A ≠ 0) (hB : B ≠ 0) :
    degZ4 (A * B) = degZ4 A + degZ4 B := by
  apply le_antisymm (degZ4_mul_le A B)
  -- Lexicographic maximal (i₁, i₀, ix) attaining degZ4 in A and B
  let supp4 (G : Poly4 R) : Finset (ℕ × ℕ × ℕ) :=
    G.support.biUnion fun i₁ =>
      (G.coeff i₁).support.biUnion fun i₀ =>
        ((G.coeff i₁).coeff i₀).support.image fun ix => (i₁, i₀, ix)
  have hmem4 : ∀ (G : Poly4 R) (t : ℕ × ℕ × ℕ),
      t ∈ supp4 G ↔ (((G.coeff t.1).coeff t.2.1).coeff t.2.2) ≠ 0 := by
    intro G ⟨i₁, i₀, ix⟩
    simp only [supp4, Finset.mem_biUnion, Finset.mem_image, mem_support_iff, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨a, _, b, _, c, hc, rfl, rfl, rfl⟩; exact hc
    · intro hne
      have h0 : (G.coeff i₁).coeff i₀ ≠ 0 := fun hz => hne (by simp [hz])
      have h1 : G.coeff i₁ ≠ 0 := fun hz => h0 (by simp [hz])
      exact ⟨i₁, h1, i₀, h0, ix, hne, rfl, rfl, rfl⟩
  have hne4 : ∀ {G : Poly4 R}, G ≠ 0 → (supp4 G).Nonempty := by
    intro G hG
    obtain ⟨i₁, hi₁⟩ := support_nonempty.mpr hG
    obtain ⟨i₀, hi₀⟩ := support_nonempty.mpr (mem_support_iff.mp hi₁)
    obtain ⟨ix, hix⟩ := support_nonempty.mpr (mem_support_iff.mp hi₀)
    exact ⟨(i₁, i₀, ix), (hmem4 G _).mpr (mem_support_iff.mp hix)⟩
  let degAt (G : Poly4 R) (t : ℕ × ℕ × ℕ) : ℕ := (((G.coeff t.1).coeff t.2.1).coeff t.2.2).natDegree
  have hsup4 : ∀ {G : Poly4 R}, G ≠ 0 → ∃ t ∈ supp4 G, degAt G t = degZ4 G := by
    intro G hG
    have hsup := Finset.exists_mem_eq_sup (supp4 G) (hne4 hG) (degAt G)
    rcases hsup with ⟨t, ht, heq⟩
    refine ⟨t, ht, ?_⟩
    apply le_antisymm (degZ4_le_iff.mp le_rfl t.1 t.2.1 t.2.2)
    change degZ4 G ≤ degAt G t
    rw [← heq, degZ4_le_iff]
    intro i₁ i₀ ix
    by_cases hne : (((G.coeff i₁).coeff i₀).coeff ix) = 0
    · simp [hne]
    · exact Finset.le_sup (f := degAt G) ((hmem4 G (i₁, i₀, ix)).mpr hne)
  let topSet (G : Poly4 R) : Finset (ℕ × ℕ × ℕ) :=
    (supp4 G).filter fun t => degAt G t = degZ4 G
  have htopA : (topSet A).Nonempty := by
    obtain ⟨t, ht, heq⟩ := hsup4 hA
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq⟩⟩
  have htopB : (topSet B).Nonempty := by
    obtain ⟨t, ht, heq⟩ := hsup4 hB
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq⟩⟩
  let toLex (t : ℕ × ℕ × ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (t.1, toLex (t.2.1, t.2.2))
  let sA_lex := (topSet A).image toLex
  let sB_lex := (topSet B).image toLex
  obtain ⟨tA, htA, htA_max⟩ := Finset.mem_image.mp (Finset.max'_mem sA_lex (htopA.image toLex))
  obtain ⟨tB, htB, htB_max⟩ := Finset.mem_image.mp (Finset.max'_mem sB_lex (htopB.image toLex))
  have htA_mem := Finset.mem_filter.mp htA
  have htB_mem := Finset.mem_filter.mp htB
  have hA_ne : (((A.coeff tA.1).coeff tA.2.1).coeff tA.2.2) ≠ 0 := (hmem4 A tA).mp htA_mem.1
  have hB_ne : (((B.coeff tB.1).coeff tB.2.1).coeff tB.2.2) ≠ 0 := (hmem4 B tB).mp htB_mem.1
  have hlexA : ∀ t ∈ topSet A, toLex t ≤ toLex tA := fun t ht => by
    rw [htA_max]; exact Finset.le_max' sA_lex (toLex t) (Finset.mem_image_of_mem toLex ht)
  have hlexB : ∀ t ∈ topSet B, toLex t ≤ toLex tB := fun t ht => by
    rw [htB_max]; exact Finset.le_max' sB_lex (toLex t) (Finset.mem_image_of_mem toLex ht)
  have hcoeff_ne :
      (((((A * B).coeff (tA.1 + tB.1)).coeff (tA.2.1 + tB.2.1)).coeff (tA.2.2 + tB.2.2)).coeff
        (degZ4 A + degZ4 B)) ≠ 0 := by
    rw [coeff_mul, finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
    rw [Finset.sum_eq_single (tA.1, tB.1)]
    · rw [coeff_mul, finsetSum_coeff, finsetSum_coeff]
      rw [Finset.sum_eq_single (tA.2.1, tB.2.1)]
      · rw [coeff_mul, finsetSum_coeff]
        rw [Finset.sum_eq_single (tA.2.2, tB.2.2)]
        · rw [← htA_mem.2, ← htB_mem.2, coeff_mul_degree_add_degree]
          exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA_ne) (leadingCoeff_ne_zero.mpr hB_ne)
        · intro r hr hne
          rw [Finset.mem_antidiagonal] at hr
          dsimp only at *
          by_cases h1 : (((A.coeff tA.1).coeff tA.2.1).coeff r.1) = 0
          · simp [h1]
          · by_cases h2 : (((B.coeff tB.1).coeff tB.2.1).coeff r.2) = 0
            · simp [h2]
            · apply coeff_eq_zero_of_natDegree_lt
              refine lt_of_le_of_lt natDegree_mul_le ?_
              have hd1 := degZ4_le_iff.mp (le_refl (degZ4 A)) tA.1 tA.2.1 r.1
              have hd2 := degZ4_le_iff.mp (le_refl (degZ4 B)) tB.1 tB.2.1 r.2
              by_contra hge; push Not at hge
              have he1 : degAt A (tA.1, tA.2.1, r.1) = degZ4 A := by dsimp [degAt]; omega
              have he2 : degAt B (tB.1, tB.2.1, r.2) = degZ4 B := by dsimp [degAt]; omega
              have hl1 := hlexA (tA.1, tA.2.1, r.1) (Finset.mem_filter.mpr ⟨(hmem4 A _).mpr h1,
                he1⟩)
              have hl2 := hlexB (tB.1, tB.2.1, r.2) (Finset.mem_filter.mpr ⟨(hmem4 B _).mpr h2,
                he2⟩)
              simp only [toLex, Prod.Lex.le_iff, ofLex_toLex, lt_self_iff_false, false_or,
                true_and] at hl1 hl2
              exact hne (Prod.ext (by omega) (by omega))
        · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
      · intro q hq hne
        rw [Finset.mem_antidiagonal] at hq
        rw [coeff_mul, finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_antidiagonal] at hr
        by_cases h1 : (((A.coeff tA.1).coeff q.1).coeff r.1) = 0
        · simp [h1]
        · by_cases h2 : (((B.coeff tB.1).coeff q.2).coeff r.2) = 0
          · simp [h2]
          · apply coeff_eq_zero_of_natDegree_lt
            refine lt_of_le_of_lt natDegree_mul_le ?_
            have hd1 := degZ4_le_iff.mp (le_refl (degZ4 A)) tA.1 q.1 r.1
            have hd2 := degZ4_le_iff.mp (le_refl (degZ4 B)) tB.1 q.2 r.2
            by_contra hge; push Not at hge
            dsimp only [Prod.fst, Prod.snd] at hge
            have he1 : degAt A (tA.1, q.1, r.1) = degZ4 A := by dsimp [degAt]; omega
            have he2 : degAt B (tB.1, q.2, r.2) = degZ4 B := by dsimp [degAt]; omega
            have hl1 := hlexA (tA.1, q.1, r.1) (Finset.mem_filter.mpr ⟨(hmem4 A _).mpr h1, he1⟩)
            have hl2 := hlexB (tB.1, q.2, r.2) (Finset.mem_filter.mpr ⟨(hmem4 B _).mpr h2, he2⟩)
            simp only [toLex, Prod.Lex.le_iff, ofLex_toLex, lt_self_iff_false, false_or,
              true_and] at hl1 hl2
            have hq1_le : q.1 ≤ tA.2.1 := by rcases hl1 with h | ⟨h, _⟩ <;> omega
            have hq2_le : q.2 ≤ tB.2.1 := by rcases hl2 with h | ⟨h, _⟩ <;> omega
            exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_mul, finsetSum_coeff, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_antidiagonal] at hq
      rw [coeff_mul, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_antidiagonal] at hr
      by_cases h1 : (((A.coeff p.1).coeff q.1).coeff r.1) = 0
      · simp [h1]
      · by_cases h2 : (((B.coeff p.2).coeff q.2).coeff r.2) = 0
        · simp [h2]
        · apply coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt natDegree_mul_le ?_
          have hd1 := degZ4_le_iff.mp (le_refl (degZ4 A)) p.1 q.1 r.1
          have hd2 := degZ4_le_iff.mp (le_refl (degZ4 B)) p.2 q.2 r.2
          by_contra hge; push Not at hge
          have he1 : degAt A (p.1, q.1, r.1) = degZ4 A := by dsimp [degAt]; omega
          have he2 : degAt B (p.2, q.2, r.2) = degZ4 B := by dsimp [degAt]; omega
          have hl1 := hlexA (p.1, q.1, r.1) (Finset.mem_filter.mpr ⟨(hmem4 A _).mpr h1, he1⟩)
          have hl2 := hlexB (p.2, q.2, r.2) (Finset.mem_filter.mpr ⟨(hmem4 B _).mpr h2, he2⟩)
          simp only [toLex, Prod.Lex.le_iff, ofLex_toLex] at hl1 hl2
          have hp1_le : p.1 ≤ tA.1 := by rcases hl1 with h | ⟨h, _⟩ <;> omega
          have hp2_le : p.2 ≤ tB.1 := by rcases hl2 with h | ⟨h, _⟩ <;> omega
          exact hne (Prod.ext (by omega) (by omega))
    · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
  exact le_trans (le_natDegree_of_ne_zero hcoeff_ne)
    (degZ4_le_iff.mp le_rfl (tA.1 + tB.1) (tA.2.1 + tB.2.1) (tA.2.2 + tB.2.2))

lemma degTot4_mul_le (A B : Poly4 R) : degTot4 (A * B) ≤ degTot4 A + degTot4 B := by
  rw [degTot4_le_iff]
  intro i₁ i₀ hne
  rw [coeff_mul, finsetSum_coeff] at hne
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [coeff_mul] at hpne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  have h1 := degTot4_le_iff.mp le_rfl p.1 q.1 (left_ne_zero_of_mul hqne)
  have h2 := degTot4_le_iff.mp le_rfl p.2 q.2 (right_ne_zero_of_mul hqne)
  rw [Finset.mem_antidiagonal] at hp hq
  omega

/-- Strict additivity of `degTot4` on nonzero products over an integral domain. -/
lemma degTot4_mul_eq [IsDomain R] {A B : Poly4 R} (hA : A ≠ 0) (hB : B ≠ 0) :
    degTot4 (A * B) = degTot4 A + degTot4 B := by
  apply le_antisymm (degTot4_mul_le A B)
  let supp2 (G : Poly4 R) : Finset (ℕ × ℕ) :=
    G.support.biUnion fun i₁ => (G.coeff i₁).support.image fun i₀ => (i₁, i₀)
  have hmem2 : ∀ (G : Poly4 R) (t : ℕ × ℕ), t ∈ supp2 G ↔ (G.coeff t.1).coeff t.2 ≠ 0 := by
    intro G ⟨i₁, i₀⟩
    simp only [supp2, Finset.mem_biUnion, Finset.mem_image, mem_support_iff, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨a, _, b, hb, rfl, rfl⟩; exact hb
    · intro hne
      have h1 : G.coeff i₁ ≠ 0 := fun hz => hne (by simp [hz])
      exact ⟨i₁, h1, i₀, hne, rfl, rfl⟩
  have hsup2 : ∀ {G : Poly4 R}, G ≠ 0 → ∃ t ∈ supp2 G, t.2 + t.1 = degTot4 G := by
    intro G hG
    obtain ⟨i₁, hi₁⟩ := support_nonempty.mpr hG
    obtain ⟨i₀, hi₀⟩ := support_nonempty.mpr (mem_support_iff.mp hi₁)
    have hne : (supp2 G).Nonempty := ⟨(i₁, i₀), (hmem2 G _).mpr (mem_support_iff.mp hi₀)⟩
    obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup (supp2 G) hne (fun t => t.2 + t.1)
    refine ⟨t, ht, le_antisymm (degTot4_le_iff.mp le_rfl t.1 t.2 ((hmem2 G t).mp ht)) ?_⟩
    rw [← heq, degTot4_le_iff]
    intro a b hab
    exact Finset.le_sup (f := fun u : ℕ × ℕ => u.2 + u.1) ((hmem2 G (a, b)).mpr hab)
  let top2 (G : Poly4 R) : Finset (ℕ × ℕ) := (supp2 G).filter fun t => t.2 + t.1 = degTot4 G
  have htA : (top2 A).Nonempty := by
    obtain ⟨t, ht, heq⟩ := hsup2 hA; exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq⟩⟩
  have htB : (top2 B).Nonempty := by
    obtain ⟨t, ht, heq⟩ := hsup2 hB; exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq⟩⟩
  let sA := (top2 A).image Prod.fst
  let sB := (top2 B).image Prod.fst
  obtain ⟨tA, htA_m, htA_max⟩ := Finset.mem_image.mp (Finset.max'_mem sA (htA.image Prod.fst))
  obtain ⟨tB, htB_m, htB_max⟩ := Finset.mem_image.mp (Finset.max'_mem sB (htB.image Prod.fst))
  have hAf := Finset.mem_filter.mp htA_m
  have hBf := Finset.mem_filter.mp htB_m
  have hAne : (A.coeff tA.1).coeff tA.2 ≠ 0 := (hmem2 A tA).mp hAf.1
  have hBne : (B.coeff tB.1).coeff tB.2 ≠ 0 := (hmem2 B tB).mp hBf.1
  have hprod_ne : ((A * B).coeff (tA.1 + tB.1)).coeff (tA.2 + tB.2) ≠ 0 := by
    rw [coeff_mul, finsetSum_coeff]
    rw [Finset.sum_eq_single (tA.1, tB.1)]
    · rw [coeff_mul]
      rw [Finset.sum_eq_single (tA.2, tB.2)]
      · exact mul_ne_zero hAne hBne
      · intro q hq hne
        rw [Finset.mem_antidiagonal] at hq
        by_cases h1 : (A.coeff tA.1).coeff q.1 = 0
        · simp [h1]
        · by_cases h2 : (B.coeff tB.1).coeff q.2 = 0
          · simp [h2]
          · exfalso
            have hd1 := degTot4_le_iff.mp (le_refl (degTot4 A)) tA.1 q.1 h1
            have hd2 := degTot4_le_iff.mp (le_refl (degTot4 B)) tB.1 q.2 h2
            have ha := hAf.2; have hb := hBf.2
            exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_antidiagonal] at hq
      by_cases h1 : (A.coeff p.1).coeff q.1 = 0
      · simp [h1]
      · by_cases h2 : (B.coeff p.2).coeff q.2 = 0
        · simp [h2]
        · exfalso
          have hd1 := degTot4_le_iff.mp (le_refl (degTot4 A)) p.1 q.1 h1
          have hd2 := degTot4_le_iff.mp (le_refl (degTot4 B)) p.2 q.2 h2
          have ha := hAf.2; have hb := hBf.2
          have he1 : q.1 + p.1 = degTot4 A := by omega
          have he2 : q.2 + p.2 = degTot4 B := by omega
          have hle1 : p.1 ≤ tA.1 := by
            rw [htA_max]
            exact Finset.le_max' sA p.1 (Finset.mem_image.mpr ⟨(p.1, q.1),
              Finset.mem_filter.mpr ⟨(hmem2 A _).mpr h1, he1⟩, rfl⟩)
          have hle2 : p.2 ≤ tB.1 := by
            rw [htB_max]
            exact Finset.le_max' sB p.2 (Finset.mem_image.mpr ⟨(p.2, q.2),
              Finset.mem_filter.mpr ⟨(hmem2 B _).mpr h2, he2⟩, rfl⟩)
          exact hne (Prod.ext (by omega) (by omega))
    · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
  have hle := degTot4_le_iff.mp (le_refl (degTot4 (A * B))) (tA.1 + tB.1) (tA.2 + tB.2) hprod_ne
  omega

/-- Strict additivity of `degY1P4` on nonzero products over an integral domain. -/
lemma degY1_4_mul_eq [IsDomain R] {A B : Poly4 R} (hA : A ≠ 0) (hB : B ≠ 0) :
    degY1P4 (A * B) = degY1P4 A + degY1P4 B :=
  natDegree_mul hA hB

end Gradings

/-! ## Section 3: Evaluation Maps on `Poly2`, `Poly3`, `Poly4` -/

noncomputable section EvalMaps

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate `H ∈ R[z][y₀]` at `(z₀, y₀)`. -/
@[expose] def eval2 (z₀ y₀ : R) (H : Poly2 R) : R :=
  (H.map (evalRingHom z₀)).eval y₀

/-- Ring homomorphism version of `eval2 z₀ y₀`. -/
@[expose] def eval2Hom (z₀ y₀ : R) : Poly2 R →+* R :=
  (evalRingHom y₀).comp (mapRingHom (evalRingHom z₀))

lemma eval2Hom_apply (z₀ y₀ : R) (H : Poly2 R) : eval2Hom z₀ y₀ H = eval2 z₀ y₀ H := rfl

/-- Evaluate `P ∈ R[z][y₀][y₁]` at `(z₀, y₀, y₁)`. -/
@[expose] def eval3 (z₀ y₀ y₁ : R) (P : Poly3 R) : R :=
  (P.map (eval2Hom z₀ y₀)).eval y₁

/-- Ring homomorphism version of `eval3 z₀ y₀ y₁`. -/
@[expose] def eval3Hom (z₀ y₀ y₁ : R) : Poly3 R →+* R :=
  (evalRingHom y₁).comp (mapRingHom (eval2Hom z₀ y₀))

lemma eval3Hom_apply (z₀ y₀ y₁ : R) (P : Poly3 R) : eval3Hom z₀ y₀ y₁ P = eval3 z₀ y₀ y₁ P := rfl

/-- Lift a ring homomorphism `φ : R →+* S` to `Poly1`. -/
@[expose] def mapPoly1 (φ : R →+* S) : Poly1 R →+* Poly1 S := mapRingHom φ

/-- Lift a ring homomorphism `φ : R →+* S` to `Poly2`. -/
@[expose] def mapPoly2 (φ : R →+* S) : Poly2 R →+* Poly2 S := mapRingHom (mapPoly1 φ)

/-- Lift a ring homomorphism `φ : R →+* S` to `Poly3`. -/
@[expose] def mapPoly3 (φ : R →+* S) : Poly3 R →+* Poly3 S := mapRingHom (mapPoly2 φ)

/-- Lift a ring homomorphism `φ : R →+* S` to `Poly4`. -/
@[expose] def mapPoly4 (φ : R →+* S) : Poly4 R →+* Poly4 S :=
  mapRingHom (mapRingHom (mapRingHom (mapRingHom φ)))

/-- Evaluate `X = x₀` inside `(Poly1 R)[X]`, landing in `Poly1 R`. -/
@[expose] def evalXZX (x₀ : R) : (Poly1 R)[X] →+* Poly1 R :=
  evalRingHom (C x₀)

/-- Evaluate `X = x₀` inside `Poly4 R = R[z][X][Y₀][Y₁]`, landing in `Poly3 R = R[z][y₀][y₁]`. -/
@[expose] def evalX4 (x₀ : R) : Poly4 R →+* Poly3 R :=
  mapRingHom (mapRingHom (evalXZX x₀))

/-- Ring homomorphism evaluating `G ∈ R[z][X][Y₀][Y₁]` on a parameter `z₀` and jet `(f, f')`. -/
@[expose] def evalJet4Hom (z₀ : R) (f : R[X]) : Poly4 R →+* R[X] :=
  (evalRingHom f.derivative).comp
    (mapRingHom ((evalRingHom f).comp (mapRingHom (mapRingHom (evalRingHom z₀)))))

/-- Evaluate `G ∈ R[z][X][Y₀][Y₁]` on a parameter `z₀` and jet `(f, f')`, landing in `R[X]`. -/
@[expose] def evalJet4 (z₀ : R) (f : R[X]) (G : Poly4 R) : R[X] :=
  evalJet4Hom z₀ f G

lemma evalJet4_mul (z₀ : R) (f : R[X]) (G₁ G₂ : Poly4 R) :
    evalJet4 z₀ f (G₁ * G₂) = evalJet4 z₀ f G₁ * evalJet4 z₀ f G₂ :=
  map_mul _ _ _

lemma evalJet4_add (z₀ : R) (f : R[X]) (G₁ G₂ : Poly4 R) :
    evalJet4 z₀ f (G₁ + G₂) = evalJet4 z₀ f G₁ + evalJet4 z₀ f G₂ :=
  map_add _ _ _

lemma evalX4_derivative (x₀ : R) (G : Poly4 R) :
    evalX4 x₀ G.derivative = (evalX4 x₀ G).derivative := by
  simp [evalX4, Polynomial.derivative_map]

lemma evalX4_degZ3_le (x₀ : R) (G : Poly4 R) : degZ3 (evalX4 x₀ G) ≤ degZ4 G := by
  rw [degZ3_le_iff]
  intro i₁ i₀
  have hc : ((evalX4 x₀ G).coeff i₁).coeff i₀ = evalXZX x₀ ((G.coeff i₁).coeff i₀) := by
    simp [evalX4, coeff_map]
  rw [hc, evalXZX, coe_evalRingHom, eval_eq_sum_range]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro ix _
  dsimp only [Function.comp_apply]
  have hC : (C x₀ : Poly1 R) ^ ix = C (x₀ ^ ix) := by rw [C_pow]
  rw [hC]
  exact le_trans natDegree_mul_le
    (by rw [natDegree_C, add_zero]; exact degZ4_le_iff.mp (le_refl (degZ4 G)) i₁ i₀ ix)

lemma evalX4_degTot3_le (x₀ : R) (G : Poly4 R) : degTot3 (evalX4 x₀ G) ≤ degTot4 G := by
  rw [degTot3_le_iff]
  intro i₁ i₀ hne
  have hc : ((evalX4 x₀ G).coeff i₁).coeff i₀ = evalXZX x₀ ((G.coeff i₁).coeff i₀) := by
    simp [evalX4, coeff_map]
  rw [hc] at hne
  have hne0 : (G.coeff i₁).coeff i₀ ≠ 0 := fun hz => hne (by simp [hz])
  exact degTot4_le_iff.mp le_rfl i₁ i₀ hne0

lemma evalX4_degY1_3_le (x₀ : R) (G : Poly4 R) : degY1P3 (evalX4 x₀ G) ≤ degY1P4 G := by
  exact natDegree_map_le

/-- Compatibility between `evalJet4` evaluated at `x₀` and `eval3` of `evalX4 x₀`. -/
lemma eval_evalJet4_eq_eval3_evalX4 (z₀ x₀ : R) (f : R[X]) (G : Poly4 R) :
    (evalJet4 z₀ f G).eval x₀ =
      eval3 z₀ (f.eval x₀) (f.derivative.eval x₀) (evalX4 x₀ G) := by
  let lhs : Poly4 R →+* R := (evalRingHom x₀).comp (evalJet4Hom z₀ f)
  let rhs : Poly4 R →+* R := (eval3Hom z₀ (f.eval x₀) (f.derivative.eval x₀)).comp (evalX4 x₀)
  change lhs G = rhs G
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [lhs, rhs, evalJet4Hom, eval3Hom, eval2Hom, evalX4, evalXZX]
        · simp [lhs, rhs, evalJet4Hom, eval3Hom, eval2Hom, evalX4, evalXZX]
      · simp [lhs, rhs, evalJet4Hom, eval3Hom, eval2Hom, evalX4, evalXZX]
    · simp [lhs, rhs, evalJet4Hom, eval3Hom, eval2Hom, evalX4, evalXZX]
  · simp [lhs, rhs, evalJet4Hom, eval3Hom, eval2Hom, evalX4, evalXZX]

/-- `mapPoly4` compatibility with `evalJet4`. -/
lemma map_evalJet4_eq (φ : R →+* S) (z₀ : R) (f : R[X]) (G : Poly4 R) :
    (evalJet4 z₀ f G).map φ = evalJet4 (φ z₀) (f.map φ) (mapPoly4 φ G) := by
  let lhs : Poly4 R →+* S[X] := (mapRingHom φ).comp (evalJet4Hom z₀ f)
  let rhs : Poly4 R →+* S[X] := (evalJet4Hom (φ z₀) (f.map φ)).comp (mapPoly4 φ)
  change lhs G = rhs G
  suffices h : lhs = rhs by rw [h]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [lhs, rhs, evalJet4Hom, mapPoly4]
        · simp [lhs, rhs, evalJet4Hom, mapPoly4]
      · simp [lhs, rhs, evalJet4Hom, mapPoly4]
    · simp [lhs, rhs, evalJet4Hom, mapPoly4]
  · simp [lhs, rhs, evalJet4Hom, mapPoly4, Polynomial.derivative_map]

/-- Degree preservation of `mapPoly4` under an injective ring homomorphism. -/
lemma degZ4_mapPoly4_eq {φ : R →+* S} (hφ : Function.Injective φ) (G : Poly4 R) :
    degZ4 (mapPoly4 φ G) = degZ4 G := by
  apply le_antisymm
  · rw [degZ4_le_iff]; intro i₁ i₀ ix
    have hc : (((mapPoly4 φ G).coeff i₁).coeff i₀).coeff ix =
        ((((G.coeff i₁).coeff i₀).coeff ix).map φ) := by
      simp [mapPoly4, coeff_map]
    rw [hc, natDegree_map_eq_of_injective hφ]
    exact degZ4_le_iff.mp le_rfl i₁ i₀ ix
  · rw [degZ4_le_iff]; intro i₁ i₀ ix
    have hc : (((mapPoly4 φ G).coeff i₁).coeff i₀).coeff ix =
        ((((G.coeff i₁).coeff i₀).coeff ix).map φ) := by
      simp [mapPoly4, coeff_map]
    have h := degZ4_le_iff.mp (le_refl (degZ4 (mapPoly4 φ G))) i₁ i₀ ix
    rwa [hc, natDegree_map_eq_of_injective hφ] at h

lemma degTot4_mapPoly4_eq {φ : R →+* S} (hφ : Function.Injective φ) (G : Poly4 R) :
    degTot4 (mapPoly4 φ G) = degTot4 G := by
  have hφ2 : Function.Injective (mapRingHom (mapRingHom φ)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hφ)
  apply le_antisymm
  · rw [degTot4_le_iff]; intro i₁ i₀ hne
    have hc : ((mapPoly4 φ G).coeff i₁).coeff i₀ =
        (mapRingHom (mapRingHom φ)) ((G.coeff i₁).coeff i₀) := by
      simp [mapPoly4, coeff_map]
    rw [hc] at hne
    have hne' : (G.coeff i₁).coeff i₀ ≠ 0 := fun hz => hne (by simp [hz])
    exact degTot4_le_iff.mp le_rfl i₁ i₀ hne'
  · rw [degTot4_le_iff]; intro i₁ i₀ hne
    have hc : ((mapPoly4 φ G).coeff i₁).coeff i₀ =
        (mapRingHom (mapRingHom φ)) ((G.coeff i₁).coeff i₀) := by
      simp [mapPoly4, coeff_map]
    have hne' : ((mapPoly4 φ G).coeff i₁).coeff i₀ ≠ 0 := by
      rw [hc]
      intro hz
      exact hne (hφ2 (by simpa using hz))
    exact degTot4_le_iff.mp le_rfl i₁ i₀ hne'

lemma degY1_4_mapPoly4_eq {φ : R →+* S} (hφ : Function.Injective φ) (G : Poly4 R) :
    degY1P4 (mapPoly4 φ G) = degY1P4 G := by
  have hφ3 : Function.Injective (mapRingHom (mapRingHom (mapRingHom φ))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ hφ))
  exact natDegree_map_eq_of_injective hφ3 G

lemma mapPoly4_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (mapPoly4 φ) :=
  Polynomial.map_injective _
    (Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ hφ)))

/-- Weighted degree bound on `evalJet4 z₀ f G` for `deg f < K`. -/
lemma natDegree_evalJet4_le {K : ℕ} (hK : 2 ≤ K) (z₀ : R) (f : R[X])
    (hf : f.natDegree ≤ K - 1) (G : Poly4 R) :
    (evalJet4 z₀ f G).natDegree ≤ wdeg4 (K - 1) G := by
  have hfd : f.derivative.natDegree ≤ K - 2 := by
    have := natDegree_derivative_le f
    omega
  rw [evalJet4, evalJet4Hom]
  dsimp [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom]
  rw [eval_eq_sum_range]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro i₁ _
  dsimp only [Function.comp_apply]
  rw [coeff_map]
  by_cases h1 : G.coeff i₁ = 0
  · simp [h1]
  · rw [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, eval_eq_sum_range, Finset.sum_mul]
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
    intro i₀ _
    dsimp only [Function.comp_apply]
    rw [coeff_map]
    by_cases h0 : (G.coeff i₁).coeff i₀ = 0
    · simp [h0]
    · rw [Polynomial.as_sum_range_C_mul_X_pow ((G.coeff i₁).coeff i₀), map_sum,
          Finset.sum_mul, Finset.sum_mul]
      refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
      intro ix _
      dsimp only [Function.comp_apply]
      by_cases hx : ((G.coeff i₁).coeff i₀).coeff ix = 0
      · simp [hx]
      · have hw := wdeg4_le_iff.mp (le_refl (wdeg4 (K - 1) G)) i₁ i₀ ix hx
        have hstep : ((K - 1) - 1) = K - 2 := by omega
        rw [hstep] at hw
        have hmap : Polynomial.map (evalRingHom z₀)
          (C (((G.coeff i₁).coeff i₀).coeff ix) * X ^ ix) =
            C ((((G.coeff i₁).coeff i₀).coeff ix).eval z₀) * X ^ ix := by
          simp
        rw [coe_mapRingHom, hmap]
        have h1' : (C ((((G.coeff i₁).coeff i₀).coeff ix).eval z₀) * X ^ ix * f ^ i₀ *
            f.derivative ^ i₁).natDegree ≤ ix + (K - 1) * i₀ + (K - 2) * i₁ := by
          refine le_trans natDegree_mul_le ?_
          refine Nat.add_le_add ?_
            (le_trans natDegree_pow_le (by rw [mul_comm]; exact Nat.mul_le_mul_right i₁ hfd))
          refine le_trans natDegree_mul_le ?_
          refine Nat.add_le_add ?_
            (le_trans natDegree_pow_le (by rw [mul_comm]; exact Nat.mul_le_mul_right i₀ hf))
          exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le ix)
        exact le_trans h1' hw

end EvalMaps

end Papers.grand_capacity_rs
