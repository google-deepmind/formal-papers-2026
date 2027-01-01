module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.grand_capacity_rs.CauchyKowalewski
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Lemma 4.1: Weighted Sylvester Degree Shave and Resultant Non-Vanishing

Establishes the abstract weighted Sylvester determinant degree bound, concrete degree shave
`L_0 * B_P + B_1 * T_P - B_1 * B_P` (`sylvester_shaveR1_sub`), `epsResultant`, and
irreducible resultant non-vanishing.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.grand_capacity_rs

/-! ## Section 1: Abstract Weighted Sylvester Determinant Degree Bound -/

section AbstractSylvester

variable {R : Type*} [CommRing R]

private lemma deg_sum_le {ι : Type*} (deg : R → ℕ) (h0 : deg 0 = 0)
    (hadd : ∀ x y : R, deg (x + y) ≤ max (deg x) (deg y))
    (s : Finset ι) (f : ι → R) (B : ℕ) (hf : ∀ i ∈ s, deg (f i) ≤ B) :
    deg (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (hadd _ _) (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma deg_prod_le {ι : Type*} (deg : R → ℕ) (h1 : deg 1 = 0)
    (hmul : ∀ x y : R, deg (x * y) ≤ deg x + deg y)
    (s : Finset ι) (f : ι → R) :
    deg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, deg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (hmul _ _) (Nat.add_le_add_left ih _)

private lemma deg_units_int_smul_le (deg : R → ℕ)
    (hneg : ∀ x : R, deg (-x) ≤ deg x) (u : ℤˣ) (x : R) :
    deg (u • x) ≤ deg x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa [Units.smul_def] using hneg x

private lemma fin_sum_univ_val_add (m n : ℕ) :
    (∑ i : Fin (m + n), (i : ℕ)) =
      (∑ j₁ : Fin m, (j₁ : ℕ)) + (∑ j₂ : Fin n, (j₂ : ℕ)) + m * n := by
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Abstract weighted Sylvester degree bound:**
For any subadditive degree function `deg : R -> Nat` and weight `alpha : Nat`, if
`deg (f.coeff k) + alpha * k <= T_f` for all `k <= m` and
`deg (g.coeff k) + alpha * k <= T_g` for all `k <= n`, then
`deg (Polynomial.resultant f g m n) + alpha * (m * n) <= n * T_f + m * T_g`. -/
theorem resultant_deg_weighted_le
    (deg : R → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y : R, deg (x + y) ≤ max (deg x) (deg y))
    (hneg : ∀ x : R, deg (-x) ≤ deg x)
    (hmul : ∀ x y : R, deg (x * y) ≤ deg x + deg y)
    (f g : R[X]) (m n α T_f T_g : ℕ)
    (hf : ∀ k, k ≤ m → deg (f.coeff k) + α * k ≤ T_f)
    (hg : ∀ k, k ≤ n → deg (g.coeff k) + α * k ≤ T_g) :
    deg (Polynomial.resultant f g m n) + α * (m * n) ≤ n * T_f + m * T_g := by
  by_cases hbound : α * (m * n) ≤ n * T_f + m * T_g
  · rw [Polynomial.resultant, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin (m + n)),
        deg ((Equiv.Perm.sign σ) • ∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j) +
          α * (m * n) ≤ n * T_f + m * T_g := by
      intro σ
      refine le_trans (Nat.add_le_add_right (deg_units_int_smul_le deg hneg _ _) _) ?_
      by_cases hzero : ∃ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j = 0
      · obtain ⟨j₀, hj₀⟩ := hzero
        have hp0 : (∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
        rw [hp0, h0, zero_add]
        exact hbound
      · push Not at hzero
        have hprod := deg_prod_le deg h1 hmul Finset.univ
          (fun j : Fin (m + n) => Polynomial.sylvester f g m n (σ j) j)
        have hcol1 : ∀ j₁ : Fin m,
            deg (Polynomial.sylvester f g m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)) +
              α * ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) ≤ T_g + α * (j₁ : ℕ) := by
          intro j₁
          have hne := hzero (Fin.castAdd n j₁)
          rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
          have hmem : ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) ∈
              Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + n) := by
            by_contra hnot
            exact hne (by simp [hnot])
          rw [ite_eq_left hmem]
          rcases hmem with ⟨hlo, hhi⟩
          have hk : ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) - (j₁ : ℕ) ≤ n := by omega
          have hgk := hg _ hk
          have heq : α * ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) =
              α * (((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) - (j₁ : ℕ)) + α * (j₁ : ℕ) := by
            have : ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) =
                (((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ) - (j₁ : ℕ)) + (j₁ : ℕ) := by omega
            conv_lhs => rw [this]
            ring
          omega
        have hcol2 : ∀ j₂ : Fin n,
            deg (Polynomial.sylvester f g m n (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)) +
              α * ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) ≤ T_f + α * (j₂ : ℕ) := by
          intro j₂
          have hne := hzero (Fin.natAdd m j₂)
          rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
          have hmem : ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) ∈
              Set.Icc (j₂ : ℕ) ((j₂ : ℕ) + m) := by
            by_contra hnot
            exact hne (by simp [hnot])
          rw [ite_eq_left hmem]
          rcases hmem with ⟨hlo, hhi⟩
          have hk : ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) - (j₂ : ℕ) ≤ m := by omega
          have hfk := hf _ hk
          have heq : α * ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) =
              α * (((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) - (j₂ : ℕ)) + α * (j₂ : ℕ) := by
            have : ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) =
                (((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ) - (j₂ : ℕ)) + (j₂ : ℕ) := by omega
            conv_lhs => rw [this]
            ring
          omega
        have hsum1 :
            (∑ j₁ : Fin m,
              (deg (Polynomial.sylvester f g m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)) +
                α * ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ))) ≤
            m * T_g + α * (∑ j₁ : Fin m, (j₁ : ℕ)) := by
          calc ∑ j₁ : Fin m,
                (deg (Polynomial.sylvester f g m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)) +
                  α * ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ))
              ≤ ∑ j₁ : Fin m, (T_g + α * (j₁ : ℕ)) := Finset.sum_le_sum fun j₁ _ => hcol1 j₁
            _ = m * T_g + α * (∑ j₁ : Fin m, (j₁ : ℕ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, ← Finset.mul_sum]
        have hsum2 :
            (∑ j₂ : Fin n,
              (deg (Polynomial.sylvester f g m n (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)) +
                α * ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ))) ≤
            n * T_f + α * (∑ j₂ : Fin n, (j₂ : ℕ)) := by
          calc ∑ j₂ : Fin n,
                (deg (Polynomial.sylvester f g m n (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)) +
                  α * ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ))
              ≤ ∑ j₂ : Fin n, (T_f + α * (j₂ : ℕ)) := Finset.sum_le_sum fun j₂ _ => hcol2 j₂
            _ = n * T_f + α * (∑ j₂ : Fin n, (j₂ : ℕ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, ← Finset.mul_sum]
        have htotal_lhs :
            (∑ j : Fin (m + n), deg (Polynomial.sylvester f g m n (σ j) j)) +
              α * (∑ i : Fin (m + n), (i : ℕ)) =
            (∑ j₁ : Fin m,
              (deg (Polynomial.sylvester f g m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)) +
                α * ((σ (Fin.castAdd n j₁) : Fin (m + n)) : ℕ))) +
            (∑ j₂ : Fin n,
              (deg (Polynomial.sylvester f g m n (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)) +
                α * ((σ (Fin.natAdd m j₂) : Fin (m + n)) : ℕ))) := by
          have hperm : (∑ j : Fin (m + n), ((σ j : Fin (m + n)) : ℕ)) =
              ∑ i : Fin (m + n), (i : ℕ) :=
            Equiv.sum_comp σ (fun i : Fin (m + n) => (i : ℕ))
          rw [← hperm, Finset.mul_sum, ← Finset.sum_add_distrib, Fin.sum_univ_add]
        have hval := fin_sum_univ_val_add m n
        have hcancel :
            α * (∑ i : Fin (m + n), (i : ℕ)) =
              α * (∑ j₁ : Fin m, (j₁ : ℕ)) + α * (∑ j₂ : Fin n, (j₂ : ℕ)) + α * (m * n) := by
          rw [hval]; ring
        have hcomb := Nat.add_le_add hsum1 hsum2
        rw [← htotal_lhs, hcancel] at hcomb
        omega
    have hsum_deg :
        deg (∑ σ : Equiv.Perm (Fin (m + n)),
          (Equiv.Perm.sign σ) • ∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j) ≤
        n * T_f + m * T_g - α * (m * n) := by
      refine deg_sum_le deg h0 hadd Finset.univ _ _ fun σ _ => ?_
      have h := hterm σ
      omega
    omega
  · -- When `α * (m * n) > n * T_f + m * T_g`, we check the vacuous case:
    -- `m > 0`, `n > 0`, `α > 0`, and either `f = 0` or `g = 0` or both have `deg = 0`:
    -- in fact `hf m le_rfl` gives `α * m ≤ T_f` and `hg n le_rfl` gives `α * n ≤ T_g`,
    -- so `n * T_f + m * T_g ≥ 2 * α * (m * n) ≥ α * (m * n)` always.
    exfalso
    have hfm : α * m ≤ T_f := by have := hf m le_rfl; omega
    have hgn : α * n ≤ T_g := by have := hg n le_rfl; omega
    have h1' : n * (α * m) ≤ n * T_f := Nat.mul_le_mul_left n hfm
    have h2' : m * (α * n) ≤ m * T_g := Nat.mul_le_mul_left m hgn
    have h3' : α * (m * n) = n * (α * m) := by ring
    omega

/-- Plain Sylvester resultant degree bound (`alpha = 0`). -/
theorem resultant_deg_le
    (deg : R → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y : R, deg (x + y) ≤ max (deg x) (deg y))
    (hneg : ∀ x : R, deg (-x) ≤ deg x)
    (hmul : ∀ x y : R, deg (x * y) ≤ deg x + deg y)
    (f g : R[X]) (m n T_f T_g : ℕ)
    (hf : ∀ k, k ≤ m → deg (f.coeff k) ≤ T_f)
    (hg : ∀ k, k ≤ n → deg (g.coeff k) ≤ T_g) :
    deg (Polynomial.resultant f g m n) ≤ n * T_f + m * T_g := by
  have h := resultant_deg_weighted_le deg h0 h1 hadd hneg hmul f g m n 0 T_f T_g
    (fun k hk => by simpa using hf k hk) (fun k hk => by simpa using hg k hk)
  simpa using h

/-- Weighted Sylvester resultant degree bound (`alpha = 1`). -/
theorem resultant_deg_shave_le
    (deg : R → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y : R, deg (x + y) ≤ max (deg x) (deg y))
    (hneg : ∀ x : R, deg (-x) ≤ deg x)
    (hmul : ∀ x y : R, deg (x * y) ≤ deg x + deg y)
    (f g : R[X]) (m n T_f T_g : ℕ)
    (hf : ∀ k, k ≤ m → deg (f.coeff k) + k ≤ T_f)
    (hg : ∀ k, k ≤ n → deg (g.coeff k) + k ≤ T_g) :
    deg (Polynomial.resultant f g m n) + m * n ≤ n * T_f + m * T_g := by
  have h := resultant_deg_weighted_le deg h0 h1 hadd hneg hmul f g m n 1 T_f T_g
    (fun k hk => by simpa using hf k hk) (fun k hk => by simpa using hg k hk)
  simpa using h

/-- Common-root vanishing of the Sylvester resultant. -/
theorem resultant_eq_zero_of_common_root
    (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hmn : m ≠ 0 ∨ n ≠ 0) {r : R} (hfr : f.eval r = 0) (hgr : g.eval r = 0) :
    Polynomial.resultant f g m n = 0 := by
  obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  have hev := congrArg (Polynomial.eval r) hpq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hfr, hgr,
    zero_mul, add_zero] at hev
  exact hev.symm

/-- Common-root vanishing of a specialized resultant along a ring homomorphism `phi : R ->+* S`. -/
theorem resultant_map_eq_zero_of_common_root
    {S : Type*} [CommRing S] (φ : R →+* S)
    (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hmn : m ≠ 0 ∨ n ≠ 0) {r : S}
    (hfr : (f.map φ).eval r = 0) (hgr : (g.map φ).eval r = 0) :
    φ (Polynomial.resultant f g m n) = 0 := by
  rw [← Polynomial.resultant_map_map f g m n φ]
  exact resultant_eq_zero_of_common_root (f.map φ) (g.map φ)
    (le_trans natDegree_map_le hf) (le_trans natDegree_map_le hg) hmn hfr hgr

end AbstractSylvester

/-! ## Section 2: Weighted Sylvester Shave (Lemma 4.1), Epsilon-Resultant, and Discriminant -/

section ConcreteBounds

variable {K : Type*} [Field K]

/-- **Lemma 4.1 (Weighted Sylvester Degree Shave):**
For `C_0, P : Poly3 K` with `degZ3 <= A, dPz`, `degTot3 <= L_0, T_P`, and `degY1P3 <= B_1, B_P`,
the Sylvester resultant `R = Res_{y_1}(C_0, P)` of formal degrees `(B_1, B_P)` satisfies:
`degZ2 R <= A * B_P + B_1 * dPz` and `degY0_2 R + B_1 * B_P <= L_0 * B_P + B_1 * T_P`. -/
theorem sylvester_shaveR1 (C₀ P : Poly3 K) {A L₀ B₁ dPz TP BP : ℕ}
    (hCz : degZ3 C₀ ≤ A) (hCtot : degTot3 C₀ ≤ L₀) (hCy1 : degY1P3 C₀ ≤ B₁)
    (hPz : degZ3 P ≤ dPz) (hPtot : degTot3 P ≤ TP) (hPy1 : degY1P3 P ≤ BP)
    (hLB : B₁ ≤ L₀) (hTB : BP ≤ TP) :
    degZ2 (Polynomial.resultant C₀ P B₁ BP) ≤ A * BP + B₁ * dPz ∧
    degY0_2 (Polynomial.resultant C₀ P B₁ BP) + B₁ * BP ≤ L₀ * BP + B₁ * TP := by
  have _ := hCy1
  have _ := hPy1
  have h1z : degZ2 (1 : Poly2 K) = 0 := by
    simpa [degZ2_C] using (Nat.eq_zero_of_le_zero (by simpa using degZ2_C (1 : Poly1 K)))
  have h1y : degY0_2 (1 : Poly2 K) = 0 := by simp [degY0_2]
  constructor
  · have hz := resultant_deg_le (degZ2 (R := K)) degZ2_zero h1z degZ2_add_le
      (fun x => le_of_eq (degZ2_neg x)) degZ2_mul_le C₀ P B₁ BP A dPz
      (fun k _ => degZ2_le_iff.mpr (degZ3_le_iff.mp hCz k))
      (fun k _ => degZ2_le_iff.mpr (degZ3_le_iff.mp hPz k))
    simpa [mul_comm] using hz
  · have hy := resultant_deg_shave_le (degY0_2 (R := K)) (by simp [degY0_2]) h1y
      natDegree_add_le (fun x => le_of_eq (natDegree_neg x))
      (fun _ _ => natDegree_mul_le) C₀ P B₁ BP L₀ TP
      (fun k hk => by
        by_cases h0 : C₀.coeff k = 0
        · simp [degY0_2, h0]; omega
        · have h := degTot3_le_iff.mp hCtot k (C₀.coeff k).natDegree
            (Polynomial.leadingCoeff_ne_zero.mpr h0)
          simpa [degY0_2] using h)
      (fun k hk => by
        by_cases h0 : P.coeff k = 0
        · simp [degY0_2, h0]; omega
        · have h := degTot3_le_iff.mp hPtot k (P.coeff k).natDegree
            (Polynomial.leadingCoeff_ne_zero.mpr h0)
          simpa [degY0_2] using h)
    have hcomm : BP * L₀ + B₁ * TP = L₀ * BP + B₁ * TP := by ring
    omega

/-- Subtraction form of Lemma 4.1:
`degY0_2 (Res_{y_1}(C_0, P)) <= L_0 * B_P + B_1 * T_P - B_1 * B_P`.
-/
theorem sylvester_shaveR1_sub (C₀ P : Poly3 K) {A L₀ B₁ dPz TP BP : ℕ}
    (hCz : degZ3 C₀ ≤ A) (hCtot : degTot3 C₀ ≤ L₀) (hCy1 : degY1P3 C₀ ≤ B₁)
    (hPz : degZ3 P ≤ dPz) (hPtot : degTot3 P ≤ TP) (hPy1 : degY1P3 P ≤ BP)
    (hLB : B₁ ≤ L₀) (hTB : BP ≤ TP) :
    degZ2 (Polynomial.resultant C₀ P B₁ BP) ≤ A * BP + B₁ * dPz ∧
    degY0_2 (Polynomial.resultant C₀ P B₁ BP) ≤ L₀ * BP + B₁ * TP - B₁ * BP := by
  obtain ⟨hz, hy⟩ := sylvester_shaveR1 C₀ P hCz hCtot hCy1 hPz hPtot hPy1 hLB hTB
  exact ⟨hz, by omega⟩

/-- The `eps`-perturbed Sylvester resultant `Res_{y_1}(C_0, P + eps)` in `(Poly2 K)[eps]`. -/
@[expose] noncomputable def epsResultant (C₀ P : Poly3 K) (d₀ BP : ℕ) : (Poly2 K)[X] :=
  @Polynomial.resultant (Poly2 K)[X] _
    (C₀.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X]))
    (P.map (Polynomial.C : Poly2 K →+* (Poly2 K)[X]) +
      Polynomial.C (Polynomial.X : (Poly2 K)[X]))
    d₀ BP

private noncomputable def supDegPoly {A : Type*} [CommRing A]
    (deg : A → ℕ) (q : A[X]) : ℕ :=
  q.support.sup fun r => deg (q.coeff r)

private lemma supDegPoly_le_iff {A : Type*} [CommRing A]
    (deg : A → ℕ) (h0 : deg 0 = 0) {q : A[X]} {d : ℕ} :
    supDegPoly deg q ≤ d ↔ ∀ r, deg (q.coeff r) ≤ d := by
  constructor
  · intro h r
    by_cases hr : r ∈ q.support
    · exact le_trans (Finset.le_sup (f := fun r => deg (q.coeff r)) hr) h
    · rw [Polynomial.notMem_support_iff.mp hr, h0]; exact Nat.zero_le _
  · intro h
    exact Finset.sup_le fun r _ => h r

private lemma supDegPoly_zero {A : Type*} [CommRing A] (deg : A → ℕ) (h0 : deg 0 = 0) :
    supDegPoly deg (0 : A[X]) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [supDegPoly_le_iff deg h0]; intro i; simp [h0]

private lemma supDegPoly_one {A : Type*} [CommRing A] (deg : A → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0) :
    supDegPoly deg (1 : A[X]) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [supDegPoly_le_iff deg h0]; intro i; rw [coeff_one]; split_ifs <;> simp [h0, h1]

private lemma supDegPoly_add_le {A : Type*} [CommRing A] (deg : A → ℕ) (h0 : deg 0 = 0)
    (hadd : ∀ x y : A, deg (x + y) ≤ max (deg x) (deg y)) (p q : A[X]) :
    supDegPoly deg (p + q) ≤ max (supDegPoly deg p) (supDegPoly deg q) := by
  rw [supDegPoly_le_iff deg h0]; intro i; rw [coeff_add]
  exact le_trans (hadd _ _)
    (max_le_max ((supDegPoly_le_iff deg h0).mp le_rfl i) ((supDegPoly_le_iff deg h0).mp le_rfl i))

private lemma supDegPoly_neg_le {A : Type*} [CommRing A] (deg : A → ℕ) (h0 : deg 0 = 0)
    (hneg : ∀ x : A, deg (-x) ≤ deg x) (p : A[X]) :
    supDegPoly deg (-p) ≤ supDegPoly deg p := by
  rw [supDegPoly_le_iff deg h0]; intro i; rw [coeff_neg]
  exact le_trans (hneg _) ((supDegPoly_le_iff deg h0).mp le_rfl i)

private lemma supDegPoly_mul_le {A : Type*} [CommRing A] (deg : A → ℕ) (h0 : deg 0 = 0)
    (hadd : ∀ x y : A, deg (x + y) ≤ max (deg x) (deg y))
    (hmul : ∀ x y : A, deg (x * y) ≤ deg x + deg y) (p q : A[X]) :
    supDegPoly deg (p * q) ≤ supDegPoly deg p + supDegPoly deg q := by
  rw [supDegPoly_le_iff deg h0]; intro i; rw [coeff_mul]
  refine deg_sum_le deg h0 hadd _ _ _ fun x _ => ?_
  exact le_trans (hmul _ _)
    (Nat.add_le_add ((supDegPoly_le_iff deg h0).mp le_rfl x.1)
      ((supDegPoly_le_iff deg h0).mp le_rfl x.2))

private lemma supDegPoly_mul_natCast_le {A : Type*} [CommRing A] (deg : A → ℕ) (h0 : deg 0 = 0)
    (hnat : ∀ (a : A) (n : ℕ), deg (a * (n : A)) ≤ deg a) (p : A[X]) (n : ℕ) :
    supDegPoly deg (p * (n : A[X])) ≤ supDegPoly deg p := by
  rw [supDegPoly_le_iff deg h0]; intro i
  rw [← C_eq_natCast, coeff_mul_C]
  exact le_trans (hnat _ _) ((supDegPoly_le_iff deg h0).mp le_rfl i)

private lemma resultant_eps_abstract_le {A : Type*} [CommRing A]
    (deg : A → ℕ)
    (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y : A, deg (x + y) ≤ max (deg x) (deg y))
    (hneg : ∀ x : A, deg (-x) ≤ deg x)
    (hmul : ∀ x y : A, deg (x * y) ≤ deg x + deg y)
    (f g : A[X]) (m n α T_f T_g : ℕ)
    (hf : ∀ k, k ≤ m → deg (f.coeff k) + α * k ≤ T_f)
    (hg : ∀ k, k ≤ n → deg (g.coeff k) + α * k ≤ T_g) (r : ℕ) :
    deg ((@Polynomial.resultant A[X] _
      (f.map (Polynomial.C : A →+* A[X]))
      (g.map (Polynomial.C : A →+* A[X]) + Polynomial.C (Polynomial.X : A[X]))
      m n).coeff r) + α * (m * n) ≤ n * T_f + m * T_g := by
  have h0_s : supDegPoly deg (0 : A[X]) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [supDegPoly_le_iff deg h0]
    intro i; simp [h0]
  have h1_s : supDegPoly deg (1 : A[X]) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [supDegPoly_le_iff deg h0]
    intro i; rw [coeff_one]; split_ifs <;> simp [h0, h1]
  have hadd_s : ∀ p q : A[X],
      supDegPoly deg (p + q) ≤ max (supDegPoly deg p) (supDegPoly deg q) := by
    intro p q
    rw [supDegPoly_le_iff deg h0]
    intro i; rw [coeff_add]
    exact le_trans (hadd _ _)
      (max_le_max ((supDegPoly_le_iff deg h0).mp le_rfl i)
        ((supDegPoly_le_iff deg h0).mp le_rfl i))
  have hneg_s : ∀ p : A[X], supDegPoly deg (-p) ≤ supDegPoly deg p := by
    intro p
    rw [supDegPoly_le_iff deg h0]
    intro i; rw [coeff_neg]
    exact le_trans (hneg _) ((supDegPoly_le_iff deg h0).mp le_rfl i)
  have hmul_s : ∀ p q : A[X],
      supDegPoly deg (p * q) ≤ supDegPoly deg p + supDegPoly deg q := by
    intro p q
    rw [supDegPoly_le_iff deg h0]
    intro i; rw [coeff_mul]
    refine deg_sum_le deg h0 hadd _ _ _ fun x _ => ?_
    exact le_trans (hmul _ _)
      (Nat.add_le_add ((supDegPoly_le_iff deg h0).mp le_rfl x.1)
        ((supDegPoly_le_iff deg h0).mp le_rfl x.2))
  have hC_s : ∀ a : A, supDegPoly deg (Polynomial.C a) ≤ deg a := by
    intro a
    rw [supDegPoly_le_iff deg h0]
    intro i; rw [coeff_C]; split_ifs
    · exact le_rfl
    · rw [h0]; exact Nat.zero_le _
  have hX_s : supDegPoly deg (Polynomial.X : A[X]) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [supDegPoly_le_iff deg h0]
    intro i; rw [coeff_X]; split_ifs <;> simp [h0, h1]
  have hf_e : ∀ k, k ≤ m →
      supDegPoly deg ((f.map (Polynomial.C : A →+* A[X])).coeff k) + α * k ≤ T_f := by
    intro k hk
    rw [coeff_map]
    exact le_trans (Nat.add_le_add_right (hC_s (f.coeff k)) _) (hf k hk)
  have hg_e : ∀ k, k ≤ n →
      supDegPoly deg ((g.map (Polynomial.C : A →+* A[X]) +
        Polynomial.C (Polynomial.X : A[X])).coeff k) + α * k ≤ T_g := by
    intro k hk
    rw [coeff_add, coeff_map, coeff_C]
    split_ifs
    · have h1' : supDegPoly deg (Polynomial.C (g.coeff k) + Polynomial.X) ≤ deg (g.coeff k) := by
        refine le_trans (hadd_s _ _) (max_le (hC_s _) ?_)
        rw [hX_s]; exact Nat.zero_le _
      exact le_trans (Nat.add_le_add_right h1' _) (hg k hk)
    · rw [add_zero]
      exact le_trans (Nat.add_le_add_right (hC_s (g.coeff k)) _) (hg k hk)
  have hres := resultant_deg_weighted_le (supDegPoly deg) h0_s h1_s hadd_s hneg_s hmul_s
    (f.map (Polynomial.C : A →+* A[X]))
    (g.map (Polynomial.C : A →+* A[X]) + Polynomial.C (Polynomial.X : A[X]))
    m n α T_f T_g hf_e hg_e
  have hrc : deg ((@Polynomial.resultant A[X] _
      (f.map (Polynomial.C : A →+* A[X]))
      (g.map (Polynomial.C : A →+* A[X]) + Polynomial.C (Polynomial.X : A[X]))
      m n).coeff r) ≤
      supDegPoly deg (@Polynomial.resultant A[X] _
        (f.map (Polynomial.C : A →+* A[X]))
        (g.map (Polynomial.C : A →+* A[X]) + Polynomial.C (Polynomial.X : A[X]))
        m n) :=
    (supDegPoly_le_iff deg h0).mp le_rfl r
  omega

/-- **Epsilon-perturbed Lemma 4.1 (`sylvester_shaveR1_eps`):**
Every `eps`-coefficient `(epsResultant C_0 P d_0 B_P).coeff r : Poly2 K` obeys the exact
Lemma 4.1 degree bounds `(A * B_P + d_0 * dPz, L_0 * B_P + d_0 * T_P - d_0 * B_P)`. -/
theorem sylvester_shaveR1_eps (C₀ P : Poly3 K) {A L₀ d₀ dPz TP BP : ℕ}
    (hCz : degZ3 C₀ ≤ A) (hCtot : degTot3 C₀ ≤ L₀)
    (hPz : degZ3 P ≤ dPz) (hPtot : degTot3 P ≤ TP)
    (hdL : d₀ ≤ L₀) (hBT : BP ≤ TP) (r : ℕ) :
    degZ2 ((epsResultant C₀ P d₀ BP).coeff r) ≤ A * BP + d₀ * dPz ∧
    degY0_2 ((epsResultant C₀ P d₀ BP).coeff r) + d₀ * BP ≤ L₀ * BP + d₀ * TP := by
  have h1z : degZ2 (1 : Poly2 K) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using degZ2_C (1 : Poly1 K))
  have h1y : degY0_2 (1 : Poly2 K) = 0 := by simp [degY0_2]
  constructor
  · have hz := resultant_eps_abstract_le (A := Poly2 K) (degZ2 (R := K)) degZ2_zero h1z
      degZ2_add_le (fun x => le_of_eq (degZ2_neg x)) degZ2_mul_le C₀ P d₀ BP 0 A dPz
      (fun k _ => by simpa using degZ2_le_iff.mpr (degZ3_le_iff.mp hCz k))
      (fun k _ => by simpa using degZ2_le_iff.mpr (degZ3_le_iff.mp hPz k)) r
    have hcomm : BP * A + d₀ * dPz = A * BP + d₀ * dPz := by ring
    change degZ2 ((epsResultant C₀ P d₀ BP).coeff r) ≤ _
    dsimp only [epsResultant]
    omega
  · have hy := resultant_eps_abstract_le (A := Poly2 K) (degY0_2 (R := K)) (by simp [degY0_2]) h1y
      natDegree_add_le (fun x => le_of_eq (natDegree_neg x)) (fun _ _ => natDegree_mul_le)
      C₀ P d₀ BP 1 L₀ TP
      (fun k hk => by
        by_cases h0 : C₀.coeff k = 0
        · simp [degY0_2, h0]; omega
        · have h := degTot3_le_iff.mp hCtot k (C₀.coeff k).natDegree
            (Polynomial.leadingCoeff_ne_zero.mpr h0)
          simpa [degY0_2] using h)
      (fun k hk => by
        by_cases h0 : P.coeff k = 0
        · simp [degY0_2, h0]; omega
        · have h := degTot3_le_iff.mp hPtot k (P.coeff k).natDegree
            (Polynomial.leadingCoeff_ne_zero.mpr h0)
          simpa [degY0_2] using h) r
    have hcomm : BP * L₀ + d₀ * TP = L₀ * BP + d₀ * TP := by ring
    change degY0_2 ((epsResultant C₀ P d₀ BP).coeff r) + d₀ * BP ≤ _
    dsimp only [epsResultant]
    omega

/-- **Bivariate Bezout resultant bound:**
For `H, W : Poly2 K` with `degZ2 H <= aH`, `degY0_2 H <= dH`, `degZ2 W <= aW`, `degY0_2 W <= dW`,
the resultant `Res_{y_0}(H, W) : Poly1 K` has `z`-degree at most `aH * dW + dH * aW`. -/
theorem bivariate_bezout_degZ (H W : Poly2 K) {aH dH aW dW : ℕ}
    (hHz : degZ2 H ≤ aH) (hWz : degZ2 W ≤ aW) :
    (Polynomial.resultant H W dH dW).natDegree ≤ aH * dW + dH * aW := by
  have h := resultant_deg_le (Polynomial.natDegree (R := K)) natDegree_zero natDegree_one
    natDegree_add_le (fun x => le_of_eq (natDegree_neg x))
    (fun _ _ => natDegree_mul_le) H W dH dW aH aW
    (fun k _ => degZ2_le_iff.mp hHz k)
    (fun k _ => degZ2_le_iff.mp hWz k)
  have hcomm : dW * aH + dH * aW = aH * dW + dH * aW := by ring
  omega

private lemma degZ_r0_zero : degZR0 (0 : Poly3R0 K) = 0 := by
  simp [degZR0]

private lemma degZ_r0_one : degZR0 (1 : Poly3R0 K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degZ_r0_le_iff]
  intro i₀ it
  rw [coeff_one]
  split_ifs
  · rw [coeff_one]; split_ifs <;> simp
  · simp

private lemma degZ_r0_add_le (A B : Poly3R0 K) :
    degZR0 (A + B) ≤ max (degZR0 A) (degZR0 B) := by
  rw [degZ_r0_le_iff]
  intro i₀ it
  rw [coeff_add, coeff_add]
  exact le_trans (natDegree_add_le _ _)
    (max_le_max (degZ_r0_le_iff.mp le_rfl i₀ it) (degZ_r0_le_iff.mp le_rfl i₀ it))

private lemma degZ_r0_neg_le (A : Poly3R0 K) : degZR0 (-A) ≤ degZR0 A := by
  rw [degZ_r0_le_iff]
  intro i₀ it
  rw [coeff_neg, coeff_neg, natDegree_neg]
  exact degZ_r0_le_iff.mp le_rfl i₀ it

private lemma degZ_r0_mul_le (A B : Poly3R0 K) :
    degZR0 (A * B) ≤ degZR0 A + degZR0 B := by
  rw [degZ_r0_le_iff]
  intro i₀ it
  rw [coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
  refine deg_sum_le (Polynomial.natDegree (R :=
    K)) natDegree_zero natDegree_add_le _ _ _ fun x _ => ?_
  rw [Polynomial.lcoeff_apply, coeff_mul]
  refine deg_sum_le (Polynomial.natDegree (R :=
    K)) natDegree_zero natDegree_add_le _ _ _ fun y _ => ?_
  exact le_trans natDegree_mul_le
    (Nat.add_le_add (degZ_r0_le_iff.mp le_rfl x.1 y.1) (degZ_r0_le_iff.mp le_rfl x.2 y.2))

private lemma degZ4_derivative_le (G : Poly4 K) : degZ4 G.derivative ≤ degZ4 G := by
  rw [degZ4_le_iff]
  intro i₁ i₀ it
  rw [coeff_derivative, ← Nat.cast_succ, ← C_eq_natCast, coeff_mul_C, ← C_eq_natCast, coeff_mul_C]
  refine le_trans natDegree_mul_le ?_
  simp only [natDegree_natCast, add_zero]
  exact degZ4_le_iff.mp le_rfl (i₁ + 1) i₀ it

private lemma degTot4_derivative_le (G : Poly4 K) : degTot4 G.derivative ≤ degTot4 G - 1 := by
  rw [degTot4_le_iff]
  intro i₁ i₀ hne
  rw [coeff_derivative, ← Nat.cast_succ, ← C_eq_natCast, coeff_mul_C] at hne
  have hne' : (G.coeff (i₁ + 1)).coeff i₀ ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have h := degTot4_le_iff.mp le_rfl (i₁ + 1) i₀ hne'
  omega

private noncomputable def polyResDeriv {A : Type*} [CommRing A] (G : A[X]) (m : ℕ) : A :=
  Polynomial.resultant G G.derivative m (m - 1)

private lemma polyResDeriv_deg_le {A : Type*} [CommRing A]
    (deg : A → ℕ) (h0 : deg 0 = 0) (h1 : deg 1 = 0)
    (hadd : ∀ x y : A, deg (x + y) ≤ max (deg x) (deg y))
    (hneg : ∀ x : A, deg (-x) ≤ deg x)
    (hmul : ∀ x y : A, deg (x * y) ≤ deg x + deg y)
    (hnat : ∀ (a : A) (n : ℕ), deg (a * (n : A)) ≤ deg a)
    (G : A[X]) {m α T_f : ℕ} (hm : 1 ≤ m) (hα : α ≤ T_f)
    (hf : ∀ k, k ≤ m → deg (G.coeff k) + α * k ≤ T_f) :
    deg (polyResDeriv G m) + α * (m * (m - 1)) ≤ (m - 1) * T_f + m * (T_f - α) := by
  refine resultant_deg_weighted_le deg h0 h1 hadd hneg hmul G G.derivative m (m - 1) α
    T_f (T_f - α) hf fun k hk => ?_
  rw [coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one]
  have h1' : deg (G.coeff (k + 1) * ((k + 1 : ℕ) : A)) ≤ deg (G.coeff (k + 1)) := hnat _ _
  have hk1 : k + 1 ≤ m := by omega
  have hfk1 := hf (k + 1) hk1
  have hmul_s : α * (k + 1) = α * k + α := by ring
  omega

private lemma polyResDeriv_deg_le_sup {B : Type*} [CommRing B]
    (degB : B → ℕ) (h0 : degB 0 = 0) (h1 : degB 1 = 0)
    (hadd : ∀ x y : B, degB (x + y) ≤ max (degB x) (degB y))
    (hneg : ∀ x : B, degB (-x) ≤ degB x)
    (hmul : ∀ x y : B, degB (x * y) ≤ degB x + degB y)
    (hnat : ∀ (a : B) (n : ℕ), degB (a * (n : B)) ≤ degB a)
    (G : (B[X])[X]) {m T_f : ℕ} (hm : 1 ≤ m)
    (hf : ∀ k, k ≤ m → ∀ i₀, degB ((G.coeff k).coeff i₀) ≤ T_f) :
    supDegPoly degB (polyResDeriv G m) ≤ (2 * m - 1) * T_f := by
  have hz := polyResDeriv_deg_le (A := B[X]) (supDegPoly degB)
    (supDegPoly_zero degB h0) (supDegPoly_one degB h0 h1)
    (supDegPoly_add_le degB h0 hadd) (supDegPoly_neg_le degB h0 hneg)
    (supDegPoly_mul_le degB h0 hadd hmul) (supDegPoly_mul_natCast_le degB h0 hnat)
    G hm (Nat.zero_le T_f) (fun k hk => by
      rw [zero_mul, add_zero, supDegPoly_le_iff degB h0]
      exact hf k hk)
  have hmul_eq : (m - 1) * T_f + m * T_f = (2 * m - 1) * T_f := by
    set b := m - 1
    have hb : m = b + 1 := by omega
    have h2b : 2 * m - 1 = 2 * b + 1 := by omega
    rw [h2b, hb]; ring
  simp only [Nat.sub_zero, zero_mul, add_zero] at hz
  omega

private lemma polyResDeriv_deg_le_natDeg {B : Type*} [CommRing B]
    (G : (B[X])[X]) {m L₀ : ℕ} (hm : 1 ≤ m) (hL : m ≤ L₀)
    (hf : ∀ k, k ≤ m → (G.coeff k).natDegree + k ≤ L₀) :
    (polyResDeriv G m).natDegree + m ≤ (2 * m - 1) * L₀ := by
  have hL1 : 1 ≤ L₀ := le_trans hm hL
  have hnat_y : ∀ (a : B[X]) (n : ℕ), (a * (n : B[X])).natDegree ≤ a.natDegree := by
    intro a n
    refine le_trans natDegree_mul_le ?_
    simp only [natDegree_natCast, add_zero, le_rfl]
  have hy := polyResDeriv_deg_le (A := B[X]) (Polynomial.natDegree (R := B))
    natDegree_zero natDegree_one natDegree_add_le (fun x => le_of_eq (natDegree_neg x))
    (fun _ _ => natDegree_mul_le) hnat_y G hm hL1 (fun k hk => by simpa using hf k hk)
  have hle : (m - 1) * L₀ + m * (L₀ - 1) + m = (2 * m - 1) * L₀ := by
    set b := m - 1
    set l := L₀ - 1
    have hb : m = b + 1 := by omega
    have hl : L₀ = l + 1 := by omega
    have h2b : 2 * m - 1 = 2 * b + 1 := by omega
    rw [h2b, hb, hl]
    ring
  omega

private lemma degZ_ZX_zero : degZZX (0 : (Poly1 K)[X]) = 0 := by
  simp [degZZX]

private lemma degZ_ZX_one : degZZX (1 : (Poly1 K)[X]) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun k _ => ?_
  rw [coeff_one]; split_ifs <;> simp

private lemma degZ_ZX_le_iff {p : (Poly1 K)[X]} {d : ℕ} :
    degZZX p ≤ d ↔ ∀ k, (p.coeff k).natDegree ≤ d := by
  constructor
  · intro h k
    by_cases hk : k ∈ p.support
    · exact le_trans (Finset.le_sup (f := fun k => (p.coeff k).natDegree) hk) h
    · rw [Polynomial.notMem_support_iff.mp hk, natDegree_zero]; exact Nat.zero_le _
  · intro h
    exact Finset.sup_le fun k _ => h k

private lemma degZ_ZX_add_le (p q : (Poly1 K)[X]) :
    degZZX (p + q) ≤ max (degZZX p) (degZZX q) := by
  rw [degZ_ZX_le_iff]
  intro k
  rw [coeff_add]
  exact le_trans (natDegree_add_le _ _)
    (max_le_max (degZ_ZX_le_iff.mp le_rfl k) (degZ_ZX_le_iff.mp le_rfl k))

private lemma degZ_ZX_neg_le (p : (Poly1 K)[X]) : degZZX (-p) ≤ degZZX p := by
  rw [degZ_ZX_le_iff]
  intro k
  rw [coeff_neg, natDegree_neg]
  exact degZ_ZX_le_iff.mp le_rfl k

private lemma degZ_ZX_mul_le (p q : (Poly1 K)[X]) :
    degZZX (p * q) ≤ degZZX p + degZZX q := by
  rw [degZ_ZX_le_iff]
  intro k
  rw [coeff_mul]
  refine deg_sum_le (Polynomial.natDegree (R :=
    K)) natDegree_zero natDegree_add_le _ _ _ fun x _ => ?_
  exact le_trans natDegree_mul_le
    (Nat.add_le_add (degZ_ZX_le_iff.mp le_rfl x.1) (degZ_ZX_le_iff.mp le_rfl x.2))

private lemma degZ_r0_eq_supDegPoly (G₀ : ((Poly1 K)[X])[X]) :
    degZR0 G₀ = supDegPoly (degZZX (R := K)) G₀ := by
  rfl

/-- The `Y_1`-free resultant `Res_{Y_1}(G, dG/dY_1)` in `Poly3R0 K`. -/
noncomputable def resultantY1Deriv (G : Poly4 K) (B₁ : ℕ) : Poly3R0 K :=
  polyResDeriv (A := (Poly1 K)[X][X]) G B₁

/-- Sharpened `Y_0`-degree bound on `resultantY1Deriv`: `(resultantY1Deriv G B_1).natDegree + B_1 <=
(2 * B_1 - 1) * L_0`. -/
theorem resultant_Y1_deriv_natDegree_add_le (G : Poly4 K) {L₀ B₁ : ℕ}
    (hGtot : degTot4 G ≤ L₀) (hB1 : 1 ≤ B₁) (hBL : B₁ ≤ L₀) :
    (resultantY1Deriv G B₁).natDegree + B₁ ≤ (2 * B₁ - 1) * L₀ :=
  polyResDeriv_deg_le_natDeg (B := (Poly1 K)[X]) G hB1 hBL fun k hk => by
    by_cases h0 : G.coeff k = 0
    · simp [h0]; omega
    · have hnd : (G.coeff k).coeff (G.coeff k).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr h0
      have h := degTot4_le_iff.mp hGtot k (G.coeff k).natDegree hnd
      omega

/-- **Single-step `Res_{Y_1}(G, dG/dY_1)` degree bounds:**
For `G : Poly4 K` with `degZ4 G <= A`, `degTot4 G <= L_0`, `degY1P4 G <= B_1` (`1 <= B_1 <= L_0`),
the `Y_1`-free resultant `R_1 = resultantY1Deriv G B_1 : Poly3R0 K` obeys:
`degZR0 R_1 <= (2 * B_1 - 1) * A` and `R_1.natDegree <= (2 * B_1 - 1) * L_0`. -/
theorem resultant_Y1_deriv_deg_bounds (G : Poly4 K) {A L₀ B₁ : ℕ}
    (hGz : degZ4 G ≤ A) (hGtot : degTot4 G ≤ L₀) (hGy1 : degY1P4 G ≤ B₁)
    (hB1 : 1 ≤ B₁) (hBL : B₁ ≤ L₀) :
    degZR0 (resultantY1Deriv G B₁) ≤ (2 * B₁ - 1) * A ∧
    (resultantY1Deriv G B₁).natDegree ≤ (2 * B₁ - 1) * L₀ := by
  have _ := hGy1
  have hnat_zx : ∀ (a : (Poly1 K)[X]) (n : ℕ),
      degZZX (a * (n : (Poly1 K)[X])) ≤ degZZX a := by
    intro a n
    rw [degZ_ZX_le_iff]; intro k
    rw [← C_eq_natCast, coeff_mul_C]
    refine le_trans natDegree_mul_le ?_
    simp only [natDegree_natCast, add_zero]
    exact degZ_ZX_le_iff.mp le_rfl k
  constructor
  · rw [resultantY1Deriv, degZ_r0_eq_supDegPoly]
    exact polyResDeriv_deg_le_sup (B := (Poly1 K)[X]) (degZZX (R := K))
      degZ_ZX_zero degZ_ZX_one degZ_ZX_add_le degZ_ZX_neg_le degZ_ZX_mul_le hnat_zx
      G hB1 fun k _ i₀ => degZ_ZX_le_iff.mpr fun it => degZ4_le_iff.mp hGz k i₀ it
  · have h := resultant_Y1_deriv_natDegree_add_le G hGtot hB1 hBL
    omega

private lemma polyResDeriv_map_eq_zero_of_common_root {A S : Type*} [CommRing A] [CommRing S]
    (φ : A →+* S) (G : A[X]) {m : ℕ} (hm : 1 ≤ m) (hG : G.natDegree ≤ m) {r : S}
    (h0 : (G.map φ).eval r = 0) (h1 : (G.derivative.map φ).eval r = 0) :
    φ (polyResDeriv G m) = 0 :=
  resultant_map_eq_zero_of_common_root φ G G.derivative hG
    (le_trans (Polynomial.natDegree_derivative_le G) (Nat.sub_le_sub_right hG 1))
    (Or.inl (Nat.ne_of_gt hm)) h0 h1

/-- Common-root vanishing for `resultantY1Deriv`: if `evalJet4 z_0 f G = 0` and
`evalJet4 z_0 f G.derivative = 0`, then `evalJet3R0 z_0 f (resultantY1Deriv G B_1) = 0`. -/
theorem resultantY1Deriv_evalJet3_eq_zero (G : Poly4 K) (z₀ : K) (f : K[X]) {B₁ : ℕ}
    (hB1 : 1 ≤ B₁) (hGdeg : degY1P4 G ≤ B₁)
    (h0 : evalJet4 z₀ f G = 0) (h1 : evalJet4 z₀ f G.derivative = 0) :
    evalJet3R0 z₀ f (resultantY1Deriv G B₁) = 0 := by
  exact polyResDeriv_map_eq_zero_of_common_root (A := (Poly1 K)[X][X]) (S := K[X])
    (evalJet3R0Hom z₀ f) G hB1 (by simpa [degY1P4] using hGdeg) (r := f.derivative) h0 h1

/-- Common-root vanishing for order-0 `Res_{Y_0}(G_0, dG_0/dY_0)`. -/
theorem resultantY0Deriv_eval_eq_zero (G₀ : Poly3R0 K) (z₀ : K) (f : K[X]) {L₀ : ℕ}
    (hL0 : 1 ≤ L₀) (hGdeg : G₀.natDegree ≤ L₀)
    (h0 : evalJet3R0 z₀ f G₀ = 0) (h1 : evalJet3R0 z₀ f G₀.derivative = 0) :
    (Polynomial.resultant G₀ G₀.derivative L₀ (L₀ - 1)).map (Polynomial.evalRingHom z₀) = 0 := by
  exact resultant_map_eq_zero_of_common_root (Polynomial.mapRingHom (Polynomial.evalRingHom z₀))
    G₀ G₀.derivative hGdeg
    (le_trans (Polynomial.natDegree_derivative_le G₀) (Nat.sub_le_sub_right hGdeg 1))
    (Or.inl (Nat.ne_of_gt hL0)) (r := f) h0 h1

private lemma degZ_r0_derivative_le (G₀ : Poly3R0 K) :
    degZR0 G₀.derivative ≤ degZR0 G₀ := by
  rw [degZ_r0_le_iff]
  intro i₀ it
  rw [coeff_derivative, ← Nat.cast_succ, ← C_eq_natCast, coeff_mul_C]
  refine le_trans natDegree_mul_le ?_
  simp only [natDegree_natCast, add_zero]
  exact degZ_r0_le_iff.mp le_rfl (i₀ + 1) it

/-- **Order-0 singular `Res_{Y_0}(G_0, dG_0/dY_0)` `z`-degree bound:**
For `G_0 : Poly3R0 K` with `degZR0 G_0 <= A`, `G_0.natDegree <= L_0`, `1 <= L_0`,
`R_0 = Res_{Y_0}(G_0, G_0.derivative) L_0 (L_0 - 1) : (Poly1 K)[X]` has
`degZZX R_0 <= (2 * L_0 - 1) * A`. -/
theorem resultant_Y0_deriv_degZ_le (G₀ : Poly3R0 K) {A L₀ : ℕ}
    (hGz : degZR0 G₀ ≤ A) (hL1 : 1 ≤ L₀) :
    degZZX (Polynomial.resultant G₀ G₀.derivative L₀ (L₀ - 1)) ≤ (2 * L₀ - 1) * A := by
  have hGz' : degZR0 G₀.derivative ≤ A := le_trans (degZ_r0_derivative_le G₀) hGz
  have hz := resultant_deg_le (degZZX (R := K)) degZ_ZX_zero degZ_ZX_one
    degZ_ZX_add_le degZ_ZX_neg_le degZ_ZX_mul_le G₀ G₀.derivative L₀ (L₀ - 1) A A
    (fun k _ => degZ_ZX_le_iff.mpr fun it => degZ_r0_le_iff.mp hGz k it)
    (fun k _ => degZ_ZX_le_iff.mpr fun it => degZ_r0_le_iff.mp hGz' k it)
  have hmul_eq : (L₀ - 1) * A + L₀ * A = (2 * L₀ - 1) * A := by
    set l := L₀ - 1
    have hl : L₀ = l + 1 := by omega
    have h2l : 2 * L₀ - 1 = 2 * l + 1 := by omega
    rw [h2l, hl]; ring
  omega

end ConcreteBounds

/-! ## Section 3: Primitivity and Resultant Non-Vanishing over UFD Polynomial Rings -/

section NonVanishing

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Any irreducible polynomial of positive degree over an integral domain is primitive. -/
theorem isPrimitive_of_irreducible_natDegree_pos {f : R[X]}
    (hf : Irreducible f) (hpos : 0 < f.natDegree) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hf0 : f ≠ 0 := hf.ne_zero
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; simp only [map_zero, zero_mul] at hq; exact hf0 hq
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; simp only [mul_zero] at hq; exact hf0 hq
  have hq_deg : q.natDegree = f.natDegree := by
    rw [hq, natDegree_C_mul hr0]
  have hq_not_unit : ¬ IsUnit q := by
    intro hu
    have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hCr_unit : IsUnit (Polynomial.C r) :=
    (hf.isUnit_or_isUnit hq).resolve_right hq_not_unit
  exact Polynomial.isUnit_C.mp hCr_unit

/-- Over any UFD `R`, if `f : R[X]` is irreducible of positive degree and `not (f ∣ g)`,
then `Polynomial.resultant f g f.natDegree n != 0` for every `n >= g.natDegree`. -/
theorem resultant_ne_zero_of_irreducible_not_dvd [UniqueFactorizationMonoid R]
    {f g : R[X]} (hf : Irreducible f) (hpos : 0 < f.natDegree)
    (hndvd : ¬ (f ∣ g)) {n : ℕ} (hn : g.natDegree ≤ n) :
    Polynomial.resultant f g f.natDegree n ≠ 0 := by
  have hprim : f.IsPrimitive := isPrimitive_of_irreducible_natDegree_pos hf hpos
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  have hι : Function.Injective ι := IsFractionRing.injective R L
  have hfL : Irreducible (f.map ι) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hndvdL : ¬ (f.map ι ∣ g.map ι) := fun hd =>
    hndvd ((hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr hd)
  have hcopL : IsCoprime (f.map ι) (g.map ι) :=
    (hfL.isCoprime_or_dvd (g.map ι)).resolve_right hndvdL
  have hresL : Polynomial.resultant (f.map ι) (g.map ι) ≠ 0 :=
    Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hcopL
  have hres_base : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 := by
    intro h0
    apply hresL
    have hm : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective hι _
    have hn' : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective hι _
    rw [Polynomial.resultant, hm, hn']
    change Polynomial.resultant (f.map ι) (g.map ι) f.natDegree g.natDegree = 0
    rw [Polynomial.resultant_map_map, h0, map_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Polynomial.resultant_add_right_deg f g f.natDegree g.natDegree k le_rfl]
  have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  exact mul_ne_zero (pow_ne_zero k hlc) hres_base

/-- Over any UFD `R`, if `f : R[X]` is irreducible of positive degree and `f.derivative != 0`,
then `Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) != 0`. -/
theorem resultant_deriv_ne_zero_of_irreducible [UniqueFactorizationMonoid R]
    {f : R[X]} (hf : Irreducible f) (hpos : 0 < f.natDegree) (hder : f.derivative ≠ 0) :
    Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hlt : f.derivative.natDegree < f.natDegree := by
    have hle := Polynomial.natDegree_derivative_le f
    have hlt' : f.derivative.natDegree ≤ f.natDegree - 1 := hle
    omega
  have hndvd : ¬ (f ∣ f.derivative) := by
    intro hd
    have hle := Polynomial.natDegree_le_of_dvd hd hder
    omega
  exact resultant_ne_zero_of_irreducible_not_dvd hf hpos hndvd
    (Polynomial.natDegree_derivative_le f)

/-- If `CharGt K (f.natDegree + 1)` and `0 < f.natDegree`, then `f.derivative != 0` for any
polynomial ring over a `K`-algebra / nested polynomial ring over `K`. -/
lemma derivative_ne_zero_of_charGt_poly {K : Type*} [Field K]
    {A : Type*} [CommRing A] [Algebra K A]
    {f : A[X]} (hpos : 0 < f.natDegree) (hchar : CharGt K (f.natDegree + 1)) :
    f.derivative ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : A[X] => p.coeff (f.natDegree - 1)) h0
  rw [coeff_derivative, coeff_zero] at hc
  have hsub : f.natDegree - 1 + 1 = f.natDegree := by omega
  have hcast : ((f.natDegree - 1 : ℕ) : A) + 1 = (f.natDegree : A) := by
    have h1 : ((f.natDegree - 1 : ℕ) : A) + ((1 : ℕ) : A) = (f.natDegree : A) := by
      rw [← Nat.cast_add, hsub]
    simpa only [Nat.cast_one] using h1
  rw [hsub, hcast] at hc
  have hne_c : f.coeff f.natDegree ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hf0; rw [hf0, natDegree_zero] at hpos; omega
  have hnat_ne : (f.natDegree : K) ≠ 0 :=
    hchar.natCast_ne_zero hpos (Nat.lt_succ_self f.natDegree)
  have hsmul : (f.natDegree : K) • f.coeff f.natDegree = 0 := by
    rw [Algebra.smul_def]
    simpa [map_natCast, mul_comm] using hc
  have hinj : Function.Injective (fun a : A => (f.natDegree : K) • a) := by
    intro a₁ a₂ heq
    have h1 := congrArg (fun x : A => (f.natDegree : K)⁻¹ • x) heq
    simpa [smul_smul, inv_mul_cancel₀ hnat_ne] using h1
  exact hne_c (hinj (by simpa using hsmul))

/-- Non-vanishing of `resultantY1Deriv G G.natDegree` for irreducible `G : Poly4 K` with
`0 < degY1P4 G` and `CharGt K (degY1P4 G + 1)`. -/
theorem resultantY1Deriv_ne_zero {K : Type*} [Field K]
    {G : Poly4 K} (hG : Irreducible (G : ((Poly1 K)[X][X])[X]))
    (hpos : 0 < degY1P4 G) (hchar : CharGt K (degY1P4 G + 1)) :
    resultantY1Deriv G (degY1P4 G) ≠ 0 := by
  have hpos' : 0 < G.natDegree := by simpa [degY1P4] using hpos
  have hder : (G : ((Poly1 K)[X][X])[X]).derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ((Poly1 K)[X][X])[X] => p.coeff (G.natDegree - 1)) h0
    rw [coeff_derivative, coeff_zero] at hc
    have hsub : G.natDegree - 1 + 1 = G.natDegree := by omega
    have hcast : ((G.natDegree - 1 : ℕ) : (Poly1 K)[X][X]) + 1 =
        (G.natDegree : (Poly1 K)[X][X]) := by
      have h1 : ((G.natDegree - 1 : ℕ) : (Poly1 K)[X][X]) +
          ((1 : ℕ) : (Poly1 K)[X][X]) = (G.natDegree : (Poly1 K)[X][X]) := by
        rw [← Nat.cast_add, hsub]
      simpa only [Nat.cast_one] using h1
    rw [hsub, hcast] at hc
    have hne : G.coeff G.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hG.ne_zero
    have hnat_ne : (G.natDegree : K) ≠ 0 :=
      hchar.natCast_ne_zero hpos (Nat.lt_succ_self G.natDegree)
    have hmul0 : G.coeff G.natDegree *
        Polynomial.C (Polynomial.C (Polynomial.C (G.natDegree : K))) = 0 := by
      simpa [Polynomial.C_eq_natCast] using hc
    have hc_ne : (Polynomial.C (Polynomial.C (Polynomial.C (G.natDegree : K))) :
        (Poly1 K)[X][X]) ≠ 0 := by
      intro hz
      have := congrArg (fun p : (Poly1 K)[X][X] => ((p.coeff 0).coeff 0).coeff 0) hz
      simp [hnat_ne] at this
    exact (mul_eq_zero.mp hmul0).elim hne hc_ne
  exact resultant_deriv_ne_zero_of_irreducible (R := (Poly1 K)[X][X]) hG hpos hder

/-- Non-vanishing of `Res_{Y_0}(G_0, dG_0/dY_0)` for irreducible `G_0 : Poly3R0 K` with
`0 < G_0.natDegree` and `CharGt K (G_0.natDegree + 1)`. -/
theorem resultantY0Deriv_ne_zero {K : Type*} [Field K]
    {G₀ : Poly3R0 K} (hG : Irreducible G₀)
    (hpos : 0 < G₀.natDegree) (hchar : CharGt K (G₀.natDegree + 1)) :
    Polynomial.resultant G₀ G₀.derivative G₀.natDegree (G₀.natDegree - 1) ≠ 0 := by
  have hder : G₀.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Poly3R0 K => p.coeff (G₀.natDegree - 1)) h0
    rw [coeff_derivative, coeff_zero] at hc
    have hsub : G₀.natDegree - 1 + 1 = G₀.natDegree := by omega
    have hcast : ((G₀.natDegree - 1 : ℕ) : (Poly1 K)[X]) + 1 = (G₀.natDegree : (Poly1 K)[X]) := by
      have h1 : ((G₀.natDegree - 1 : ℕ) : (Poly1 K)[X]) +
          ((1 : ℕ) : (Poly1 K)[X]) = (G₀.natDegree : (Poly1 K)[X]) := by
        rw [← Nat.cast_add, hsub]
      simpa only [Nat.cast_one] using h1
    rw [hsub, hcast] at hc
    have hne : G₀.coeff G₀.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hG.ne_zero
    have hnat_ne : (G₀.natDegree : K) ≠ 0 :=
      hchar.natCast_ne_zero hpos (Nat.lt_succ_self G₀.natDegree)
    have hmul0 : G₀.coeff G₀.natDegree * Polynomial.C (Polynomial.C (G₀.natDegree : K)) = 0 := by
      simpa [Polynomial.C_eq_natCast] using hc
    have hc_ne : (Polynomial.C (Polynomial.C (G₀.natDegree : K)) : (Poly1 K)[X]) ≠ 0 := by
      intro hz
      have := congrArg (fun p : (Poly1 K)[X] => (p.coeff 0).coeff 0) hz
      simp [hnat_ne] at this
    exact (mul_eq_zero.mp hmul0).elim hne hc_ne
  exact resultant_deriv_ne_zero_of_irreducible (R := (Poly1 K)[X]) hG hpos hder

end NonVanishing

end Papers.grand_capacity_rs
