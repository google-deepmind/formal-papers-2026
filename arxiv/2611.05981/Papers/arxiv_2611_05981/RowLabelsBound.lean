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

public import Papers.arxiv_2611_05981.RowLabels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling repeated labels when exposing a forcing row
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k j : ℕ} {z : Assignment n} {v : Fin n} {B : Finset (Fin n)}

open Filter

/-- A single uniform partner block hits a prescribed set with probability
at most `|B|(k-1)/(n-1)`, by counting labels in sets of size `k-1`. -/
theorem row_touch (hk : 2 ≤ k) (z : Assignment n) (v : Fin n) (B : Finset (Fin n)) :
    #{c : RowClause k z v | ¬Disjoint (rowPartners c) B} * (n - 1) ≤
      B.card * (k - 1) * Fintype.card (RowClause k z v) := by
  let S := powersetCard (k - 1) (univ.erase v)
  let T (u : Fin n) := S.filter ({u} ⊆ ·)
  have hcard (u : Fin n) (hu : u ∈ B.erase v) :
      (T u).card = (n - 1 - 1).choose (k - 1 - 1) := by
    have hs : ({u} : Finset (Fin n)) ⊆ univ.erase v :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_univ _⟩)
    unfold T S
    rw [card_filter_powersetCard_subset _ _ _ hs (by rw [card_singleton]; omega),
      card_erase_of_mem (mem_univ v), card_fin, card_singleton]
  have hcount : #{c : RowClause k z v | ¬Disjoint (rowPartners c) B} ≤
      (B.erase v).card * (n - 1 - 1).choose (k - 1 - 1) := by
    refine le_trans ?_ (card_biUnion_le_card_mul (B.erase v) T _ (fun u hu ↦ (hcard u hu).le))
    refine card_le_card_of_injOn rowPartners ?_ rowPartners_injective.injOn
    intro c hc
    obtain ⟨u, hu, hb⟩ := not_disjoint_iff.mp (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨(mem_erase.mp hu).1, hb⟩,
      mem_filter.mpr ⟨rowPartners_mem c, singleton_subset_iff.mpr hu⟩⟩
  have hcho : (n - 1).choose (k - 1) * (k - 1) =
      (n - 1) * (n - 1 - 1).choose (k - 1 - 1) := by
    simpa using Nat.choose_mul (n := n - 1) (show 1 ≤ k - 1 by omega)
  refine (Nat.mul_le_mul_right _ (hcount.trans
    (Nat.mul_le_mul_right _ (card_le_card (erase_subset v B))))).trans_eq ?_
  rw [mul_assoc, mul_comm _ (n - 1), ← hcho, rowClause_card (by omega)]
  ac_rfl

private def used (B : Finset (Fin n)) (d : Fin j → RowClause k z v) :=
  B ∪ univ.biUnion (fun i ↦ rowPartners (d i))

private theorem used_card (B : Finset (Fin n)) (d : Fin j → RowClause k z v) :
    (used B d).card ≤ B.card + j * (k - 1) := by
  unfold used
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  simpa only [card_fin] using card_biUnion_le_card_mul univ (fun i ↦ rowPartners (d i))
    (k - 1) (fun i _ ↦ (rowPartners_card (d i)).le)

private theorem clean_cons {d : Fin j → RowClause k z v} {c : RowClause k z v}
    (hd : RowClean z v B d) (hc : Disjoint (rowPartners c) (used B d)) :
    RowClean z v B (Fin.cons c d) := by
  have hdis (i) : Disjoint (rowPartners c) (rowPartners (d i)) :=
    hc.mono_right (fun u hu ↦ mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hu⟩))
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact hc.mono_right subset_union_left
    | succ i => exact hd.1 i
  · intro i l hil
    cases i using Fin.cases <;> cases l using Fin.cases with
    | zero => first | contradiction | exact (hdis _).symm
    | succ l => first | exact hdis l | exact hd.2 _ _ (fun he ↦ hil (congrArg Fin.succ he))

private def badCount (k j : ℕ) (z : Assignment n) (v : Fin n) (B : Finset (Fin n)) :=
  #{d : Fin j → RowClause k z v | ¬RowClean z v B d}

private theorem bad_succ (k j : ℕ) (z : Assignment n) (v : Fin n) (B : Finset (Fin n)) :
    badCount k (j + 1) z v B = ∑ d : Fin j → RowClause k z v,
      #{c : RowClause k z v | ¬RowClean z v B (Fin.cons c d)} := by
  let f (r : Fin (j + 1) → RowClause k z v) := if ¬RowClean z v B r then 1 else (0 : ℕ)
  have h : badCount k (j + 1) z v B = ∑ r, f r := by
    simp only [f, badCount, sum_boole, Nat.cast_id]
  rw [h, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j + 1) ↦ RowClause k z v)) f,
    Fintype.sum_prod_type, sum_comm]
  simp only [f, Fin.consEquiv_apply, sum_boole, Nat.cast_id]

private theorem bad_step (hk : 2 ≤ k) (z : Assignment n) (v : Fin n) (B : Finset (Fin n))
    (j R : ℕ) (hR : (B.card + j * (k - 1)) * (k - 1) ≤ R) :
    badCount k (j + 1) z v B * (n - 1) ≤
    badCount k j z v B * (n - 1) * Fintype.card (RowClause k z v) +
      R * Fintype.card (RowClause k z v) ^ (j + 1) := by
  let N := Fintype.card (RowClause k z v)
  rw [bad_succ, sum_mul]
  calc
    _ ≤ ∑ d : Fin j → RowClause k z v,
        (((if ¬RowClean z v B d then 1 else 0) * (n - 1)) * N + R * N) := by
      refine sum_le_sum fun d _ ↦ ?_
      by_cases hd : RowClean z v B d
      · rw [ite_eq_right (not_not.mpr hd), zero_mul, zero_mul, zero_add]
        have hsub : (univ.filter (fun c : RowClause k z v ↦ ¬RowClean z v B (Fin.cons c d))) ⊆
            (univ.filter (fun c : RowClause k z v ↦ ¬Disjoint (rowPartners c) (used B d))) :=
          fun c hc ↦ mem_filter.mpr ⟨mem_univ _, fun h ↦ (mem_filter.mp hc).2
            (clean_cons hd h)⟩
        refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
          ((row_touch hk z v (used B d)).trans ?_)
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (used_card B d)).trans hR)
      · rw [ite_eq_left hd, one_mul, mul_comm (n - 1)]
        exact le_add_right (Nat.mul_le_mul_right _ (card_le_univ _))
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, sum_boole, Nat.cast_id, sum_const, smul_eq_mul,
        card_univ, Fintype.card_fun, Fintype.card_fin, badCount, N]
      ring

/-- Union bound for all `j` partner sets, with one-cardinality
normalization on the finite draw. -/
theorem row_bad_bound (hk : 2 ≤ k) (z : Assignment n) (v : Fin n) (B : Finset (Fin n))
    (j R : ℕ) (hR : (B.card + j * (k - 1)) * (k - 1) ≤ R) :
    #{d : Fin j → RowClause k z v | ¬RowClean z v B d} * (n - 1) ≤
      j * R * Fintype.card (RowClause k z v) ^ j := by
  change badCount k j z v B * (n - 1) ≤ _
  induction j with
  | zero =>
    have ht (d : Fin 0 → RowClause k z v) : RowClean z v B d :=
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    simp [badCount, ht]
  | succ j ih =>
    have hr : (B.card + j * (k - 1)) * (k - 1) ≤ R := by
      refine le_trans ?_ hR
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_succ j)) _)
    refine (bad_step hk z v B j R hr).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (ih hr)) _).trans_eq ?_)
    ring

/-- At fixed bounds on the number of labels and clauses, the fraction of
collision-free rows tends to one uniformly over all choices of exposed labels,
assignment and root. -/
theorem eventual_rowClean (hk : 2 ≤ k) (J b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Assignment n) (v : Fin n) (B : Finset (Fin n)) (j : ℕ),
      B.card ≤ b → j ≤ J →
      1 - δ ≤ ((univ.filter (RowClean z v B (k := k) (j := j))).card : ℝ) /
        (Fintype.card (RowClause k z v) : ℝ) ^ j := by
  let R := (b + J * (k - 1)) * (k - 1)
  filter_upwards [eventually_ge_atTop k, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((J * (R : ℝ)) / δ + 1)] with n hkn ht
  intro z v B j hb hj
  have hr : (B.card + j * (k - 1)) * (k - 1) ≤ R :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hb (Nat.mul_le_mul_right _ hj))
  let N := Fintype.card (RowClause k z v)
  have hn : 0 < (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
    linarith only [hn']
  have hR : j * (R : ℝ) ≤ ((n : ℝ) - 1) * δ := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg R)).trans ?_
    exact (div_le_iff₀ hδ).mp (by linarith only [ht])
  let A := univ.filter (RowClean z v B (k := k) (j := j))
  have hden : 0 < (N : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr (rowClause_pos hk hkn z v)) _
  have hN : (A.card : ℝ) + badCount k j z v B = (N : ℝ) ^ j := by
    have h := card_filter_add_card_filter_not (s := univ) (RowClean z v B (k := k) (j := j))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  have hbad : (badCount k j z v B : ℝ) * (n - 1 : ℕ) ≤ j * (R : ℝ) * (N : ℝ) ^ j := by
    exact_mod_cast row_bad_bound hk z v B j R hr
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hbad
  have hcost : (badCount k j z v B : ℝ) ≤ δ * (N : ℝ) ^ j := by
    apply le_of_mul_le_mul_right _ hn
    exact (hbad.trans (mul_le_mul_of_nonneg_right hR hden.le)).trans_eq (by ring)
  change 1 - δ ≤ (A.card : ℝ) / (N : ℝ) ^ j
  rw [le_div_iff₀ hden]
  linarith only [hN, hcost]

end

end Papers.arxiv_2611_05981.LocalRepair
