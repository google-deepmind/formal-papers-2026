/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc

import Papers.arxiv_2602_14668.CoarseAtomic910
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Agent BoBW Core Constructions and Per-Divider Algorithm 1

Provides the modular building blocks for Section 3, Appendix B.1–B.2, and Lemma F.1:
- `eefxCertOfProp` and Lemma B.1 (`lemma_bundle_ge_prop_is_eefx`).
- Lemma 3.3 (`lemma_guarantee_value`) and Lemma 3.4 (`lemma_total_val_case_2_approx`).
- Algorithm 2 (`mmsEfxImprovedRePartition`) and explicit `nondividerRepartition` with named
  output `RepartitionChoice` and `RepartitionSpec`.
- Explicit per-divider Algorithm 1 construction (`alg1DividerPair`) and explicit EEFX
  certificates (`alg1DividerCerts`), parameterized purely by `(Mi, oracle2)` with zero
  internal exact-MMS existence calls.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

variable {α : Type*}

/-! ### Foundational Lemmas and `Fin 3` Permutations -/

section ThreeAgentFoundations

/-- If `v Y ≤ v X` under an additive nonnegative valuation on `M` with `Y ⊆ M`, then `X`
EFX-dominates `Y`. -/
lemma efxDominates_of_le {M X Y : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hYM : Y ⊆ M) (hle : v Y ≤ v X) : EFXDominates v X Y := by
  rw [efxDominates_iff]; intro g _
  exact (hv.mono_of_isNonnegOn hnn Set.sdiff_subset hYM (hM.subset hYM)).trans hle

/-- Fast exhaustiveness helper for three pairwise distinct elements of `Fin 3`. -/
lemma fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Fin 3) :
    t = a ∨ t = b ∨ t = c := by
  by_contra h; push Not at h
  have h1 : a.val ≠ b.val := fun e ↦ hab (Fin.ext e)
  have h2 : a.val ≠ c.val := fun e ↦ hac (Fin.ext e)
  have h3 : b.val ≠ c.val := fun e ↦ hbc (Fin.ext e)
  have h4 : t.val ≠ a.val := fun e ↦ h.1 (Fin.ext e)
  have h5 : t.val ≠ b.val := fun e ↦ h.2.1 (Fin.ext e)
  have h6 : t.val ≠ c.val := fun e ↦ h.2.2 (Fin.ext e)
  omega

/-- Fast equivalence `Fin 3 ≃ Fin 3` mapping `(i, j, k)` to `(0, 1, 2)`. -/
def perm3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ≃ Fin 3 where
  toFun t := if t = i then 0 else if t = j then 1 else 2
  invFun s := if s = 0 then i else if s = 1 then j else k
  left_inv t := by
    rcases fin3_cover hij hik hjk t with rfl | rfl | rfl <;>
      simp [hij.symm, hik.symm, hjk.symm]
  right_inv s := by fin_cases s <;> simp [hij.symm, hik.symm, hjk.symm]

@[simp] lemma perm3_apply_i {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    perm3 hij hik hjk i = 0 := by simp [perm3]

@[simp] lemma perm3_apply_j {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    perm3 hij hik hjk j = 1 := by simp [perm3, hij.symm]

@[simp] lemma perm3_apply_k {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    perm3 hij hik hjk k = 2 := by simp [perm3, hik.symm, hjk.symm]

@[simp] lemma perm3_symm_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (perm3 hij hik hjk).symm 0 = i := by simp [perm3]

@[simp] lemma perm3_symm_one {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (perm3 hij hik hjk).symm 1 = j := by simp [perm3]

@[simp] lemma perm3_symm_two {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (perm3 hij hik hjk).symm 2 = k := by simp [perm3]

/-- Assign three bundles `(Bi, Bj, Bk)` to agents `(i, j, k)`. -/
def assignTriple (i j _k : Fin 3) (Bi Bj Bk : Set α) : Fin 3 → Set α :=
  fun t ↦ if t = i then Bi else if t = j then Bj else Bk

@[simp] lemma assignTriple_apply_i {i j k : Fin 3} (Bi Bj Bk : Set α) :
    assignTriple i j k Bi Bj Bk i = Bi := by simp [assignTriple]

@[simp] lemma assignTriple_apply_j {i j k : Fin 3} (hij : j ≠ i) (Bi Bj Bk : Set α) :
    assignTriple i j k Bi Bj Bk j = Bj := by simp [assignTriple, hij]

@[simp] lemma assignTriple_apply_k {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (Bi Bj Bk : Set α) :
    assignTriple i j k Bi Bj Bk k = Bk := by simp [assignTriple, hki, hkj]

lemma assignTriple_isAllocationOn {M : Set α} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {Bi Bj Bk : Set α}
    (hP : GameTheory.IsAllocationOn M (tripleAlloc Bi Bj Bk)) :
    GameTheory.IsAllocationOn M (assignTriple i j k Bi Bj Bk) := by
  let e : Fin 3 ≃ Fin 3 := perm3 hij hik hjk
  have hcomp : assignTriple i j k Bi Bj Bk = tripleAlloc Bi Bj Bk ∘ e := by
    funext t
    rcases fin3_cover hij hik hjk t with rfl | rfl | rfl <;>
      simp [assignTriple, e, perm3, hij.symm, hik.symm, hjk.symm]
  rw [hcomp]; exact isAllocationOn_comp_equiv hP e

/-- First canonical non-divider agent in `Fin 3` for a divider `i`. -/
def other1 (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- Second canonical non-divider agent in `Fin 3` for a divider `i`. -/
def other2 (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

lemma other_distinct (i : Fin 3) : i ≠ other1 i ∧ i ≠ other2 i ∧ other1 i ≠ other2 i := by
  fin_cases i <;> decide

lemma other_cover (i t : Fin 3) (ht : t ≠ i) : t = other1 i ∨ t = other2 i := by
  fin_cases i <;> fin_cases t <;> simp_all [other1, other2]

/-- Place bundle `C j` into slot `i` by swapping slots `i` and `j` of a 3-allocation `C`. -/
def swapSlotCert (C : Fin 3 → Set α) (i j : Fin 3) : Fin 3 → Set α :=
  C ∘ Equiv.swap i j

lemma swapSlotCert_isEEFXCertificate {M X : Set α} {v : Set α → ℝ} {C : Fin 3 → Set α}
    {i j : Fin 3} (hcert : IsEEFXCertificate M v X C j) :
    IsEEFXCertificate M v X (swapSlotCert C i j) i := by
  obtain ⟨hC, hCj, hEFX⟩ := isEEFXCertificate_iff.mp hcert
  rw [isEEFXCertificate_iff]
  refine ⟨isAllocationOn_comp_equiv hC (Equiv.swap i j), by simp [swapSlotCert, hCj], ?_⟩
  rw [isEFXSatisfied_iff]; intro k hk
  simp only [swapSlotCert, Function.comp_apply, Equiv.swap_apply_left]
  exact (isEFXSatisfied_iff.mp hEFX) (Equiv.swap i j k)
    (fun h ↦ hk (by simpa using congrArg (Equiv.swap i j) h))

/-- Explicit polynomial-time EEFX certificate for any bundle `X ⊆ M` with `v X ≥ PROP(v, 3)`:
repartitions `M \ X` into two EFX bundles via `Realloc` and places `X` in slot `i`. -/
noncomputable def eefxCertOfProp {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (X : Set α)
    (i : Fin 3) : Fin 3 → Set α :=
  let Q := realloc (hM.subset (Set.sdiff_subset (s := M) (t := X))) v (pairAlloc (M \ X) ∅)
  swapSlotCert (tripleAlloc X (Q 0) (Q 1)) i 0

/-- Lemma B.1 (`lem:bundle-at-least-prop-is-EEFX`, explicit certificate form):
`eefxCertOfProp hM v X i` is an explicit `IsEEFXCertificate` for `X` in slot `i`. -/
theorem eefxCertOfProp_spec {M X : Set α} (hM : M.Finite) (hXM : X ⊆ M)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hprop : propShare M 3 v ≤ v X) (i : Fin 3) :
    IsEEFXCertificate M v X (eefxCertOfProp hM v X i) i := by
  let R : Set α := M \ X
  have hRM : R ⊆ M := Set.sdiff_subset
  have hRfin : R.Finite := hM.subset hRM
  have hvR : GameTheory.IsAdditiveOn R v := hv.mono hRM
  have hnnR : GameTheory.IsNonnegOn R v :=
    GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn g (hRM hg)
  have hinit : GameTheory.IsAllocationOn R (pairAlloc R ∅) :=
    isAllocationOn_pairAlloc_iff.mpr ⟨Set.union_empty R, Set.disjoint_empty R⟩
  let Q := realloc hRfin v (pairAlloc R ∅)
  have hQ_alloc := realloc_isAllocationOn hRfin v hinit
  have hQ_efx := realloc_isEFXSatisfied hRfin hvR hnnR hinit
  have hQ_union : Q 0 ∪ Q 1 = R := by
    rw [← hQ_alloc.iUnion_eq]; ext x; simp [Q, Fin.exists_fin_two]
  let C : Fin 3 → Set α := tripleAlloc X (Q 0) (Q 1)
  have hC_alloc : GameTheory.IsAllocationOn M C :=
    isAllocationOn_tripleAlloc_iff.mpr
      ⟨by rw [Set.union_assoc, hQ_union, Set.union_sdiff_cancel hXM],
        disjoint_sdiff_self_right.mono_right (hQ_alloc.subset 0),
        disjoint_sdiff_self_right.mono_right (hQ_alloc.subset 1), hQ_alloc.disjoint (by decide)⟩
  have hsum : v X + v (Q 0) + v (Q 1) = v M := by
    simpa [C, Fin.sum_univ_three, add_assoc] using (hv.sum_of_isAllocationOn hC_alloc hM).symm
  rw [propShare_def] at hprop
  have hmin_le : min (v (Q 0)) (v (Q 1)) ≤ v X := by
    rcases le_total (v (Q 0)) (v (Q 1)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hC_efx0 : IsEFXSatisfied v C 0 := by
    rw [isEFXSatisfied_iff]; intro k hk; rw [efxDominates_iff]; intro g hg
    have hdom : ∀ j : Fin 2, g ∈ Q j → v (Q j \ {g}) ≤ v X := fun j hgj ↦ by
      rcases le_total (v (Q j)) (v (Q (1 - j))) with hle | hle
      · have hqj : v (Q j) = min (v (Q 0)) (v (Q 1)) := by
          fin_cases j; exacts [(min_eq_left hle).symm, (min_eq_right hle).symm]
        have hsub := hv.mono_of_isNonnegOn hnn (Set.sdiff_subset (t := {g}))
          ((hQ_alloc.subset j).trans hRM) (hQ_alloc.finite hRfin j)
        linarith
      · have hne : (1 - j) ≠ j := by fin_cases j <;> decide
        have hefx :=
          (efxDominates_iff.mp ((isEFXSatisfied_iff.mp (hQ_efx (1 - j))) j hne.symm)) g hgj
        have ho : v (Q (1 - j)) = min (v (Q 0)) (v (Q 1)) := by
          fin_cases j; exacts [(min_eq_right hle).symm, (min_eq_left hle).symm]
        exact hefx.trans (by linarith)
    fin_cases k
    · exact (hk rfl).elim
    · simpa [C] using hdom 0 (by simpa [C] using hg)
    · simpa [C] using hdom 1 (by simpa [C] using hg)
  exact swapSlotCert_isEEFXCertificate (isEEFXCertificate_iff.mpr
    ⟨hC_alloc, tripleAlloc_zero X (Q 0) (Q 1), hC_efx0⟩)

/-- Lemma B.1 (`lem:bundle-at-least-prop-is-EEFX`): any bundle of value `≥ PROP(v, 3)` is
EEFX-satisfactory. -/
theorem lemma_bundle_ge_prop_is_eefx {M X : Set α} (hM : M.Finite) (hXM : X ⊆ M)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hprop : propShare M 3 v ≤ v X) (i : Fin 3) :
    IsEEFXSatisfied M v (Fin 3) i X :=
  isEEFXSatisfied_iff.mpr ⟨eefxCertOfProp hM v X i, eefxCertOfProp_spec hM hXM hv hnn hprop i⟩

/-- Lemma 3.3 (`lem:guarantee-value`): for any 3-partition `(S0, S1, S2)` with `S0` top-valued,
`2 * v(S0) ≥ v(S0) + max(v(S1), v(S2)) ≥ v(M) - MMS(v, 3)`. -/
theorem lemma_guarantee_value {M S0 S1 S2 : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v)
    (hS : GameTheory.IsAllocationOn M (tripleAlloc S0 S1 S2))
    (h01 : v S1 ≤ v S0) (h02 : v S2 ≤ v S0) :
    v M - mmsVal M 3 v ≤ v S0 + max (v S1) (v S2) ∧
    v S0 + max (v S1) (v S2) ≤ 2 * v S0 := by
  have hsum : v S0 + v S1 + v S2 = v M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hv.sum_of_isAllocationOn hS hM).symm
  have hmin_le : min (v S1) (v S2) ≤ mmsVal M 3 v := by
    have hbm := bundleMin_le_mmsVal hM (v := v) hS
    rw [bundleMin_tripleAlloc, min_eq_right ((min_le_left _ _).trans h01)] at hbm
    exact hbm
  have hmax_min : max (v S1) (v S2) + min (v S1) (v S2) = v S1 + v S2 := max_add_min _ _
  have hmax_le : max (v S1) (v S2) ≤ v S0 := max_le h01 h02
  exact ⟨by linarith, by linarith⟩

/-- Unified proof of Lemma 3.4 (`lem:total-val-case-2`) for both exact (`δ = 0`) and
`(1 - δ)`-approximate MMS partitions. -/
theorem lemma_total_val_case_2_approx {M : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    {Xt Yt Ys Yd : Set α}
    (hY : GameTheory.IsAllocationOn M (tripleAlloc Yt Ys Yd))
    (hXt_ge_Yd : v Yd ≤ v Xt) (hYt_ge_Ys : v Ys ≤ v Yt) (hXt_ge_Ys : (1 - δ) * v Ys ≤ v Xt) :
    (1 - δ) * (v M - mmsVal M 3 v) ≤ v Xt + v Yt := by
  have hsum : v Yt + v Ys + v Yd = v M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hv.sum_of_isAllocationOn hY hM).symm
  have hYt_nn : 0 ≤ v Yt := hv.nonneg_of_isNonnegOn hnn
    (by simpa using hY.subset 0) (hM.subset (by simpa using hY.subset 0))
  have hYs_nn : 0 ≤ v Ys := hv.nonneg_of_isNonnegOn hnn
    (by simpa using hY.subset 1) (hM.subset (by simpa using hY.subset 1))
  have hYd_nn : 0 ≤ v Yd := hv.nonneg_of_isNonnegOn hnn
    (by simpa using hY.subset 2) (hM.subset (by simpa using hY.subset 2))
  set m := mmsVal M 3 v
  by_cases hle : v Ys ≤ m
  · have hm_le : m ≤ v M / 3 := by simpa [propShare_def] using mmsVal_le_propShare hM 3 hv
    nlinarith
  · push Not at hle
    have hYd_le : v Yd ≤ m := by
      have hbm := bundleMin_le_mmsVal hM (v := v) hY
      rw [bundleMin_tripleAlloc] at hbm
      by_contra hgt; push Not at hgt
      linarith [lt_min (lt_of_lt_of_le hle hYt_ge_Ys) (lt_min hle hgt)]
    nlinarith

end ThreeAgentFoundations

/-! ### Algorithm 2 (`MMS-EFX-Improved-RePartition`) and Non-Divider Repartition -/

section ImprovedRePartition

/-- Algorithm 2 (`alg:partition`): applies `Realloc` to `(X', Y')`, falling back to `Realloc(A, B)`
if the minimum bundle value dropped below `min(v A, v B)`. -/
noncomputable def mmsEfxImprovedRePartition {M : Set α} (hM : M.Finite)
    (v : Set α → ℝ) (A B X' Y' : Set α) (hABM : A ∪ B ⊆ M) : Set α × Set α :=
  open scoped Classical in
  let hABfin : (A ∪ B).Finite := hM.subset hABM
  let P1 := realloc hABfin v (pairAlloc X' Y')
  if min (v (P1 0)) (v (P1 1)) < min (v A) (v B) then
    let P2 := realloc hABfin v (pairAlloc A B)
    (P2 0, P2 1)
  else
    (P1 0, P1 1)

/-- Named post-condition for Algorithm 2 (`mmsEfxImprovedRePartition`). -/
structure ImprovedRePartitionSpec (A B X' Y' : Set α) (v : Set α → ℝ)
    (res : Set α × Set α) : Prop where
  alloc : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc res.1 res.2)
  efx : ∀ k, IsEFXSatisfied v (pairAlloc res.1 res.2) k
  ge_orig : min (v A) (v B) ≤ min (v res.1) (v res.2)
  ge_cand : min (v X') (v Y') ≤ min (v res.1) (v res.2)

private lemma realloc_pair_min_ge {S : Set α} (hS : S.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn S v) (hnn : GameTheory.IsNonnegOn S v)
    {X Y : Set α} (hXY : GameTheory.IsAllocationOn S (pairAlloc X Y)) :
    let P := realloc hS v (pairAlloc X Y)
    min (v X) (v Y) ≤ min (v (P 0)) (v (P 1)) := by
  intro P
  have hp : pairAlloc (P 0) (P 1) = realloc hS v (pairAlloc X Y) := by
    funext j; fin_cases j <;> simp [P]
  have h := realloc_bundleMin_ge hS hv hnn hXY
  rw [bundleMin_pairAlloc, ← hp, bundleMin_pairAlloc] at h
  exact h

/-- Specification of Algorithm 2 (`alg:partition`). -/
theorem mmsEfxImprovedRePartition_spec {M A B X' Y' : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABM : A ∪ B ⊆ M)
    (hAB : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc A B))
    (hXY : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc X' Y')) :
    ImprovedRePartitionSpec A B X' Y' v (mmsEfxImprovedRePartition hM v A B X' Y' hABM) := by
  have hABfin : (A ∪ B).Finite := hM.subset hABM
  have hvAB := hv.mono hABM
  have hnnAB : GameTheory.IsNonnegOn (A ∪ B) v :=
    GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn g (hABM hg)
  let P1 := realloc hABfin v (pairAlloc X' Y')
  let P2 := realloc hABfin v (pairAlloc A B)
  have hp1 : pairAlloc (P1 0) (P1 1) = P1 := by funext j; fin_cases j <;> simp
  have hp2 : pairAlloc (P2 0) (P2 1) = P2 := by funext j; fin_cases j <;> simp
  have hP1_min := realloc_pair_min_ge hABfin hvAB hnnAB hXY
  have hP2_min := realloc_pair_min_ge hABfin hvAB hnnAB hAB
  dsimp only [mmsEfxImprovedRePartition]; split_ifs with hlt
  · exact ⟨hp2.symm ▸ realloc_isAllocationOn hABfin v hAB,
      hp2.symm ▸ realloc_isEFXSatisfied hABfin hvAB hnnAB hAB, hP2_min, by linarith⟩
  · push Not at hlt
    exact ⟨hp1.symm ▸ realloc_isAllocationOn hABfin v hXY,
      hp1.symm ▸ realloc_isEFXSatisfied hABfin hvAB hnnAB hXY, hlt, hP1_min⟩

/-- Explicit output of choosing the better of `A ∪ B` vs `A ∪ C` repartitions for a non-divider. -/
structure RepartitionChoice (α : Type*) where
  /-- First bundle of the chosen 2-way repartition of `A ∪ Z`. -/
  P1 : Set α
  /-- Second bundle of the chosen 2-way repartition of `A ∪ Z`. -/
  P2 : Set α
  /-- Bundle (`B` or `C`) merged with `A` and repartitioned. -/
  Z : Set α
  /-- Unmerged remaining bundle (`C` or `B`). -/
  L : Set α

/-- Deterministic non-divider repartition: runs Algorithm 2 on `(A, B)` and `(A, C)` using the
provided 2-partition candidates and returns whichever yields the larger minimum bundle value. -/
noncomputable def nondividerRepartition {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (A B C : Set α) (candB candC : Set α × Set α)
    (hABM : A ∪ B ⊆ M) (hACM : A ∪ C ⊆ M) : RepartitionChoice α :=
  open scoped Classical in
  let PB := mmsEfxImprovedRePartition hM v A B candB.1 candB.2 hABM
  let PC := mmsEfxImprovedRePartition hM v A C candC.1 candC.2 hACM
  if min (v PC.1) (v PC.2) ≤ min (v PB.1) (v PB.2) then
    ⟨PB.1, PB.2, B, C⟩
  else
    ⟨PC.1, PC.2, C, B⟩

/-- Named specification of `nondividerRepartition` (Observation B.1, Lemmas 3.5, 3.6, and F.1). -/
structure RepartitionSpec (M A B C : Set α) (v : Set α → ℝ) (δ : ℝ)
    (r : RepartitionChoice α) : Prop where
  zl : (r.Z = B ∧ r.L = C) ∨ (r.Z = C ∧ r.L = B)
  pairAlloc : GameTheory.IsAllocationOn (A ∪ r.Z) (pairAlloc r.P1 r.P2)
  triAlloc : GameTheory.IsAllocationOn M (tripleAlloc r.P1 r.P2 r.L)
  efx : ∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied v (tripleAlloc r.P1 r.P2 r.L) s
  ge_maxBC : max (v B) (v C) ≤ min (v r.P1) (v r.P2)
  ge_maxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v r.P1) (v r.P2)
  ge_910 : (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 v) ≤ min (v r.P1) (v r.P2)
  ge_rmms : (1 - δ) * rmmsVal M 3 v ≤ min (v r.P1) (v r.P2)

private lemma build_repartition_spec {M A B C : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    (hBA : v B ≤ v A) (hCA : v C ≤ v A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {r : RepartitionChoice α} (hzl : (r.Z = B ∧ r.L = C) ∨ (r.Z = C ∧ r.L = B))
    (hPalloc : GameTheory.IsAllocationOn (A ∪ r.Z) (pairAlloc r.P1 r.P2))
    (hPefx : ∀ k, IsEFXSatisfied v (pairAlloc r.P1 r.P2) k)
    (hmaxBC : max (v B) (v C) ≤ min (v r.P1) (v r.P2))
    (hmaxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v r.P1) (v r.P2)) :
    RepartitionSpec M A B C v δ r := by
  obtain ⟨hU, hdisjAB, hdisjAC, hdisjBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
  obtain ⟨hP12U, hP12D⟩ := isAllocationOn_pairAlloc_iff.mp hPalloc
  have hAZ_L_disj : Disjoint (A ∪ r.Z) r.L := by
    rcases hzl with ⟨hZ, hL⟩ | ⟨hZ, hL⟩ <;> rw [hZ, hL]
    · exact Disjoint.union_left hdisjAC hdisjBC
    · exact Disjoint.union_left hdisjAB hdisjBC.symm
  have hAZ_L_union : (A ∪ r.Z) ∪ r.L = M := by
    rcases hzl with ⟨hZ, hL⟩ | ⟨hZ, hL⟩ <;> rw [hZ, hL]
    · exact hU
    · rw [Set.union_assoc, Set.union_comm C B, ← Set.union_assoc]; exact hU
  have hTalloc : GameTheory.IsAllocationOn M (tripleAlloc r.P1 r.P2 r.L) :=
    isAllocationOn_tripleAlloc_iff.mpr ⟨by rw [hP12U, hAZ_L_union], hP12D,
      hAZ_L_disj.mono_left (hP12U ▸ Set.subset_union_left),
      hAZ_L_disj.mono_left (hP12U ▸ Set.subset_union_right)⟩
  have hvL_le : v r.L ≤ min (v r.P1) (v r.P2) := by
    rcases hzl with ⟨_, hL⟩ | ⟨_, hL⟩ <;> rw [hL]
    · exact (le_max_right _ _).trans hmaxBC
    · exact (le_max_left _ _).trans hmaxBC
  have hTefx : ∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied v (tripleAlloc r.P1 r.P2 r.L) s := by
    intro s hs; rw [isEFXSatisfied_iff]; intro k hk; fin_cases s
    · fin_cases k
      · exact (hk rfl).elim
      · simpa using (isEFXSatisfied_iff.mp (hPefx 0)) 1 (by decide)
      · exact efxDominates_of_le hM hv hnn (hTalloc.subset 2)
          (by simpa using hvL_le.trans (min_le_left _ _))
    · fin_cases k
      · simpa using (isEFXSatisfied_iff.mp (hPefx 1)) 0 (by decide)
      · exact (hk rfl).elim
      · exact efxDominates_of_le hM hv hnn (hTalloc.subset 2)
          (by simpa using hvL_le.trans (min_le_right _ _))
    · exact (hs rfl).elim
  have h910 := (mul_le_mul_of_nonneg_left
    (max_mms2_union_ge_nine_tenths_mms3 hM hv hnn hABC hBA hCA) (by linarith)).trans hmaxMMS
  have hrmms := rmmsVal_le_min_of_repartition hM hv hnn hABC hδ0 hδ1 hmaxBC hmaxMMS
  exact ⟨hzl, hPalloc, hTalloc, hTefx, hmaxBC, hmaxMMS, h910, hrmms⟩

/-- Specification of `nondividerRepartition`: proves Observation B.1, Lemma 3.5, Lemma 3.6, and
Lemma F.1 directly on the deterministic output `nondividerRepartition`. -/
theorem nondividerRepartition_spec {M A B C : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    (hBA : v B ≤ v A) (hCA : v C ≤ v A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {candB candC : Set α × Set α}
    (hABM : A ∪ B ⊆ M) (hACM : A ∪ C ⊆ M)
    (h2B : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc candB.1 candB.2) ∧
      (1 - δ) * mmsVal (A ∪ B) 2 v ≤ min (v candB.1) (v candB.2))
    (h2C : GameTheory.IsAllocationOn (A ∪ C) (pairAlloc candC.1 candC.2) ∧
      (1 - δ) * mmsVal (A ∪ C) 2 v ≤ min (v candC.1) (v candC.2)) :
    RepartitionSpec M A B C v δ (nondividerRepartition hM v A B C candB candC hABM hACM) := by
  obtain ⟨_, hdisjAB, hdisjAC, _⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
  have hPB := mmsEfxImprovedRePartition_spec hM hv hnn hABM
    (isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hdisjAB⟩) h2B.1
  have hPC := mmsEfxImprovedRePartition_spec hM hv hnn hACM
    (isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hdisjAC⟩) h2C.1
  have hminB : v B ≤ min (v (mmsEfxImprovedRePartition hM v A B candB.1 candB.2 hABM).1)
      (v (mmsEfxImprovedRePartition hM v A B candB.1 candB.2 hABM).2) := by
    simpa [min_eq_right hBA] using hPB.ge_orig
  have hminC : v C ≤ min (v (mmsEfxImprovedRePartition hM v A C candC.1 candC.2 hACM).1)
      (v (mmsEfxImprovedRePartition hM v A C candC.1 candC.2 hACM).2) := by
    simpa [min_eq_right hCA] using hPC.ge_orig
  dsimp only [nondividerRepartition]; split_ifs with hBC
  · exact build_repartition_spec hM hv hnn hABC hBA hCA hδ0 hδ1 (Or.inl ⟨rfl, rfl⟩)
      hPB.alloc hPB.efx (max_le hminB (hminC.trans hBC))
      (by rw [mul_max_of_nonneg _ _ (by linarith)]
          exact max_le (h2B.2.trans hPB.ge_cand) ((h2C.2.trans hPC.ge_cand).trans hBC))
  · push Not at hBC
    exact build_repartition_spec hM hv hnn hABC hBA hCA hδ0 hδ1 (Or.inr ⟨rfl, rfl⟩)
      hPC.alloc hPC.efx (max_le (hminB.trans (le_of_lt hBC)) hminC)
      (by rw [mul_max_of_nonneg _ _ (by linarith)]
          exact max_le ((h2B.2.trans hPB.ge_cand).trans (le_of_lt hBC)) (h2C.2.trans hPC.ge_cand))

end ImprovedRePartition

/-! ### Explicit Per-Divider Algorithm 1 (`alg1DividerPair`, `alg1DividerCerts`) -/

section DividerAlgorithm

/-- Ex-post per-allocation fairness guarantee of Theorems 1.1 & 3.2 (including Lemma F.1). -/
def ThreeAgentExPostSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (δ : ℝ)
    (A : Fin 3 → Set α) : Prop :=
  ∃ c s d : Fin 3, c ≠ s ∧ c ≠ d ∧ s ≠ d ∧
    IsEFXSatisfied (v c) A c ∧ propShare M 3 (v c) ≤ v c (A c) ∧
    IsEFXSatisfied (v s) A s ∧
      min ((1 - δ) * mmsVal M 3 (v s)) ((1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v s))) ≤ v s (A s) ∧
      (1 - δ) * rmmsVal M 3 (v s) ≤ v s (A s) ∧
    IsEEFXSatisfied M (v d) (Fin 3) d (A d) ∧ (1 - δ) * mmsVal M 3 (v d) ≤ v d (A d)

lemma threeAgentExPostSpec_iff {M : Set α} {v : Fin 3 → Set α → ℝ} {δ : ℝ}
    {A : Fin 3 → Set α} :
    ThreeAgentExPostSpec M v δ A ↔
      ∃ c s d : Fin 3, c ≠ s ∧ c ≠ d ∧ s ≠ d ∧
        IsEFXSatisfied (v c) A c ∧ propShare M 3 (v c) ≤ v c (A c) ∧
        IsEFXSatisfied (v s) A s ∧
          min ((1 - δ) * mmsVal M 3 (v s))
            ((1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v s))) ≤ v s (A s) ∧
          (1 - δ) * rmmsVal M 3 (v s) ≤ v s (A s) ∧
        IsEEFXSatisfied M (v d) (Fin 3) d (A d) ∧ (1 - δ) * mmsVal M 3 (v d) ≤ v d (A d) :=
  Iff.rfl

lemma threeAgentExPostSpec_implies_eimmx {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {A : Fin 3 → Set α} (hA : GameTheory.IsAllocationOn M A)
    (hspec : ThreeAgentExPostSpec M v δ A) :
    IsAlphaIMMX M 3 v A (1 - δ) ∧
    (∀ i, IsEEFXSatisfied M (v i) (Fin 3) i (A i)) ∧
    (∀ i, (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v i)) ≤ v i (A i)) ∧
    (∀ i, (1 - δ) * rmmsVal M 3 (v i) ≤ v i (A i)) := by
  obtain ⟨c, s, d, hcs, hcd, hsd, hefx_c, hprop_c, hefx_s, hmms_s, hrmms_s, heefx_d, hmms_d⟩ :=
    hspec
  have hcover := fin3_cover hcs hcd hsd
  have hmms_nn : ∀ i, 0 ≤ mmsVal M 3 (v i) := fun i ↦ mmsVal_nonneg hM 3 (hv i) (hnn i)
  have hmms_le_prop : ∀ i, mmsVal M 3 (v i) ≤ propShare M 3 (v i) :=
    fun i ↦ mmsVal_le_propShare hM 3 (hv i)
  have hrmms_nn : ∀ i, 0 ≤ rmmsVal M 3 (v i) := fun i ↦ rmmsVal_nonneg hM 3 (hv i) (hnn i)
  have hrmms_le_mms : ∀ i, rmmsVal M 3 (v i) ≤ mmsVal M 3 (v i) :=
    fun i ↦ rmmsVal_le_mmsVal hM 3 (hv i) (hnn i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAlphaIMMX_iff]; intro i
    rcases hcover i with rfl | rfl | rfl; exacts [Or.inr hefx_c, Or.inr hefx_s, Or.inl hmms_d]
  · intro i; rcases hcover i with rfl | rfl | rfl
    exacts [isEFXSatisfied_imp_isEEFXSatisfied hA hefx_c,
      isEFXSatisfied_imp_isEEFXSatisfied hA hefx_s, heefx_d]
  · intro i; rcases hcover i with rfl | rfl | rfl
    · have := hmms_nn i; have := hmms_le_prop i; nlinarith
    · have := hmms_nn i
      exact (le_min (by nlinarith) le_rfl).trans hmms_s
    · have := hmms_nn i; nlinarith
  · intro i; rcases hcover i with rfl | rfl | rfl
    · have := hrmms_nn i; have := hrmms_le_mms i; have := hmms_le_prop i; nlinarith
    · exact hrmms_s
    · have := hrmms_le_mms i; nlinarith

/-- Case 1 condition for divider `i` on `Mi`: the two non-dividers can simultaneously receive
distinct top-valued bundles of `Mi` (requiring `0` two-way MMS oracle queries). -/
def alg1DividerCase1 (v : Fin 3 → Set α → ℝ) (i : Fin 3) (Mi : Fin 3 → Set α) : Prop :=
  ∃ sj sk : Fin 3, sj ≠ sk ∧
    (∀ r, v (other1 i) (Mi r) ≤ v (other1 i) (Mi sj)) ∧
    (∀ r, v (other2 i) (Mi r) ≤ v (other2 i) (Mi sk))

lemma alg1DividerCase1_iff {v : Fin 3 → Set α → ℝ} {i : Fin 3} {Mi : Fin 3 → Set α} :
    alg1DividerCase1 v i Mi ↔
      ∃ sj sk : Fin 3, sj ≠ sk ∧
        (∀ r, v (other1 i) (Mi r) ≤ v (other1 i) (Mi sj)) ∧
        (∀ r, v (other2 i) (Mi r) ≤ v (other2 i) (Mi sk)) := Iff.rfl

/-- Canonical top-valued slot of `Mi` for agent `l`. -/
noncomputable def topSlot (u : Set α → ℝ) (Mi : Fin 3 → Set α) : Fin 3 :=
  open scoped Classical in
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun r ↦ u (Mi r)) ⟨0, Finset.mem_univ 0⟩)

lemma topSlot_ge (u : Set α → ℝ) (Mi : Fin 3 → Set α) (r : Fin 3) :
    u (Mi r) ≤ u (Mi (topSlot u Mi)) := by
  classical
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun r ↦ u (Mi r)) ⟨0, Finset.mem_univ 0⟩)).2 r (Finset.mem_univ r)

/-- Subcase 2.B allocation for divider `i`, subdivider `r`, chooser `l`, given repartition `rch`. -/
noncomputable def subcase2BAlloc (v : Fin 3 → Set α → ℝ) (i r l : Fin 3)
    (rch : RepartitionChoice α) : Fin 3 → Set α :=
  open scoped Classical in
  let Bs := if v l rch.P1 ≤ v l rch.P2 then rch.P1 else rch.P2
  let Bc := if v l rch.P1 ≤ v l rch.P2 then rch.P2 else rch.P1
  assignTriple i r l rch.L Bs Bc

lemma subcase2BAlloc_def (v : Fin 3 → Set α → ℝ) (i r l : Fin 3)
    (rch : RepartitionChoice α) :
    open scoped Classical in
    subcase2BAlloc v i r l rch =
      assignTriple i r l rch.L
        (if v l rch.P1 ≤ v l rch.P2 then rch.P1 else rch.P2)
        (if v l rch.P1 ≤ v l rch.P2 then rch.P2 else rch.P1) := by
  rfl

/-- Output of per-divider Algorithm 1: two allocations `(X, Y)` plus explicit EEFX certificates
`(certX, certY)` (mapping each agent `t` to a 3-allocation witnessing `IsEEFXCertificate`). -/
structure DividerResult (α : Type*) where
  /-- First allocation emitted for this divider. -/
  X : Fin 3 → Set α
  /-- Second allocation emitted for this divider. -/
  Y : Fin 3 → Set α
  /-- Explicit per-agent EEFX certificate allocations for `X`. -/
  certX : Fin 3 → Fin 3 → Set α
  /-- Explicit per-agent EEFX certificate allocations for `Y`. -/
  certY : Fin 3 → Fin 3 → Set α

/-- Explicit, deterministic per-divider Algorithm 1 (`alg:three-agent-construction`) driven purely
by divider `i`'s 3-partition `Mi` and a 2-partition oracle function `oracle2` (invoked ONLY on
the 4 pair-union queries in Case 2, and 0 times in Case 1). Never calls `exists_mms_partition`. -/
noncomputable def alg1DividerRun {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ) (i : Fin 3)
    (Mi : Fin 3 → Set α) (hMi_sub : ∀ s, Mi s ⊆ M)
    (oracle2 : Fin 3 → Set α → Set α × Set α) : DividerResult α := by
  classical
  let j := other1 i; let k := other2 i
  by_cases h1 : alg1DividerCase1 v i Mi
  · let sj := h1.choose; let sk := h1.choose_spec.choose
    let si : Fin 3 := if (0 : Fin 3) ≠ sj ∧ (0 : Fin 3) ≠ sk then 0
      else if (1 : Fin 3) ≠ sj ∧ (1 : Fin 3) ≠ sk then 1 else 2
    let X := assignTriple i j k (Mi si) (Mi sj) (Mi sk)
    exact ⟨X, X, fun _ ↦ X, fun _ ↦ X⟩
  · let sA := topSlot (v j) Mi; let sB := other1 sA; let sC := other2 sA
    let A := Mi sA; let B := Mi sB; let C := Mi sC
    let hABM : A ∪ B ⊆ M := Set.union_subset (hMi_sub sA) (hMi_sub sB)
    let hACM : A ∪ C ⊆ M := Set.union_subset (hMi_sub sA) (hMi_sub sC)
    let rj := nondividerRepartition hM (v j) A B C (oracle2 j (A ∪ B)) (oracle2 j (A ∪ C)) hABM hACM
    let rk := nondividerRepartition hM (v k) A B C (oracle2 k (A ∪ B)) (oracle2 k (A ∪ C)) hABM hACM
    let W1 := assignTriple i j k rj.Z A rj.L
    let cW1 : Fin 3 → Fin 3 → Set α := fun t ↦
      if t = k then swapSlotCert (tripleAlloc rj.P1 rj.P2 rj.L) k 2 else W1
    let W2 := assignTriple i k j rk.Z A rk.L
    let cW2 : Fin 3 → Fin 3 → Set α := fun t ↦
      if t = j then swapSlotCert (tripleAlloc rk.P1 rk.P2 rk.L) j 2 else W2
    if max (v k rj.P1) (v k rj.P2) < v k rj.L then
      if max (v j rk.P1) (v j rk.P2) < v j rk.L then exact ⟨W1, W2, cW1, cW2⟩
      else exact ⟨W1, W1, cW1, cW1⟩
    else if max (v j rk.P1) (v j rk.P2) < v j rk.L then
      exact ⟨W2, W2, cW2, cW2⟩
    else
      let Rj := subcase2BAlloc v i j k rj
      let sLj : Fin 3 := if rj.L = C then sC else sB
      let cRj : Fin 3 → Fin 3 → Set α := fun t ↦
        if t = i then swapSlotCert Mi i sLj else Rj
      let Rk := subcase2BAlloc v i k j rk
      let sLk : Fin 3 := if rk.L = C then sC else sB
      let cRk : Fin 3 → Fin 3 → Set α := fun t ↦
        if t = i then swapSlotCert Mi i sLk else Rk
      exact ⟨Rj, Rk, cRj, cRk⟩

/-- Named specification of `alg1DividerRun` (Lemma 3.2, both exact and `(1 - δ)`-approximate,
plus explicit EEFX certificates for Theorem 3.1). -/
structure DividerRunSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (δ : ℝ) (i : Fin 3)
    (res : DividerResult α) : Prop where
  allocX : GameTheory.IsAllocationOn M res.X
  allocY : GameTheory.IsAllocationOn M res.Y
  specX : ThreeAgentExPostSpec M v δ res.X
  specY : ThreeAgentExPostSpec M v δ res.Y
  certX_ok : ∀ t, IsEEFXCertificate M (v t) (res.X t) (res.certX t) t
  certY_ok : ∀ t, IsEEFXCertificate M (v t) (res.Y t) (res.certY t) t
  divX : (1 - δ) * mmsVal M 3 (v i) ≤ v i (res.X i)
  divY : (1 - δ) * mmsVal M 3 (v i) ≤ v i (res.Y i)
  tot_other : ∀ t : Fin 3, t ≠ i →
    (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (res.X t) + v t (res.Y t)

private lemma top_bundle_ge_prop {M : Set α} (hM : M.Finite) {u : Set α → ℝ}
    (hu : GameTheory.IsAdditiveOn M u) {P : Fin 3 → Set α} (hP : GameTheory.IsAllocationOn M P)
    {s : Fin 3} (hmax : ∀ r, u (P r) ≤ u (P s)) : propShare M 3 u ≤ u (P s) := by
  rw [propShare_def]
  have hsum : u (P 0) + u (P 1) + u (P 2) = u M := by
    simpa [Fin.sum_univ_three, add_assoc] using (hu.sum_of_isAllocationOn hP hM).symm
  linarith [hmax 0, hmax 1, hmax 2]

private lemma divider_case1_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin 3)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_efx : ∀ k, IsEFXSatisfied (v i) Mi k)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    {sj sk : Fin 3} (hsjk : sj ≠ sk)
    (hmax_j : ∀ r, v (other1 i) (Mi r) ≤ v (other1 i) (Mi sj))
    (hmax_k : ∀ r, v (other2 i) (Mi r) ≤ v (other2 i) (Mi sk)) :
    let si : Fin 3 := if (0 : Fin 3) ≠ sj ∧ (0 : Fin 3) ≠ sk then 0
      else if (1 : Fin 3) ≠ sj ∧ (1 : Fin 3) ≠ sk then 1 else 2
    let X := assignTriple i (other1 i) (other2 i) (Mi si) (Mi sj) (Mi sk)
    DividerRunSpec M v δ i ⟨X, X, fun _ ↦ X, fun _ ↦ X⟩ := by
  intro si X
  let j := other1 i; let k := other2 i
  obtain ⟨hij, hik, hjk⟩ := other_distinct i
  have hsi : si ≠ sj ∧ si ≠ sk := by dsimp only [si]; fin_cases sj <;> fin_cases sk <;> simp_all
  obtain ⟨hsij, hsik⟩ := hsi
  have hMi_tri : GameTheory.IsAllocationOn M (tripleAlloc (Mi si) (Mi sj) (Mi sk)) := by
    have hc : tripleAlloc (Mi si) (Mi sj) (Mi sk) = Mi ∘ (perm3 hsij hsik hsjk).symm := by
      funext s; fin_cases s <;> simp [perm3]
    rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc _
  have hX_alloc : GameTheory.IsAllocationOn M X := assignTriple_isAllocationOn hij hik hjk hMi_tri
  have hXi : X i = Mi si := assignTriple_apply_i _ _ _
  have hXj : X j = Mi sj := assignTriple_apply_j hij.symm _ _ _
  have hXk : X k = Mi sk := assignTriple_apply_k hik.symm hjk.symm _ _ _
  have hX_efx_j : IsEFXSatisfied (v j) X j :=
    top_isEFXSatisfied hM (hv j) (hnn j) hX_alloc fun r ↦ by
      rcases fin3_cover hij hik hjk r with rfl | rfl | rfl <;>
        simp [j, k, hXi, hXj, hXk, hmax_j]
  have hX_efx_k : IsEFXSatisfied (v k) X k :=
    top_isEFXSatisfied hM (hv k) (hnn k) hX_alloc fun r ↦ by
      rcases fin3_cover hij hik hjk r with rfl | rfl | rfl <;>
        simp [j, k, hXi, hXj, hXk, hmax_k]
  have hX_efx_i : IsEFXSatisfied (v i) X i := by
    rw [isEFXSatisfied_iff]; intro r hr
    rcases other_cover i r hr with rfl | rfl
    · rw [hXi, hXj]; exact (isEFXSatisfied_iff.mp (hMi_efx si)) sj hsij.symm
    · rw [hXi, hXk]; exact (isEFXSatisfied_iff.mp (hMi_efx si)) sk hsik.symm
  have hMi_val : (1 - δ) * mmsVal M 3 (v i) ≤ v i (X i) :=
    hXi ▸ hMi_mms.trans (GameTheory.bundleMin_le Mi (v i) si)
  have hprop_j : propShare M 3 (v j) ≤ v j (X j) :=
    hXj ▸ top_bundle_ge_prop hM (hv j) hMi_alloc hmax_j
  have hprop_k : propShare M 3 (v k) ≤ v k (X k) :=
    hXk ▸ top_bundle_ge_prop hM (hv k) hMi_alloc hmax_k
  have hmms_k_le : (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v k)) ≤ v k (X k) := by
    have hnn_k := mmsVal_nonneg hM 3 (hv k) (hnn k)
    have hle_k := mmsVal_le_propShare hM 3 (hv k)
    nlinarith
  have hrmms_k_le : (1 - δ) * rmmsVal M 3 (v k) ≤ v k (X k) := by
    have hnn_r := rmmsVal_nonneg hM 3 (hv k) (hnn k)
    have hle_r := rmmsVal_le_mmsVal hM 3 (hv k) (hnn k)
    have hle_k := mmsVal_le_propShare hM 3 (hv k)
    nlinarith
  have hspec : ThreeAgentExPostSpec M v δ X :=
    ⟨j, k, i, hjk, hij.symm, hik.symm, hX_efx_j, hprop_j, hX_efx_k,
      (min_le_right _ _).trans hmms_k_le, hrmms_k_le,
      isEFXSatisfied_imp_isEEFXSatisfied hX_alloc hX_efx_i, hMi_val⟩
  have hcert : ∀ t, IsEEFXCertificate M (v t) (X t) X t := fun t ↦ by
    rw [isEEFXCertificate_iff]; refine ⟨hX_alloc, rfl, ?_⟩
    rcases fin3_cover hij hik hjk t with rfl | rfl | rfl; exacts [hX_efx_i, hX_efx_j, hX_efx_k]
  have htot : ∀ t : Fin 3, t ≠ i →
      (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (X t) + v t (X t) := by
    intro t ht
    have htop : ∀ (st : Fin 3), X t = Mi st → (∀ r, v t (Mi r) ≤ v t (Mi st)) →
        (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (X t) + v t (X t) := fun st hXt hmt ↦ by
      obtain ⟨h1, h2, h12⟩ := other_distinct st
      have hT : GameTheory.IsAllocationOn M
          (tripleAlloc (Mi st) (Mi (other1 st)) (Mi (other2 st))) := by
        have hc : tripleAlloc (Mi st) (Mi (other1 st)) (Mi (other2 st)) =
            Mi ∘ (perm3 h1 h2 h12).symm := by
          funext s; fin_cases s <;> simp [perm3]
        rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc _
      have hgv := lemma_guarantee_value hM (hv t) hT (hmt _) (hmt _)
      have hnn_t := (hv t).nonneg_of_isNonnegOn (hnn t)
        (hMi_alloc.subset st) (hMi_alloc.finite hM st)
      rw [hXt]; nlinarith
    rcases other_cover i t ht with rfl | rfl
    · exact htop sj hXj hmax_j
    · exact htop sk hXk hmax_k
  exact ⟨hX_alloc, hX_alloc, hspec, hspec, hcert, hcert, hMi_val, hMi_val, htot⟩

private lemma subcase2A_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {i r l sA sB sC : Fin 3} (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
    (hsAB : sA ≠ sB) (hsAC : sA ≠ sC) (hsBC : sB ≠ sC)
    {Mi : Fin 3 → Set α} (_hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_efx : ∀ s, IsEFXSatisfied (v i) Mi s)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    {rch : RepartitionChoice α}
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc (Mi sA) (Mi sB) (Mi sC)))
    (hrBA : v r (Mi sB) ≤ v r (Mi sA)) (hrCA : v r (Mi sC) ≤ v r (Mi sA))
    (hspec_r : RepartitionSpec M (Mi sA) (Mi sB) (Mi sC) (v r) δ rch)
    (hlt : max (v l rch.P1) (v l rch.P2) < v l rch.L) :
    let W := assignTriple i r l rch.Z (Mi sA) rch.L
    let cW : Fin 3 → Fin 3 → Set α := fun t ↦
      if t = l then swapSlotCert (tripleAlloc rch.P1 rch.P2 rch.L) l 2 else W
    GameTheory.IsAllocationOn M W ∧ ThreeAgentExPostSpec M v δ W ∧
      (∀ t, IsEEFXCertificate M (v t) (W t) (cW t) t) ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (W i) ∧
      v r M - mmsVal M 3 (v r) ≤ 2 * v r (W r) ∧
      v l M - mmsVal M 3 (v l) ≤ 2 * v l (W l) := by
  intro W cW
  have hMi_val : ∀ s, (1 - δ) * mmsVal M 3 (v i) ≤ v i (Mi s) :=
    fun s ↦ hMi_mms.trans (GameTheory.bundleMin_le Mi (v i) s)
  have hAZL : GameTheory.IsAllocationOn M (tripleAlloc rch.Z (Mi sA) rch.L) := by
    rcases hspec_r.zl with ⟨hZ, hL⟩ | ⟨hZ, hL⟩ <;> rw [hZ, hL]
    · have hc : tripleAlloc (Mi sB) (Mi sA) (Mi sC) =
          tripleAlloc (Mi sA) (Mi sB) (Mi sC) ∘ Equiv.swap 0 1 := by
        funext s; fin_cases s <;> simp [Equiv.swap_apply_def]
      rw [hc]; exact isAllocationOn_comp_equiv hABC _
    · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
      have hc : tripleAlloc (Mi sC) (Mi sA) (Mi sB) = tripleAlloc (Mi sA) (Mi sB) (Mi sC) ∘ e := by
        funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
      rw [hc]; exact isAllocationOn_comp_equiv hABC e
  have hW_alloc : GameTheory.IsAllocationOn M W := assignTriple_isAllocationOn hir hil hrl hAZL
  have hWi : W i = rch.Z := assignTriple_apply_i _ _ _
  have hWr : W r = Mi sA := assignTriple_apply_j hir.symm _ _ _
  have hWl : W l = rch.L := assignTriple_apply_k hil.symm hrl.symm _ _ _
  obtain ⟨sZ, hZeq, hsZA, sL, hLeq, hsLA, hsLZ⟩ : ∃ sZ, rch.Z = Mi sZ ∧ sZ ≠ sA ∧
      ∃ sL, rch.L = Mi sL ∧ sL ≠ sA ∧ sL ≠ sZ := by
    rcases hspec_r.zl with ⟨hZ, hL⟩ | ⟨hZ, hL⟩
    · exact ⟨sB, hZ, hsAB.symm, sC, hL, hsAC.symm, hsBC.symm⟩
    · exact ⟨sC, hZ, hsAC.symm, sB, hL, hsAB.symm, hsBC⟩
  have hW_efx_r : IsEFXSatisfied (v r) W r :=
    top_isEFXSatisfied hM (hv r) (hnn r) hW_alloc fun t ↦ by
      rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
      · rw [hWi, hWr]; rcases hspec_r.zl with ⟨hZ, _⟩ | ⟨hZ, _⟩ <;> rw [hZ] <;> assumption
      · exact le_rfl
      · rw [hWl, hWr]; rcases hspec_r.zl with ⟨_, hL⟩ | ⟨_, hL⟩ <;> rw [hL] <;> assumption
  have hW_efx_i : IsEFXSatisfied (v i) W i := by
    rw [isEFXSatisfied_iff]; intro t ht
    rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
    · exact (ht rfl).elim
    · rw [hWi, hWr, hZeq]; exact (isEFXSatisfied_iff.mp (hMi_efx sZ)) sA hsZA.symm
    · rw [hWi, hWl, hZeq, hLeq]; exact (isEFXSatisfied_iff.mp (hMi_efx sZ)) sL hsLZ
  have htop_l : ∀ s : Fin 3,
      v l (tripleAlloc rch.P1 rch.P2 rch.L s) ≤ v l (tripleAlloc rch.P1 rch.P2 rch.L 2) := by
    intro s; fin_cases s
    · simpa using le_of_lt ((le_max_left _ _).trans_lt hlt)
    · simpa using le_of_lt ((le_max_right _ _).trans_lt hlt)
    · exact le_rfl
  have hcert_l : IsEEFXCertificate M (v l) (W l)
      (swapSlotCert (tripleAlloc rch.P1 rch.P2 rch.L) l 2) l :=
    swapSlotCert_isEEFXCertificate (isEEFXCertificate_iff.mpr ⟨hspec_r.triAlloc, by simp [hWl],
      top_isEFXSatisfied hM (hv l) (hnn l) hspec_r.triAlloc htop_l⟩)
  have hprop_r : propShare M 3 (v r) ≤ v r (W r) := by
    rw [hWr]; simpa using top_bundle_ge_prop hM (hv r) hABC (s := 0) fun s ↦ by
      fin_cases s <;> simp [hrBA, hrCA]
  have hprop_l : propShare M 3 (v l) ≤ v l (W l) := by
    rw [hWl]; simpa using top_bundle_ge_prop hM (hv l) hspec_r.triAlloc (s := 2) htop_l
  have hspecW : ThreeAgentExPostSpec M v δ W :=
    ⟨r, i, l, hir.symm, hrl, hil, hW_efx_r, hprop_r, hW_efx_i,
      (min_le_left _ _).trans (by rw [hWi, hZeq]; exact hMi_val sZ),
      by rw [hWi, hZeq]; nlinarith [rmmsVal_le_mmsVal hM 3 (hv i) (hnn i), hMi_val sZ],
      isEEFXSatisfied_iff.mpr ⟨_, hcert_l⟩,
      by nlinarith [mmsVal_nonneg hM 3 (hv l) (hnn l), mmsVal_le_propShare hM 3 (hv l)]⟩
  have hcerts : ∀ t, IsEEFXCertificate M (v t) (W t) (cW t) t := fun t ↦ by
    dsimp only [cW]; split_ifs with htl
    · subst htl; exact hcert_l
    · rw [isEEFXCertificate_iff]; refine ⟨hW_alloc, rfl, ?_⟩
      rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
      exacts [hW_efx_i, hW_efx_r, (htl rfl).elim]
  have hgv_r := lemma_guarantee_value hM (hv r) hABC hrBA hrCA
  have hPr_tri' : GameTheory.IsAllocationOn M (tripleAlloc rch.L rch.P1 rch.P2) := by
    let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
    have hc : tripleAlloc rch.L rch.P1 rch.P2 = tripleAlloc rch.P1 rch.P2 rch.L ∘ e := by
      funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
    rw [hc]; exact isAllocationOn_comp_equiv hspec_r.triAlloc e
  have hgv_l := lemma_guarantee_value hM (hv l) hPr_tri'
    (le_of_lt ((le_max_left _ _).trans_lt hlt)) (le_of_lt ((le_max_right _ _).trans_lt hlt))
  exact ⟨hW_alloc, hspecW, hcerts, by rw [hWi, hZeq]; exact hMi_val sZ,
    by rw [hWr]; linarith, by rw [hWl]; linarith⟩

private lemma subcase2B_single_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ}
    {i r l sA sB sC : Fin 3} (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_efx : ∀ s, IsEFXSatisfied (v i) Mi s)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    {rch : RepartitionChoice α}
    (hspec_r : RepartitionSpec M (Mi sA) (Mi sB) (Mi sC) (v r) δ rch)
    (hnot2A : v l rch.L ≤ max (v l rch.P1) (v l rch.P2)) :
    let R := subcase2BAlloc v i r l rch
    let sL : Fin 3 := if rch.L = Mi sC then sC else sB
    let cR : Fin 3 → Fin 3 → Set α := fun t ↦ if t = i then swapSlotCert Mi i sL else R
    GameTheory.IsAllocationOn M R ∧ ThreeAgentExPostSpec M v δ R ∧
      (∀ t, IsEEFXCertificate M (v t) (R t) (cR t) t) ∧
      R i = rch.L ∧ ((R r = rch.P1 ∧ R l = rch.P2) ∨ (R r = rch.P2 ∧ R l = rch.P1)) ∧
      v l (R r) ≤ v l (R l) ∧ min (v r rch.P1) (v r rch.P2) ≤ v r (R r) ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (R i) := by
  classical
  intro R sL cR
  let Bs := if v l rch.P1 ≤ v l rch.P2 then rch.P1 else rch.P2
  let Bc := if v l rch.P1 ≤ v l rch.P2 then rch.P2 else rch.P1
  have hLeq : rch.L = Mi sL := by
    dsimp only [sL]; split_ifs with hC
    · exact hC
    · rcases hspec_r.zl with ⟨_, hL⟩ | ⟨_, hL⟩
      · exact (hC hL).elim
      · exact hL
  have htri_efx : GameTheory.IsAllocationOn M (tripleAlloc rch.L Bs Bc) ∧
      IsEFXSatisfied (v r) (tripleAlloc rch.L Bs Bc) 1 ∧ v l Bs ≤ v l Bc ∧ v l rch.L ≤ v l Bc := by
    dsimp only [Bs, Bc]; split_ifs with hle
    · refine ⟨?_, ?_, hle, by rwa [max_eq_right hle] at hnot2A⟩
      · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
        have hc : tripleAlloc rch.L rch.P1 rch.P2 = tripleAlloc rch.P1 rch.P2 rch.L ∘ e := by
          funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
        rw [hc]; exact isAllocationOn_comp_equiv hspec_r.triAlloc e
      · rw [isEFXSatisfied_iff]; intro s hs; fin_cases s
        · simpa using (isEFXSatisfied_iff.mp (hspec_r.efx 0 (by decide))) 2 (by decide)
        · exact (hs rfl).elim
        · simpa using (isEFXSatisfied_iff.mp (hspec_r.efx 0 (by decide))) 1 (by decide)
    · push Not at hle
      refine ⟨?_, ?_, le_of_lt hle, by rwa [max_eq_left (le_of_lt hle)] at hnot2A⟩
      · have hc : tripleAlloc rch.L rch.P2 rch.P1 =
            tripleAlloc rch.P1 rch.P2 rch.L ∘ Equiv.swap 0 2 := by
          funext s; fin_cases s <;> simp [Equiv.swap_apply_def]
        rw [hc]; exact isAllocationOn_comp_equiv hspec_r.triAlloc _
      · rw [isEFXSatisfied_iff]; intro s hs; fin_cases s
        · simpa using (isEFXSatisfied_iff.mp (hspec_r.efx 1 (by decide))) 2 (by decide)
        · exact (hs rfl).elim
        · simpa using (isEFXSatisfied_iff.mp (hspec_r.efx 1 (by decide))) 0 (by decide)
  obtain ⟨htri_R, hefx_r_tri, hle_l, hL_le_l⟩ := htri_efx
  have hR_alloc : GameTheory.IsAllocationOn M R := assignTriple_isAllocationOn hir hil hrl htri_R
  have hRi : R i = rch.L := assignTriple_apply_i (k := l) _ _ _
  have hRr : R r = Bs := assignTriple_apply_j (k := l) hir.symm _ _ _
  have hRl : R l = Bc := assignTriple_apply_k hil.symm hrl.symm _ _ _
  have hR_efx_l : IsEFXSatisfied (v l) R l :=
    top_isEFXSatisfied hM (hv l) (hnn l) hR_alloc fun t ↦ by
      rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
      exacts [by rw [hRi, hRl]; exact hL_le_l, by rw [hRr, hRl]; exact hle_l, le_rfl]
  have hR_efx_r : IsEFXSatisfied (v r) R r := by
    rw [isEFXSatisfied_iff]; intro t ht
    rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
    · rw [hRi, hRr]; simpa using (isEFXSatisfied_iff.mp hefx_r_tri) 0 (by decide)
    · exact (ht rfl).elim
    · rw [hRr, hRl]; simpa using (isEFXSatisfied_iff.mp hefx_r_tri) 2 (by decide)
  have hcert_i : IsEEFXCertificate M (v i) (R i) (swapSlotCert Mi i sL) i :=
    swapSlotCert_isEEFXCertificate
      (isEEFXCertificate_iff.mpr ⟨hMi_alloc, by rw [hRi, hLeq], hMi_efx sL⟩)
  have hprop_l : propShare M 3 (v l) ≤ v l (R l) := by
    rw [hRl]; simpa using top_bundle_ge_prop hM (hv l) htri_R (s := 2) fun s ↦ by
      fin_cases s <;> simp [hL_le_l, hle_l]
  have hmin_r : min (v r rch.P1) (v r rch.P2) ≤ v r (R r) := by
    rw [hRr]; dsimp only [Bs]; split_ifs; exacts [min_le_left _ _, min_le_right _ _]
  have hmms_i : (1 - δ) * mmsVal M 3 (v i) ≤ v i (R i) := by
    rw [hRi, hLeq]; exact hMi_mms.trans (GameTheory.bundleMin_le Mi (v i) sL)
  have hspecR : ThreeAgentExPostSpec M v δ R :=
    ⟨l, r, i, hrl.symm, hil.symm, hir.symm, hR_efx_l, hprop_l, hR_efx_r,
      (min_le_right _ _).trans (hspec_r.ge_910.trans hmin_r), hspec_r.ge_rmms.trans hmin_r,
      isEEFXSatisfied_iff.mpr ⟨_, hcert_i⟩, hmms_i⟩
  have hcerts : ∀ t, IsEEFXCertificate M (v t) (R t) (cR t) t := fun t ↦ by
    dsimp only [cR]; split_ifs with hti
    · subst hti; exact hcert_i
    · rw [isEEFXCertificate_iff]; refine ⟨hR_alloc, rfl, ?_⟩
      rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
      exacts [(hti rfl).elim, hR_efx_r, hR_efx_l]
  have hcases : (R r = rch.P1 ∧ R l = rch.P2) ∨ (R r = rch.P2 ∧ R l = rch.P1) := by
    rw [hRr, hRl]; dsimp only [Bs, Bc]; split_ifs; exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  exact ⟨hR_alloc, hspecR, hcerts, hRi, hcases, by rw [hRr, hRl]; exact hle_l, hmin_r, hmms_i⟩

private lemma subcase2B_tot_val {M A B C : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {i t o : Fin 3} (hit : i ≠ t) (hio : i ≠ o) (hto : t ≠ o)
    (hABM : A ∪ B ⊆ M) (hACM : A ∪ C ⊆ M)
    {rt ro : RepartitionChoice α} {Rt Ro : Fin 3 → Set α}
    (hRo_alloc : GameTheory.IsAllocationOn M Ro)
    (hRt_spec : RepartitionSpec M A B C (v t) δ rt)
    (hRo_spec : RepartitionSpec M A B C (v o) δ ro)
    (hRo_i : Ro i = ro.L)
    (hRo_cases : (Ro o = ro.P1 ∧ Ro t = ro.P2) ∨ (Ro o = ro.P2 ∧ Ro t = ro.P1))
    (hRo_le : v t (Ro o) ≤ v t (Ro t)) (hRt_min : min (v t rt.P1) (v t rt.P2) ≤ v t (Rt t)) :
    (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (Rt t) + v t (Ro t) := by
  have hRo_tri : GameTheory.IsAllocationOn M (tripleAlloc (Ro t) (Ro o) (Ro i)) := by
    have hc : tripleAlloc (Ro t) (Ro o) (Ro i) = Ro ∘ (perm3 hto hit.symm hio.symm).symm := by
      funext s; fin_cases s <;> simp [perm3]
    rw [hc]; exact isAllocationOn_comp_equiv hRo_alloc _
  have hRoi_le : v t (Ro i) ≤ v t (Rt t) := by
    have h1 : v t ro.L ≤ max (v t B) (v t C) := by
      rcases hRo_spec.zl with ⟨_, hL⟩ | ⟨_, hL⟩ <;> rw [hL]
      exacts [le_max_right _ _, le_max_left _ _]
    rw [hRo_i]; exact h1.trans (hRt_spec.ge_maxBC.trans hRt_min)
  have hRoo_le : (1 - δ) * v t (Ro o) ≤ v t (Rt t) := by
    have hpair_Ro : GameTheory.IsAllocationOn (A ∪ ro.Z) (pairAlloc (Ro o) (Ro t)) := by
      rcases hRo_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hRo_spec.pairAlloc
      · rw [h1, h2]
        obtain ⟨hu, hd⟩ := isAllocationOn_pairAlloc_iff.mp hRo_spec.pairAlloc
        exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hu, hd.symm⟩
    have hAZ_fin : (A ∪ ro.Z).Finite := by
      rcases hRo_spec.zl with ⟨hZ, _⟩ | ⟨hZ, _⟩ <;> rw [hZ]
      exacts [hM.subset hABM, hM.subset hACM]
    have hbm : v t (Ro o) ≤ mmsVal (A ∪ ro.Z) 2 (v t) := by
      have h := bundleMin_le_mmsVal hAZ_fin (v := v t) hpair_Ro
      rwa [bundleMin_pairAlloc, min_eq_left hRo_le] at h
    have hle_max :
        mmsVal (A ∪ ro.Z) 2 (v t) ≤ max (mmsVal (A ∪ B) 2 (v t)) (mmsVal (A ∪ C) 2 (v t)) := by
      rcases hRo_spec.zl with ⟨hZ, _⟩ | ⟨hZ, _⟩ <;> rw [hZ]
      exacts [le_max_left _ _, le_max_right _ _]
    exact (mul_le_mul_of_nonneg_left (hbm.trans hle_max) (by linarith)).trans
      (hRt_spec.ge_maxMMS.trans hRt_min)
  exact lemma_total_val_case_2_approx hM (hv t) (hnn t) hδ0 hδ1 hRo_tri hRoi_le hRo_le hRoo_le

/-- Complete specification of `alg1DividerRun`: proves Lemma 3.2 (exact and `(1 - δ)`-approximate)
plus explicit EEFX certificates directly on the deterministic output of `alg1DividerRun`. -/
theorem alg1DividerRun_spec {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin 3)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_efx : ∀ k, IsEFXSatisfied (v i) Mi k)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    {oracle2 : Fin 3 → Set α → Set α × Set α}
    (horacle2 : ¬ alg1DividerCase1 v i Mi →
      let sA := topSlot (v (other1 i)) Mi
      ∀ l ∈ ({other1 i, other2 i} : Finset (Fin 3)),
      ∀ sX ∈ ({other1 sA, other2 sA} : Finset (Fin 3)),
        let Q := oracle2 l (Mi sA ∪ Mi sX)
        GameTheory.IsAllocationOn (Mi sA ∪ Mi sX) (pairAlloc Q.1 Q.2) ∧
        (1 - δ) * mmsVal (Mi sA ∪ Mi sX) 2 (v l) ≤ min (v l Q.1) (v l Q.2)) :
    DividerRunSpec M v δ i (alg1DividerRun hM v i Mi (fun s ↦ hMi_alloc.subset s) oracle2) := by
  classical
  dsimp only [alg1DividerRun]
  by_cases h1 : alg1DividerCase1 v i Mi
  · simp only [h1, ↓reduceDIte]
    obtain ⟨hsjk, hmax_j, hmax_k⟩ := h1.choose_spec.choose_spec
    exact divider_case1_spec hM hv hnn hδ0 hδ1 i hMi_alloc hMi_efx hMi_mms hsjk hmax_j hmax_k
  · simp only [h1, ↓reduceDIte]
    let j := other1 i; let k := other2 i
    obtain ⟨hij, hik, hjk⟩ := other_distinct i
    let sA := topSlot (v j) Mi; let sB := other1 sA; let sC := other2 sA
    obtain ⟨hsAB, hsAC, hsBC⟩ := other_distinct sA
    have hsAk : sA = topSlot (v k) Mi := by
      by_contra hne; exact h1 ⟨sA, topSlot (v k) Mi, hne, topSlot_ge (v j) Mi, topSlot_ge (v k) Mi⟩
    have hjBA : v j (Mi sB) ≤ v j (Mi sA) := topSlot_ge (v j) Mi sB
    have hjCA : v j (Mi sC) ≤ v j (Mi sA) := topSlot_ge (v j) Mi sC
    have hkBA : v k (Mi sB) ≤ v k (Mi sA) := hsAk ▸ topSlot_ge (v k) Mi sB
    have hkCA : v k (Mi sC) ≤ v k (Mi sA) := hsAk ▸ topSlot_ge (v k) Mi sC
    have hABC : GameTheory.IsAllocationOn M (tripleAlloc (Mi sA) (Mi sB) (Mi sC)) := by
      have hc : tripleAlloc (Mi sA) (Mi sB) (Mi sC) = Mi ∘ (perm3 hsAB hsAC hsBC).symm := by
        funext s; fin_cases s <;> simp [sA, sB, sC, perm3]
      rw [hc]; exact isAllocationOn_comp_equiv hMi_alloc _
    have hABM : Mi sA ∪ Mi sB ⊆ M := Set.union_subset (hMi_alloc.subset sA) (hMi_alloc.subset sB)
    have hACM : Mi sA ∪ Mi sC ⊆ M := Set.union_subset (hMi_alloc.subset sA) (hMi_alloc.subset sC)
    have hrj := nondividerRepartition_spec hM (hv j) (hnn j) hABC hjBA hjCA hδ0 hδ1 hABM hACM
      (horacle2 h1 j (by simp [j]) sB (by simp [j, sA, sB]))
      (horacle2 h1 j (by simp [j]) sC (by simp [j, sA, sC]))
    have hrk := nondividerRepartition_spec hM (hv k) (hnn k) hABC hkBA hkCA hδ0 hδ1 hABM hACM
      (horacle2 h1 k (by simp [k]) sB (by simp [j, sA, sB]))
      (horacle2 h1 k (by simp [k]) sC (by simp [j, sA, sC]))
    by_cases h2Aj : max (v k (nondividerRepartition hM (v j) (Mi sA) (Mi sB) (Mi sC)
        (oracle2 j (Mi sA ∪ Mi sB)) (oracle2 j (Mi sA ∪ Mi sC)) hABM hACM).P1)
        (v k (nondividerRepartition hM (v j) (Mi sA) (Mi sB) (Mi sC)
          (oracle2 j (Mi sA ∪ Mi sB)) (oracle2 j (Mi sA ∪ Mi sC)) hABM hACM).P2) <
        v k (nondividerRepartition hM (v j) (Mi sA) (Mi sB) (Mi sC)
          (oracle2 j (Mi sA ∪ Mi sB)) (oracle2 j (Mi sA ∪ Mi sC)) hABM hACM).L
    · simp only [j, k, sA, sB, sC] at h2Aj ⊢
      simp only [h2Aj, ↓reduceDIte]
      by_cases h2Ak : max (v j (nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
          (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM).P1)
          (v j (nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
            (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM).P2) <
          v j (nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
            (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM).L
      · simp only [j, k, sA, sB, sC] at h2Ak ⊢
        simp only [h2Ak, ↓reduceDIte]
        obtain ⟨hW1a, hW1s, hW1c, hW1i, hW1r, hW1l⟩ := subcase2A_spec hM hv hnn hδ0 hδ1
          hij hik hjk hsAB hsAC hsBC hMi_alloc hMi_efx hMi_mms hABC hjBA hjCA hrj h2Aj
        obtain ⟨hW2a, hW2s, hW2c, hW2i, hW2r, hW2l⟩ := subcase2A_spec hM hv hnn hδ0 hδ1
          hik hij hjk.symm hsAB hsAC hsBC hMi_alloc hMi_efx hMi_mms hABC hkBA hkCA hrk h2Ak
        refine ⟨hW1a, hW2a, hW1s, hW2s, hW1c, hW2c, hW1i, hW2i, fun t ht ↦ ?_⟩
        rcases other_cover i t ht with rfl | rfl
        · have hnn1 := (hv j).nonneg_of_isNonnegOn (hnn j) (hW1a.subset j) (hW1a.finite hM j)
          have hnn2 := (hv j).nonneg_of_isNonnegOn (hnn j) (hW2a.subset j) (hW2a.finite hM j)
          nlinarith
        · have hnn1 := (hv k).nonneg_of_isNonnegOn (hnn k) (hW1a.subset k) (hW1a.finite hM k)
          have hnn2 := (hv k).nonneg_of_isNonnegOn (hnn k) (hW2a.subset k) (hW2a.finite hM k)
          nlinarith
      · simp only [j, k, sA, sB, sC] at h2Ak ⊢
        simp only [h2Ak, ↓reduceDIte]
        obtain ⟨hW1a, hW1s, hW1c, hW1i, hW1r, hW1l⟩ := subcase2A_spec hM hv hnn hδ0 hδ1
          hij hik hjk hsAB hsAC hsBC hMi_alloc hMi_efx hMi_mms hABC hjBA hjCA hrj h2Aj
        refine ⟨hW1a, hW1a, hW1s, hW1s, hW1c, hW1c, hW1i, hW1i, fun t ht ↦ ?_⟩
        rcases other_cover i t ht with rfl | rfl
        · nlinarith [(hv j).nonneg_of_isNonnegOn (hnn j) (hW1a.subset j) (hW1a.finite hM j)]
        · nlinarith [(hv k).nonneg_of_isNonnegOn (hnn k) (hW1a.subset k) (hW1a.finite hM k)]
    · simp only [j, k, sA, sB, sC] at h2Aj ⊢
      simp only [h2Aj, ↓reduceDIte]
      by_cases h2Ak' : max (v j (nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
          (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM).P1)
          (v j (nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
            (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM).P2) <
          v j (nondividerRepartition hM (v k) (Mi sA) (Mi sB) (Mi sC)
            (oracle2 k (Mi sA ∪ Mi sB)) (oracle2 k (Mi sA ∪ Mi sC)) hABM hACM).L
      · simp only [j, k, sA, sB, sC] at h2Ak' ⊢
        simp only [h2Ak', ↓reduceDIte]
        obtain ⟨hW2a, hW2s, hW2c, hW2i, hW2r, hW2l⟩ := subcase2A_spec hM hv hnn hδ0 hδ1
          hik hij hjk.symm hsAB hsAC hsBC hMi_alloc hMi_efx hMi_mms hABC hkBA hkCA hrk h2Ak'
        refine ⟨hW2a, hW2a, hW2s, hW2s, hW2c, hW2c, hW2i, hW2i, fun t ht ↦ ?_⟩
        rcases other_cover i t ht with rfl | rfl
        · nlinarith [(hv j).nonneg_of_isNonnegOn (hnn j) (hW2a.subset j) (hW2a.finite hM j)]
        · nlinarith [(hv k).nonneg_of_isNonnegOn (hnn k) (hW2a.subset k) (hW2a.finite hM k)]
      · simp only [j, k, sA, sB, sC] at h2Ak' ⊢
        simp only [h2Ak', ↓reduceDIte]
        push Not at h2Aj h2Ak'
        obtain ⟨hRja, hRjs, hRjc, hRji, hRj_cases, hRj_le, hRj_min, hRji_mms⟩ :=
          subcase2B_single_spec hM hv hnn hij hik hjk hMi_alloc hMi_efx hMi_mms hrj h2Aj
        obtain ⟨hRka, hRks, hRkc, hRki, hRk_cases, hRk_le, hRk_min, hRki_mms⟩ :=
          subcase2B_single_spec hM hv hnn hik hij hjk.symm hMi_alloc hMi_efx hMi_mms hrk h2Ak'
        refine ⟨hRja, hRka, hRjs, hRks, hRjc, hRkc, hRji_mms, hRki_mms, fun t ht ↦ ?_⟩
        rcases other_cover i t ht with rfl | rfl
        · exact subcase2B_tot_val hM hv hnn hδ0 hδ1 hij hik hjk hABM hACM
            hRka hrj hrk hRki hRk_cases hRk_le hRj_min
        · have h := subcase2B_tot_val hM hv hnn hδ0 hδ1 hik hij hjk.symm hABM hACM
            hRja hrk hrj hRji hRj_cases hRj_le hRk_min
          linarith

end DividerAlgorithm

end Papers.arxiv_2602_14668
