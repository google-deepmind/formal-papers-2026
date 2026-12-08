/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import Papers.arxiv_2602_14668.CoarseAtomic910
public import Papers.arxiv_2602_14668.FPTAS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Agent BoBW Fairness: Existence, Certificates, and FPTAS

Formalization of Section 3, Appendix B.1–B.2, and Lemma F.1 of arXiv:2602.14668v2:
- Lemma B.1 (`lem:bundle-at-least-prop-is-EEFX`): any bundle of value ≥ `PROP(v, 3)` is
  EEFX-satisfactory (constructive certificate via `Realloc`).
- Algorithm 2 (`alg:partition`, `mmsEfxImprovedRePartition`) and its monotonicity/EFX/MMS
  specification.
- Algorithm 1 (`alg:three-agent-construction`) parameterized by exact or `(1 - δ)`-approximate
  MMS partitions, producing `(X^i, Y^i)` together with explicit EEFX certificates and RMMS
  guarantees (Lemma F.1).
- Observation B.1 (`obs:repartition-larger`), Lemmas 3.3–3.6 (`lem:guarantee-value`,
  `lem:total-val-case-2`, `lem:reallocation-is-still-EFX`, `lem:val-910-mms`), and Lemma 3.2
  (`lem:main-lemma`).
- Theorem 1.1 (`thm:three-agents-main`): exact ex-ante proportionality, support size 6, ex-post
  (EFX + PROP, EFX + max(9/10-MMS, RMMS), EEFX + MMS), hence IMMX, EEFX, 9/10-MMS, and RMMS.
- Lemma 3.1 (`lem:poly-time-3`): explicit oracle-parameterized construction using at most 15 MMS
  oracle calls (`3` three-way + `≤ 12` two-way).
- Theorem 3.1 (`lem:verification`): polynomial-time verifiability via explicit EEFX certificates
  and the 3-agent MMS FPTAS.
- Theorem 3.2 (`thm:bobw-poly-approx`) & Remark 3.1 (`remark1`): unconditional FPTAS achieving
  ex-ante `(1 - ε)`-PROP and ex-post `(EFX + PROP, EFX + max((9/10 - ε)-MMS, (1 - ε)-RMMS),
  EEFX + (1 - ε)-MMS)`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

variable {α : Type*}

/-! ## Section 3 / Appendix B: Foundational Lemmas -/

section ThreeAgentFoundations

/-- Helper: if `v Y ≤ v X` under an additive nonnegative valuation on `M` with `Y ⊆ M`, then `X`
EFX-dominates `Y`. -/
lemma efxDominates_of_le {M X Y : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hYM : Y ⊆ M) (hle : v Y ≤ v X) : EFXDominates v X Y := by
  rw [efxDominates_iff]
  intro g _
  exact (hv.mono_of_isNonnegOn hnn Set.sdiff_subset hYM (hM.subset hYM)).trans hle

/-- Lemma B.1 (`lem:bundle-at-least-prop-is-EEFX`):
For an additive nonnegative valuation `v` on finite `M`, any subset `X ⊆ M` with
`v(X) ≥ PROP(v, 3) = v(M) / 3` is EEFX-satisfactory (with an explicit certificate constructed by
running `Realloc` on `(M \ X, ∅)`). -/
theorem lemma_bundle_ge_prop_is_eefx {M X : Set α} (hM : M.Finite) (hXM : X ⊆ M)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hprop : propShare M 3 v ≤ v X) (i : Fin 3) :
    IsEEFXSatisfied M v (Fin 3) i X := by
  let R : Set α := M \ X
  have hRM : R ⊆ M := Set.sdiff_subset
  have hRfin : R.Finite := hM.subset hRM
  have hvR : GameTheory.IsAdditiveOn R v := hv.mono hRM
  have hnnR : GameTheory.IsNonnegOn R v :=
    GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn g (hRM hg)
  have hinit : GameTheory.IsAllocationOn R (pairAlloc R ∅) := by
    rw [isAllocationOn_pairAlloc_iff]
    exact ⟨Set.union_empty R, Set.disjoint_empty R⟩
  let Q := realloc hRfin v (pairAlloc R ∅)
  have hQ_alloc : GameTheory.IsAllocationOn R Q := realloc_isAllocationOn hRfin v hinit
  have hQ_efx : ∀ j, IsEFXSatisfied v Q j := realloc_isEFXSatisfied hRfin hvR hnnR hinit
  have hRX_disj : Disjoint X R := disjoint_sdiff_self_right
  have hQ0_sub : Q 0 ⊆ R := hQ_alloc.subset 0
  have hQ1_sub : Q 1 ⊆ R := hQ_alloc.subset 1
  have hQ_union : Q 0 ∪ Q 1 = R := by
    have hu := hQ_alloc.iUnion_eq
    have : (⋃ j : Fin 2, Q j) = Q 0 ∪ Q 1 := by
      ext x; simp [Fin.exists_fin_two]
    exact this.symm.trans hu
  have hQ_disj : Disjoint (Q 0) (Q 1) := hQ_alloc.disjoint (by decide)
  let C : Fin 3 → Set α := tripleAlloc X (Q 0) (Q 1)
  have hC_alloc : GameTheory.IsAllocationOn M C := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨?_, hRX_disj.mono_right hQ0_sub, hRX_disj.mono_right hQ1_sub, hQ_disj⟩
    rw [Set.union_assoc, hQ_union, Set.union_sdiff_cancel hXM]
  have hsum : v X + v (Q 0) + v (Q 1) = v M := by
    have hs := (hv.sum_of_isAllocationOn hC_alloc hM).symm
    simpa [C, Fin.sum_univ_three, add_assoc] using hs
  rw [propShare_def] at hprop
  have hmin_le : min (v (Q 0)) (v (Q 1)) ≤ v X := by
    rcases le_total (v (Q 0)) (v (Q 1)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hC_efx0 : IsEFXSatisfied v C 0 := by
    rw [isEFXSatisfied_iff]
    intro k hk
    rw [efxDominates_iff]
    intro g hg
    have hdom : ∀ j : Fin 2, g ∈ Q j → v (Q j \ {g}) ≤ v X := by
      intro j hgj
      rcases le_total (v (Q j)) (v (Q (1 - j))) with hle | hle
      · have hqj_le : v (Q j) ≤ v X := by
          have : v (Q j) = min (v (Q 0)) (v (Q 1)) := by
            fin_cases j
            · exact (min_eq_left hle).symm
            · exact (min_eq_right hle).symm
          linarith
        have hsub : v (Q j \ {g}) ≤ v (Q j) :=
          hv.mono_of_isNonnegOn hnn Set.sdiff_subset (hQ_alloc.subset j |>.trans hRM)
            (hQ_alloc.finite hRfin j)
        linarith
      · have hne : (1 - j) ≠ j := by fin_cases j <;> decide
        have hefx_other :=
          (efxDominates_iff.mp ((isEFXSatisfied_iff.mp (hQ_efx (1 - j))) j hne.symm)) g hgj
        have hother_le : v (Q (1 - j)) ≤ v X := by
          have : v (Q (1 - j)) = min (v (Q 0)) (v (Q 1)) := by
            fin_cases j
            · exact (min_eq_right hle).symm
            · exact (min_eq_left hle).symm
          linarith
        exact hefx_other.trans hother_le
    fin_cases k
    · exact (hk rfl).elim
    · simpa [C] using hdom 0 (by simpa [C] using hg)
    · simpa [C] using hdom 1 (by simpa [C] using hg)
  exact isEEFXSatisfied_of_exists_slot (j := 0)
    (isEEFXCertificate_iff.mpr ⟨hC_alloc, tripleAlloc_zero X (Q 0) (Q 1), hC_efx0⟩) i

/-- Lemma 3.3 (`lem:guarantee-value`):
For any 3-partition `(S0, S1, S2)` of finite `M` and additive `v`, if `S0` is a top-valued bundle
(`v(S0) ≥ v(S1), v(S2)`), then `2 * v(S0) ≥ v(S0) + max(v(S1), v(S2)) ≥ v(M) - MMS(v, 3)`. -/
theorem lemma_guarantee_value {M S0 S1 S2 : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v)
    (hS : GameTheory.IsAllocationOn M (tripleAlloc S0 S1 S2))
    (h01 : v S1 ≤ v S0) (h02 : v S2 ≤ v S0) :
    v M - mmsVal M 3 v ≤ v S0 + max (v S1) (v S2) ∧
    v S0 + max (v S1) (v S2) ≤ 2 * v S0 := by
  have hsum : v S0 + v S1 + v S2 = v M := by
    have hs := (hv.sum_of_isAllocationOn hS hM).symm
    simpa [Fin.sum_univ_three, add_assoc] using hs
  have hmin_le : min (v S1) (v S2) ≤ mmsVal M 3 v := by
    have hbm := bundleMin_le_mmsVal hM (v := v) hS
    rw [bundleMin_tripleAlloc] at hbm
    have hmin_eq : min (v S0) (min (v S1) (v S2)) = min (v S1) (v S2) :=
      min_eq_right ((min_le_left _ _).trans h01)
    linarith
  have hmax_min : max (v S1) (v S2) + min (v S1) (v S2) = v S1 + v S2 := max_add_min _ _
  have hmax_le : max (v S1) (v S2) ≤ v S0 := max_le h01 h02
  exact ⟨by linarith, by linarith⟩

end ThreeAgentFoundations

/-! ## Algorithm 2: `MMS-EFX-Improved-RePartition` -/

section ImprovedRePartition

/-- Algorithm 2 (`alg:partition`, `MMS-EFX-Improved-RePartition`) parameterized by a candidate
2-partition `(X', Y')` of `A ∪ B` (from an exact or `(1 - δ)`-approximate MMS oracle).
Applies `Realloc` to `(X', Y')`, and falls back to `Realloc(A, B)` if the minimum bundle value
dropped below `min(v A, v B)`. -/
noncomputable def mmsEfxImprovedRePartition {M : Set α} (hM : M.Finite)
    (v : Set α → ℝ) (A B X' Y' : Set α)
    (hABM : A ∪ B ⊆ M) : Set α × Set α :=
  open scoped Classical in
  let hABfin : (A ∪ B).Finite := hM.subset hABM
  let P1 := realloc hABfin v (pairAlloc X' Y')
  if min (v (P1 0)) (v (P1 1)) < min (v A) (v B) then
    let P2 := realloc hABfin v (pairAlloc A B)
    (P2 0, P2 1)
  else
    (P1 0, P1 1)

/-- Specification of Algorithm 2 (`alg:partition`): returns an EFX 2-partition `(A', B')` of
`A ∪ B` whose minimum bundle value is at least `max(min(v A, v B), min(v X', v Y'))`. -/
theorem mmsEfxImprovedRePartition_spec {M A B X' Y' : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABM : A ∪ B ⊆ M)
    (hAB : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc A B))
    (hXY : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc X' Y')) :
    let res := mmsEfxImprovedRePartition hM v A B X' Y' hABM
    GameTheory.IsAllocationOn (A ∪ B) (pairAlloc res.1 res.2) ∧
    (∀ k, IsEFXSatisfied v (pairAlloc res.1 res.2) k) ∧
    min (v A) (v B) ≤ min (v res.1) (v res.2) ∧
    min (v X') (v Y') ≤ min (v res.1) (v res.2) := by
  intro res
  have hABfin : (A ∪ B).Finite := hM.subset hABM
  have hvAB : GameTheory.IsAdditiveOn (A ∪ B) v := hv.mono hABM
  have hnnAB : GameTheory.IsNonnegOn (A ∪ B) v :=
    GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp hnn g (hABM hg)
  let P1 := realloc hABfin v (pairAlloc X' Y')
  let P2 := realloc hABfin v (pairAlloc A B)
  have hP1_alloc : GameTheory.IsAllocationOn (A ∪ B) P1 := realloc_isAllocationOn hABfin v hXY
  have hP2_alloc : GameTheory.IsAllocationOn (A ∪ B) P2 := realloc_isAllocationOn hABfin v hAB
  have hP1_efx : ∀ k, IsEFXSatisfied v P1 k := realloc_isEFXSatisfied hABfin hvAB hnnAB hXY
  have hP2_efx : ∀ k, IsEFXSatisfied v P2 k := realloc_isEFXSatisfied hABfin hvAB hnnAB hAB
  have hP1_min : min (v X') (v Y') ≤ min (v (P1 0)) (v (P1 1)) := by
    have h := realloc_bundleMin_ge hABfin hvAB hnnAB hXY
    rw [bundleMin_pairAlloc] at h
    have hbm : GameTheory.bundleMin P1 v = min (v (P1 0)) (v (P1 1)) := by
      have hp : pairAlloc (P1 0) (P1 1) = P1 := by
        funext j; fin_cases j
        · simp only [Fin.zero_eta, pairAlloc_zero]
        · simp only [Fin.mk_one, pairAlloc_one]
      calc GameTheory.bundleMin P1 v
        _ = GameTheory.bundleMin (pairAlloc (P1 0) (P1 1)) v := by rw [hp]
        _ = min (v (P1 0)) (v (P1 1)) := bundleMin_pairAlloc _ _ _
    linarith
  have hP2_min : min (v A) (v B) ≤ min (v (P2 0)) (v (P2 1)) := by
    have h := realloc_bundleMin_ge hABfin hvAB hnnAB hAB
    rw [bundleMin_pairAlloc] at h
    have hbm : GameTheory.bundleMin P2 v = min (v (P2 0)) (v (P2 1)) := by
      have hp : pairAlloc (P2 0) (P2 1) = P2 := by
        funext j; fin_cases j
        · simp only [Fin.zero_eta, pairAlloc_zero]
        · simp only [Fin.mk_one, pairAlloc_one]
      calc GameTheory.bundleMin P2 v
        _ = GameTheory.bundleMin (pairAlloc (P2 0) (P2 1)) v := by rw [hp]
        _ = min (v (P2 0)) (v (P2 1)) := bundleMin_pairAlloc _ _ _
    linarith
  have hp1 : pairAlloc (P1 0) (P1 1) = P1 := by
    funext j; fin_cases j
    · simp only [Fin.zero_eta, pairAlloc_zero]
    · simp only [Fin.mk_one, pairAlloc_one]
  have hp2 : pairAlloc (P2 0) (P2 1) = P2 := by
    funext j; fin_cases j
    · simp only [Fin.zero_eta, pairAlloc_zero]
    · simp only [Fin.mk_one, pairAlloc_one]
  dsimp only [res, mmsEfxImprovedRePartition]
  split_ifs with hlt
  · refine ⟨by rwa [hp2], by rwa [hp2], hP2_min, by linarith⟩
  · push Not at hlt
    refine ⟨by rwa [hp1], by rwa [hp1], hlt, hP1_min⟩

end ImprovedRePartition

/-! ## Algorithm 1: Three-Agent Construction (Exact and `(1 - δ)`-Approximate) -/

section ThreeAgentAlgorithm

/-- Fast exhaustiveness helper for three pairwise distinct elements of `Fin 3`. -/
lemma fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Fin 3) :
    t = a ∨ t = b ∨ t = c := by
  by_contra h
  push Not at h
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
    rcases fin3_cover hij hik hjk t with rfl | rfl | rfl
    · simp
    · simp [hij.symm]
    · simp [hik.symm, hjk.symm]
  right_inv s := by
    fin_cases s <;> simp [hij.symm, hik.symm, hjk.symm]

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

/-- Helper: given a 3-allocation `P` of `M`, assign `A, B, C` to agents `(i, j, k)` using a
bijection `Fin 3 ≃ Fin 3`. -/
def assignTriple {α : Type*} (i j _k : Fin 3) (Bi Bj Bk : Set α) : Fin 3 → Set α :=
  fun t ↦ if t = i then Bi else if t = j then Bj else Bk

@[simp] lemma assignTriple_apply_i {i j k : Fin 3} (Bi Bj Bk : Set α) :
    assignTriple i j k Bi Bj Bk i = Bi := by
  simp [assignTriple]

@[simp] lemma assignTriple_apply_j {i j k : Fin 3} (hij : j ≠ i) (Bi Bj Bk : Set α) :
    assignTriple i j k Bi Bj Bk j = Bj := by
  simp [assignTriple, hij]

@[simp] lemma assignTriple_apply_k {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (Bi Bj Bk : Set α) :
    assignTriple i j k Bi Bj Bk k = Bk := by
  simp [assignTriple, hki, hkj]

lemma assignTriple_isAllocationOn {M : Set α} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {Bi Bj Bk : Set α}
    (hP : GameTheory.IsAllocationOn M (tripleAlloc Bi Bj Bk)) :
    GameTheory.IsAllocationOn M (assignTriple i j k Bi Bj Bk) := by
  let e : Fin 3 ≃ Fin 3 := perm3 hij hik hjk
  have hcomp : assignTriple i j k Bi Bj Bk = tripleAlloc Bi Bj Bk ∘ e := by
    funext t
    rcases fin3_cover hij hik hjk t with rfl | rfl | rfl
    · simp [assignTriple, e, perm3]
    · simp [assignTriple, e, perm3, hij.symm]
    · simp [assignTriple, e, perm3, hik.symm, hjk.symm]
  rw [hcomp]
  exact isAllocationOn_comp_equiv hP e

/-- First canonical non-divider agent in `Fin 3` for a divider `i`. -/
def other1 (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- Second canonical non-divider agent in `Fin 3` for a divider `i`. -/
def other2 (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

lemma other_distinct (i : Fin 3) :
    i ≠ other1 i ∧ i ≠ other2 i ∧ other1 i ≠ other2 i := by
  fin_cases i <;> decide

lemma other_cover (i t : Fin 3) (ht : t ≠ i) : t = other1 i ∨ t = other2 i := by
  fin_cases i <;> fin_cases t <;> simp_all [other1, other2]

/-- Observation B.1 (`obs:repartition-larger`), Lemma 3.5 (`lem:reallocation-is-still-EFX`),
and Lemma 3.6 (`lem:val-910-mms`) packaged for a single non-divider `l` given a 3-partition
`(A, B, C)` with `A` top-valued for `l` and `(1 - δ)`-MMS 2-partitions of `A ∪ B` and `A ∪ C`. -/
theorem nondivider_repartition_guarantees {M A B C : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    (hBA : v B ≤ v A) (hCA : v C ≤ v A)
    {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h2B : ∃ X Y : Set α, GameTheory.IsAllocationOn (A ∪ B) (pairAlloc X Y) ∧
      (1 - δ) * mmsVal (A ∪ B) 2 v ≤ min (v X) (v Y))
    (h2C : ∃ X Y : Set α, GameTheory.IsAllocationOn (A ∪ C) (pairAlloc X Y) ∧
      (1 - δ) * mmsVal (A ∪ C) 2 v ≤ min (v X) (v Y)) :
    ∃ (P1 P2 Z L : Set α),
      ((Z = B ∧ L = C) ∨ (Z = C ∧ L = B)) ∧
      GameTheory.IsAllocationOn (A ∪ Z) (pairAlloc P1 P2) ∧
      GameTheory.IsAllocationOn M (tripleAlloc P1 P2 L) ∧
      (∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied v (tripleAlloc P1 P2 L) s) ∧
      max (v B) (v C) ≤ min (v P1) (v P2) ∧
      (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v P1) (v P2) ∧
      (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 v) ≤ min (v P1) (v P2) := by
  obtain ⟨hU, hdisjAB, hdisjAC, hdisjBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
  have hAM : A ⊆ M := by simpa using hABC.subset 0
  have hBM : B ⊆ M := by simpa using hABC.subset 1
  have hCM : C ⊆ M := by simpa using hABC.subset 2
  have hABM : A ∪ B ⊆ M := Set.union_subset hAM hBM
  have hACM : A ∪ C ⊆ M := Set.union_subset hAM hCM
  have hAB_alloc : GameTheory.IsAllocationOn (A ∪ B) (pairAlloc A B) :=
    isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hdisjAB⟩
  have hAC_alloc : GameTheory.IsAllocationOn (A ∪ C) (pairAlloc A C) :=
    isAllocationOn_pairAlloc_iff.mpr ⟨rfl, hdisjAC⟩
  obtain ⟨XB, YB, hXYB, hmB⟩ := h2B
  obtain ⟨XC, YC, hXYC, hmC⟩ := h2C
  let PB := mmsEfxImprovedRePartition hM v A B XB YB hABM
  let PC := mmsEfxImprovedRePartition hM v A C XC YC hACM
  have hPB := mmsEfxImprovedRePartition_spec hM hv hnn hABM hAB_alloc hXYB
  have hPC := mmsEfxImprovedRePartition_spec hM hv hnn hACM hAC_alloc hXYC
  -- Build a common helper for whichever of `B` or `C` achieves the larger minimum.
  have h910 := max_mms2_union_ge_nine_tenths_mms3 hM hv hnn hABC hBA hCA
  have hbuild : ∀ (P1 P2 Z L : Set α),
      ((Z = B ∧ L = C) ∨ (Z = C ∧ L = B)) →
      GameTheory.IsAllocationOn (A ∪ Z) (pairAlloc P1 P2) →
      (∀ k, IsEFXSatisfied v (pairAlloc P1 P2) k) →
      max (v B) (v C) ≤ min (v P1) (v P2) →
      (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v P1) (v P2) →
      GameTheory.IsAllocationOn M (tripleAlloc P1 P2 L) ∧
      (∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied v (tripleAlloc P1 P2 L) s) ∧
      (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 v) ≤ min (v P1) (v P2) := by
    intro P1 P2 Z L hZL hPalloc hPefx hmaxBC hmaxMMS
    obtain ⟨hP12U, hP12D⟩ := isAllocationOn_pairAlloc_iff.mp hPalloc
    have hAZ_L_disj : Disjoint (A ∪ Z) L := by
      rcases hZL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Disjoint.union_left hdisjAC hdisjBC
      · exact Disjoint.union_left hdisjAB hdisjBC.symm
    have hAZ_L_union : (A ∪ Z) ∪ L = M := by
      rcases hZL with ⟨hZ, hL⟩ | ⟨hZ, hL⟩
      · rw [hZ, hL]; exact hU
      · rw [hZ, hL, Set.union_assoc, Set.union_comm C B, ← Set.union_assoc]; exact hU
    have hP1sub : P1 ⊆ A ∪ Z := hP12U ▸ Set.subset_union_left
    have hP2sub : P2 ⊆ A ∪ Z := hP12U ▸ Set.subset_union_right
    have hTalloc : GameTheory.IsAllocationOn M (tripleAlloc P1 P2 L) := by
      rw [isAllocationOn_tripleAlloc_iff]
      exact ⟨by rw [hP12U, hAZ_L_union], hP12D,
        hAZ_L_disj.mono_left hP1sub, hAZ_L_disj.mono_left hP2sub⟩
    have hvL_le : v L ≤ min (v P1) (v P2) := by
      rcases hZL with ⟨_, hL⟩ | ⟨_, hL⟩
      · rw [hL]; exact (le_max_right (v B) (v C)).trans hmaxBC
      · rw [hL]; exact (le_max_left (v B) (v C)).trans hmaxBC
    have hTefx : ∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied v (tripleAlloc P1 P2 L) s := by
      intro s hs
      rw [isEFXSatisfied_iff]
      intro k hk
      fin_cases s
      · fin_cases k
        · exact (hk rfl).elim
        · simpa using (isEFXSatisfied_iff.mp (hPefx 0)) 1 (by decide)
        · exact efxDominates_of_le hM hv hnn (hTalloc.subset 2)
            (by simpa using (min_le_left _ _).trans' hvL_le)
      · fin_cases k
        · simpa using (isEFXSatisfied_iff.mp (hPefx 1)) 0 (by decide)
        · exact (hk rfl).elim
        · exact efxDominates_of_le hM hv hnn (hTalloc.subset 2)
            (by simpa using (min_le_right _ _).trans' hvL_le)
      · exact (hs rfl).elim
    have h910' : (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 v) ≤ min (v P1) (v P2) :=
      (mul_le_mul_of_nonneg_left h910 (by linarith)).trans hmaxMMS
    exact ⟨hTalloc, hTefx, h910'⟩
  have hminB_ge : v B ≤ min (v PB.1) (v PB.2) := by
    have := hPB.2.2.1; rw [min_eq_right hBA] at this; exact this
  have hminC_ge : v C ≤ min (v PC.1) (v PC.2) := by
    have := hPC.2.2.1; rw [min_eq_right hCA] at this; exact this
  rcases le_total (min (v PC.1) (v PC.2)) (min (v PB.1) (v PB.2)) with hBC | hCB
  · have hmaxBC : max (v B) (v C) ≤ min (v PB.1) (v PB.2) :=
      max_le hminB_ge (hminC_ge.trans hBC)
    have hmaxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤
        min (v PB.1) (v PB.2) := by
      rw [mul_max_of_nonneg _ _ (by linarith)]
      exact max_le (hmB.trans hPB.2.2.2) ((hmC.trans hPC.2.2.2).trans hBC)
    obtain ⟨hTa, hTe, h9⟩ := hbuild PB.1 PB.2 B C (Or.inl ⟨rfl, rfl⟩)
      hPB.1 hPB.2.1 hmaxBC hmaxMMS
    exact ⟨PB.1, PB.2, B, C, Or.inl ⟨rfl, rfl⟩, hPB.1, hTa, hTe, hmaxBC, hmaxMMS, h9⟩
  · have hmaxBC : max (v B) (v C) ≤ min (v PC.1) (v PC.2) :=
      max_le (hminB_ge.trans hCB) hminC_ge
    have hmaxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤
        min (v PC.1) (v PC.2) := by
      rw [mul_max_of_nonneg _ _ (by linarith)]
      exact max_le ((hmB.trans hPB.2.2.2).trans hCB) (hmC.trans hPC.2.2.2)
    obtain ⟨hTa, hTe, h9⟩ := hbuild PC.1 PC.2 C B (Or.inr ⟨rfl, rfl⟩)
      hPC.1 hPC.2.1 hmaxBC hmaxMMS
    exact ⟨PC.1, PC.2, C, B, Or.inr ⟨rfl, rfl⟩, hPC.1, hTa, hTe, hmaxBC, hmaxMMS, h9⟩

/-- Unified proof of Lemma 3.4 (`lem:total-val-case-2`) for both exact (`δ = 0`) and
`(1 - δ)`-approximate MMS partitions: in Subcase 2.B, each non-divider `t` receives total value
at least `(1 - δ) * (v_t(M) - MMS_t)` across the two allocations `(X^i, Y^i)`. -/
theorem lemma_total_val_case_2_approx {M : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    {Xt Yt Ys Yd : Set α}
    (hY : GameTheory.IsAllocationOn M (tripleAlloc Yt Ys Yd))
    (hXt_ge_Yd : v Yd ≤ v Xt)
    (hYt_ge_Ys : v Ys ≤ v Yt)
    (hXt_ge_Ys : (1 - δ) * v Ys ≤ v Xt) :
    (1 - δ) * (v M - mmsVal M 3 v) ≤ v Xt + v Yt := by
  have hsum : v Yt + v Ys + v Yd = v M := by
    have hs := (hv.sum_of_isAllocationOn hY hM).symm
    simpa [Fin.sum_univ_three, add_assoc] using hs
  have hYt_nn : 0 ≤ v Yt :=
    hv.nonneg_of_isNonnegOn hnn (by simpa using hY.subset 0)
      (hM.subset (by simpa using hY.subset 0))
  have hYs_nn : 0 ≤ v Ys :=
    hv.nonneg_of_isNonnegOn hnn (by simpa using hY.subset 1)
      (hM.subset (by simpa using hY.subset 1))
  have hYd_nn : 0 ≤ v Yd :=
    hv.nonneg_of_isNonnegOn hnn (by simpa using hY.subset 2)
      (hM.subset (by simpa using hY.subset 2))
  set m := mmsVal M 3 v
  by_cases hle : v Ys ≤ m
  · have h1 : v M - m ≤ v Xt + v Yt := by linarith
    have h2 : 0 ≤ v M - m := by
      have hm_le : m ≤ v M / 3 := by
        simpa [propShare_def] using mmsVal_le_propShare hM 3 hv
      linarith
    nlinarith
  · push Not at hle
    have hYd_le : v Yd ≤ m := by
      have hbm := bundleMin_le_mmsVal hM (v := v) hY
      rw [bundleMin_tripleAlloc] at hbm
      by_contra hgt
      push Not at hgt
      have hmin_gt : m < min (v Yt) (min (v Ys) (v Yd)) :=
        lt_min (lt_of_lt_of_le hle hYt_ge_Ys) (lt_min hle hgt)
      linarith
    have hYt_ge : (1 - δ) * v Yt ≤ v Yt := by nlinarith
    nlinarith

/-- Lemma F.1 (subdivider step, exact and `(1 - δ)`-approximate):
From `max (v B) (v C) ≤ min (v P1) (v P2)` and
`(1 - δ) * max (MMS_2(A ∪ B)) (MMS_2(A ∪ C)) ≤ min (v P1) (v P2)`, the subdivider receives at
least `(1 - δ) * RMMS(v, 3)`. -/
lemma rmmsVal_le_min_of_repartition {M A B C P1 P2 : Set α} (hM : M.Finite)
    {v : Set α → ℝ} (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmaxBC : max (v B) (v C) ≤ min (v P1) (v P2))
    (hmaxMMS : (1 - δ) * max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) ≤ min (v P1) (v P2)) :
    (1 - δ) * rmmsVal M 3 v ≤ min (v P1) (v P2) := by
  have ht_feas := isResidualSelfFeasible_rmmsVal hM 3 hv hnn
  have ht_nn := rmmsVal_nonneg hM 3 hv hnn
  by_cases hC : rmmsVal M 3 v ≤ v C
  · have h1 : (1 - δ) * rmmsVal M 3 v ≤ rmmsVal M 3 v := by nlinarith
    exact h1.trans (hC.trans ((le_max_right (v B) (v C)).trans hmaxBC))
  · push Not at hC
    obtain ⟨hU, _, hdisjAC, hdisjBC⟩ := isAllocationOn_tripleAlloc_iff.mp hABC
    have hCM : C ⊆ M := by simpa using hABC.subset 2
    obtain ⟨Q, hQ, hQt⟩ := (isResidualSelfFeasible_iff.mp ht_feas) 1 (by decide) (fun _ ↦ C)
      (fun _ ↦ hCM) (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (fun _ ↦ hC)
    have hdiff : M \ ⋃ _ : Fin 1, C = A ∪ B := by
      rw [Set.iUnion_const, ← hU]
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨(hA | hB) | hC', hnC⟩
        · exact Or.inl hA
        · exact Or.inr hB
        · exact (hnC hC').elim
      · rintro (hA | hB)
        · exact ⟨Or.inl (Or.inl hA), fun hC' ↦ Set.disjoint_left.mp hdisjAC hA hC'⟩
        · exact ⟨Or.inl (Or.inr hB), fun hC' ↦ Set.disjoint_left.mp hdisjBC hB hC'⟩
    rw [hdiff] at hQ
    have hbm : rmmsVal M 3 v ≤ GameTheory.bundleMin Q v :=
      GameTheory.le_bundleMin_iff.mpr fun s ↦ hQt s
    have hABfin : (A ∪ B).Finite :=
      hM.subset (Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 1))
    have hmms_le : rmmsVal M 3 v ≤ max (mmsVal (A ∪ B) 2 v) (mmsVal (A ∪ C) 2 v) :=
      (hbm.trans (bundleMin_le_mmsVal hABfin hQ)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hmms_le (by linarith)).trans hmaxMMS

/-- Structure packaging the ex-post per-allocation fairness guarantee of Theorems 1.1 & 3.2
(including Lemma F.1's RMMS guarantee):
for a given allocation `A` of `M`, there exist three distinct agents `c` (chooser), `s`
(subdivider), `d` (divider) such that:
- `c` is EFX-satisfied and receives `≥ PROP_c`,
- `s` is EFX-satisfied and receives `≥ (1 - δ) * (9 / 10) * MMS_s` (or `(1 - δ) * MMS_s`) AND
  `≥ (1 - δ) * RMMS_s`,
- `d` is EEFX-satisfied and receives `≥ (1 - δ) * MMS_d`. -/
def ThreeAgentExPostSpec (M : Set α) (v : Fin 3 → Set α → ℝ) (δ : ℝ)
    (A : Fin 3 → Set α) : Prop :=
  ∃ c s d : Fin 3, c ≠ s ∧ c ≠ d ∧ s ≠ d ∧
    IsEFXSatisfied (v c) A c ∧ propShare M 3 (v c) ≤ v c (A c) ∧
    IsEFXSatisfied (v s) A s ∧
      min ((1 - δ) * mmsVal M 3 (v s)) ((1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v s))) ≤ v s (A s) ∧
      (1 - δ) * rmmsVal M 3 (v s) ≤ v s (A s) ∧
    IsEEFXSatisfied M (v d) (Fin 3) d (A d) ∧ (1 - δ) * mmsVal M 3 (v d) ≤ v d (A d)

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
  have hcover : ∀ i : Fin 3, i = c ∨ i = s ∨ i = d := fin3_cover hcs hcd hsd
  have hmms_nn : ∀ i, 0 ≤ mmsVal M 3 (v i) := fun i ↦ mmsVal_nonneg hM 3 (hv i) (hnn i)
  have hmms_le_prop : ∀ i, mmsVal M 3 (v i) ≤ propShare M 3 (v i) :=
    fun i ↦ mmsVal_le_propShare hM 3 (hv i)
  have hrmms_nn : ∀ i, 0 ≤ rmmsVal M 3 (v i) := fun i ↦ rmmsVal_nonneg hM 3 (hv i) (hnn i)
  have hrmms_le_mms : ∀ i, rmmsVal M 3 (v i) ≤ mmsVal M 3 (v i) :=
    fun i ↦ rmmsVal_le_mmsVal hM 3 (hv i) (hnn i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAlphaIMMX_iff]
    intro i
    rcases hcover i with rfl | rfl | rfl
    · right; exact hefx_c
    · right; exact hefx_s
    · left; exact hmms_d
  · intro i
    rcases hcover i with rfl | rfl | rfl
    · exact isEFXSatisfied_imp_isEEFXSatisfied hA hefx_c
    · exact isEFXSatisfied_imp_isEEFXSatisfied hA hefx_s
    · exact heefx_d
  · intro i
    rcases hcover i with rfl | rfl | rfl
    · have := hmms_nn i; have := hmms_le_prop i; nlinarith
    · have := hmms_nn i
      have hmin : (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v i)) ≤
          min ((1 - δ) * mmsVal M 3 (v i)) ((1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v i))) :=
        le_min (by nlinarith) le_rfl
      exact hmin.trans hmms_s
    · have := hmms_nn i; nlinarith
  · intro i
    rcases hcover i with rfl | rfl | rfl
    · have := hrmms_nn i; have := hrmms_le_mms i; have := hmms_le_prop i; nlinarith
    · exact hrmms_s
    · have := hrmms_le_mms i; nlinarith

/-- Case 1 condition for divider `i` on `Mi`: the two non-dividers can simultaneously receive
distinct top-valued bundles of `Mi` (requiring `0` two-way MMS oracle queries). -/
def alg1DividerCase1 (v : Fin 3 → Set α → ℝ) (i : Fin 3) (Mi : Fin 3 → Set α) : Prop :=
  ∃ sj sk : Fin 3, sj ≠ sk ∧
    (∀ r, v (other1 i) (Mi r) ≤ v (other1 i) (Mi sj)) ∧
    (∀ r, v (other2 i) (Mi r) ≤ v (other2 i) (Mi sk))

/-- Helper: given a divider `i : Fin 3` and a `(1 - δ)`-MMS-EFX 3-partition `M_i` of `M`, plus
`(1 - δ)`-MMS 2-partition oracles for the two non-dividers (invoked only in Case 2), Algorithm 1
(`alg:three-agent-construction`) produces two 3-allocations `X^i, Y^i` satisfying Lemma 3.2
(`lem:main-lemma`) — both exact (`δ = 0`) and approximate (`0 ≤ δ ≤ 1`). -/
theorem lemma_three_agent_main_approx {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i : Fin 3)
    {Mi : Fin 3 → Set α} (hMi_alloc : GameTheory.IsAllocationOn M Mi)
    (hMi_efx : ∀ k, IsEFXSatisfied (v i) Mi k)
    (hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i))
    (h2oracle : ¬ alg1DividerCase1 v i Mi →
      ∀ (l sA sX : Fin 3), l ≠ i → sA ≠ sX → (∀ r, v l (Mi r) ≤ v l (Mi sA)) →
        ∃ X Y : Set α, GameTheory.IsAllocationOn (Mi sA ∪ Mi sX) (pairAlloc X Y) ∧
          (1 - δ) * mmsVal (Mi sA ∪ Mi sX) 2 (v l) ≤ min (v l X) (v l Y)) :
    ∃ Xi Yi : Fin 3 → Set α,
      GameTheory.IsAllocationOn M Xi ∧
      GameTheory.IsAllocationOn M Yi ∧
      ThreeAgentExPostSpec M v δ Xi ∧
      ThreeAgentExPostSpec M v δ Yi ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (Xi i) ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i → (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (Xi t) + v t (Yi t)) := by
  let j := other1 i
  let k := other2 i
  obtain ⟨hij, hik, hjk⟩ := other_distinct i
  have hcover : ∀ t : Fin 3, t ≠ i → t = j ∨ t = k := by
    intro t ht; fin_cases i <;> fin_cases t <;> simp_all [j, k, other1, other2]
  have hMi_val : ∀ s, (1 - δ) * mmsVal M 3 (v i) ≤ v i (Mi s) :=
    fun s ↦ hMi_mms.trans (GameTheory.bundleMin_le Mi (v i) s)
  -- Helper: top-bundle value is ≥ PROP.
  have htop_prop : ∀ (l : Fin 3) (P : Fin 3 → Set α) (s : Fin 3),
      GameTheory.IsAllocationOn M P → (∀ r, v l (P r) ≤ v l (P s)) →
      propShare M 3 (v l) ≤ v l (P s) := by
    intro l P s hP hmax
    rw [propShare_def]
    have hsum : v l (P 0) + v l (P 1) + v l (P 2) = v l M := by
      have hs := ((hv l).sum_of_isAllocationOn hP hM).symm
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have h0 := hmax 0; have h1 := hmax 1; have h2 := hmax 2
    linarith
  -- Case split on whether `j` and `k` can simultaneously get distinct top-valued bundles of `Mi`.
  by_cases hcase1 : ∃ sj sk : Fin 3, sj ≠ sk ∧
      (∀ r, v j (Mi r) ≤ v j (Mi sj)) ∧ (∀ r, v k (Mi r) ≤ v k (Mi sk))
  · -- Case 1: assign `sj` to `j`, `sk` to `k`, and the remaining index `si` to `i`.
    obtain ⟨sj, sk, hsjk, hmax_j, hmax_k⟩ := hcase1
    have hex_si : ∃ si : Fin 3, si ≠ sj ∧ si ≠ sk := by
      fin_cases sj <;> fin_cases sk <;> first
        | exact (hsjk rfl).elim | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨si, hsij, hsik⟩ := hex_si
    let X : Fin 3 → Set α := assignTriple i j k (Mi si) (Mi sj) (Mi sk)
    have hMi_triple : GameTheory.IsAllocationOn M (tripleAlloc (Mi si) (Mi sj) (Mi sk)) := by
      let e : Fin 3 ≃ Fin 3 := (perm3 hsij hsik hsjk).symm
      have hcomp : tripleAlloc (Mi si) (Mi sj) (Mi sk) = Mi ∘ e := by
        funext s; fin_cases s <;> simp [e, perm3]
      rw [hcomp]
      exact isAllocationOn_comp_equiv hMi_alloc e
    have hX_alloc : GameTheory.IsAllocationOn M X :=
      assignTriple_isAllocationOn hij hik hjk hMi_triple
    have hXi : X i = Mi si := assignTriple_apply_i _ _ _
    have hXj : X j = Mi sj := assignTriple_apply_j hij.symm _ _ _
    have hXk : X k = Mi sk := assignTriple_apply_k hik.symm hjk.symm _ _ _
    have hX_efx_j : IsEFXSatisfied (v j) X j :=
      top_isEFXSatisfied hM (hv j) (hnn j) hX_alloc fun r ↦ by
        have : ∃ s, X r = Mi s := by
          fin_cases i <;> fin_cases r <;> simp [X, j, k, other1, other2]
        rcases this with ⟨s, hs⟩; rw [hs, hXj]; exact hmax_j s
    have hX_efx_k : IsEFXSatisfied (v k) X k :=
      top_isEFXSatisfied hM (hv k) (hnn k) hX_alloc fun r ↦ by
        have : ∃ s, X r = Mi s := by
          fin_cases i <;> fin_cases r <;> simp [X, j, k, other1, other2]
        rcases this with ⟨s, hs⟩; rw [hs, hXk]; exact hmax_k s
    have hX_efx_i : IsEFXSatisfied (v i) X i := by
      rw [isEFXSatisfied_iff]
      intro r hr
      have hr' : r = j ∨ r = k := hcover r hr
      rcases hr' with rfl | rfl
      · rw [hXi, hXj]; exact (isEFXSatisfied_iff.mp (hMi_efx si)) sj hsij.symm
      · rw [hXi, hXk]; exact (isEFXSatisfied_iff.mp (hMi_efx si)) sk hsik.symm
    have hprop_j : propShare M 3 (v j) ≤ v j (X j) := by
      rw [hXj]; exact htop_prop j Mi sj hMi_alloc hmax_j
    have hprop_k : propShare M 3 (v k) ≤ v k (X k) := by
      rw [hXk]; exact htop_prop k Mi sk hMi_alloc hmax_k
    have hspec : ThreeAgentExPostSpec M v δ X := by
      refine ⟨j, k, i, hjk, hij.symm, hik.symm, hX_efx_j, hprop_j, hX_efx_k, ?_, ?_,
        isEFXSatisfied_imp_isEEFXSatisfied hX_alloc hX_efx_i, by rw [hXi]; exact hMi_val si⟩
      · have hm_nn := mmsVal_nonneg hM 3 (hv k) (hnn k)
        have hm_le := mmsVal_le_propShare hM 3 (hv k)
        exact le_trans (min_le_left _ _) (by nlinarith)
      · have hr_nn := rmmsVal_nonneg hM 3 (hv k) (hnn k)
        have hr_le := (rmmsVal_le_mmsVal hM 3 (hv k) (hnn k)).trans
          (mmsVal_le_propShare hM 3 (hv k))
        nlinarith
    have htot : ∀ t : Fin 3, t ≠ i →
        (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (X t) + v t (X t) := by
      intro t ht
      have htop_t : ∀ (st : Fin 3), X t = Mi st → (∀ r, v t (Mi r) ≤ v t (Mi st)) →
          (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (X t) + v t (X t) := by
        intro st hXt hmax_t
        have hex2 : ∃ s1 s2 : Fin 3, st ≠ s1 ∧ st ≠ s2 ∧ s1 ≠ s2 := by
          fin_cases st
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨s1, s2, h01, h02, h12⟩ := hex2
        have hT : GameTheory.IsAllocationOn M (tripleAlloc (Mi st) (Mi s1) (Mi s2)) := by
          let e : Fin 3 ≃ Fin 3 := (perm3 h01 h02 h12).symm
          have hcomp : tripleAlloc (Mi st) (Mi s1) (Mi s2) = Mi ∘ e := by
            funext s; fin_cases s <;> simp [e, perm3]
          rw [hcomp]; exact isAllocationOn_comp_equiv hMi_alloc e
        have hgv := lemma_guarantee_value hM (hv t) hT (hmax_t s1) (hmax_t s2)
        have hXt_nn : 0 ≤ v t (Mi st) :=
          (hv t).nonneg_of_isNonnegOn (hnn t) (hMi_alloc.subset st) (hMi_alloc.finite hM st)
        rw [hXt]; nlinarith
      rcases hcover t ht with rfl | rfl
      · exact htop_t sj hXj hmax_j
      · exact htop_t sk hXk hmax_k
    exact ⟨X, X, hX_alloc, hX_alloc, hspec, hspec,
      by rw [hXi]; exact hMi_val si, by rw [hXi]; exact hMi_val si, htot⟩
  · -- Case 2: Both `j` and `k` share a unique top-valued bundle `A = Mi sA`.
    have hex_sA : ∃ sA sB sC : Fin 3, sA ≠ sB ∧ sA ≠ sC ∧ sB ≠ sC ∧
        v j (Mi sB) ≤ v j (Mi sA) ∧ v j (Mi sC) ≤ v j (Mi sA) ∧
        v k (Mi sB) ≤ v k (Mi sA) ∧ v k (Mi sC) ≤ v k (Mi sA) := by
      have hmax_ex : ∀ l : Fin 3, ∃ s : Fin 3, ∀ r, v l (Mi r) ≤ v l (Mi s) := fun l ↦ by
        obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
          (fun r ↦ v l (Mi r)) ⟨0, Finset.mem_univ 0⟩
        exact ⟨s, fun r ↦ hs r (Finset.mem_univ r)⟩
      obtain ⟨sj, hsj⟩ := hmax_ex j
      obtain ⟨sk, hsk⟩ := hmax_ex k
      have heq : sj = sk := by
        by_contra hne
        exact hcase1 ⟨sj, sk, hne, hsj, hsk⟩
      subst heq
      have hex2 : ∃ sB sC : Fin 3, sj ≠ sB ∧ sj ≠ sC ∧ sB ≠ sC := by
        fin_cases sj
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨sB, sC, hAB, hAC, hBC⟩ := hex2
      exact ⟨sj, sB, sC, hAB, hAC, hBC, hsj sB, hsj sC, hsk sB, hsk sC⟩
    obtain ⟨sA, sB, sC, hsAB, hsAC, hsBC, hjBA, hjCA, hkBA, hkCA⟩ := hex_sA
    let A := Mi sA; let B := Mi sB; let C := Mi sC
    have hABC : GameTheory.IsAllocationOn M (tripleAlloc A B C) := by
      let e : Fin 3 ≃ Fin 3 := (perm3 hsAB hsAC hsBC).symm
      have hcomp : tripleAlloc A B C = Mi ∘ e := by
        funext s; fin_cases s <;> simp [A, B, C, e, perm3]
      rw [hcomp]; exact isAllocationOn_comp_equiv hMi_alloc e
    have hABM : A ∪ B ⊆ M :=
      Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 1)
    have hACM : A ∪ C ⊆ M :=
      Set.union_subset (by simpa using hABC.subset 0) (by simpa using hABC.subset 2)
    -- Apply Algorithm 2 for both `j` and `k` (at most 4 two-way oracle calls for divider `i`).
    have hj_top : ∀ r, v j (Mi r) ≤ v j (Mi sA) := fun r ↦ by
      rcases fin3_cover hsAB hsAC hsBC r with rfl | rfl | rfl
      · exact le_rfl
      · exact hjBA
      · exact hjCA
    have hk_top : ∀ r, v k (Mi r) ≤ v k (Mi sA) := fun r ↦ by
      rcases fin3_cover hsAB hsAC hsBC r with rfl | rfl | rfl
      · exact le_rfl
      · exact hkBA
      · exact hkCA
    obtain ⟨Pj1, Pj2, Zj, Lj, hZLj, hPj_pair, hPj_tri, hPj_efx, hPj_maxBC, hPj_maxMMS, hPj_910⟩ :=
      nondivider_repartition_guarantees hM (hv j) (hnn j) hABC hjBA hjCA hδ0 hδ1
        (h2oracle hcase1 j sA sB hij.symm hsAB hj_top)
        (h2oracle hcase1 j sA sC hij.symm hsAC hj_top)
    obtain ⟨Pk1, Pk2, Zk, Lk, hZLk, hPk_pair, hPk_tri, hPk_efx, hPk_maxBC, hPk_maxMMS, hPk_910⟩ :=
      nondivider_repartition_guarantees hM (hv k) (hnn k) hABC hkBA hkCA hδ0 hδ1
        (h2oracle hcase1 k sA sB hik.symm hsAB hk_top)
        (h2oracle hcase1 k sA sC hik.symm hsAC hk_top)
    have hPj_rmms : (1 - δ) * rmmsVal M 3 (v j) ≤ min (v j Pj1) (v j Pj2) :=
      rmmsVal_le_min_of_repartition hM (hv j) (hnn j) hABC hδ0 hδ1 hPj_maxBC hPj_maxMMS
    have hPk_rmms : (1 - δ) * rmmsVal M 3 (v k) ≤ min (v k Pk1) (v k Pk2) :=
      rmmsVal_le_min_of_repartition hM (hv k) (hnn k) hABC hδ0 hδ1 hPk_maxBC hPk_maxMMS
    -- Helper: build a Subcase 2.A allocation given `r` gets `A`, `l` gets `Lr`, `i` gets `Zr`.
    have h2A_alloc : ∀ (r l : Fin 3) (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
        (Pr1 Pr2 Zr Lr : Set α),
        ((Zr = B ∧ Lr = C) ∨ (Zr = C ∧ Lr = B)) →
        GameTheory.IsAllocationOn M (tripleAlloc Pr1 Pr2 Lr) →
        v r B ≤ v r A → v r C ≤ v r A →
        max (v l Pr1) (v l Pr2) < v l Lr →
        let W := assignTriple i r l Zr A Lr
        GameTheory.IsAllocationOn M W ∧
        ThreeAgentExPostSpec M v δ W ∧
        (1 - δ) * mmsVal M 3 (v i) ≤ v i (W i) ∧
        v r M - mmsVal M 3 (v r) ≤ 2 * v r (W r) ∧
        v l M - mmsVal M 3 (v l) ≤ 2 * v l (W l) := by
      intro r l hir hil hrl Pr1 Pr2 Zr Lr hZLr hPr_tri hrBA hrCA hlt W
      have hAZL : GameTheory.IsAllocationOn M (tripleAlloc Zr A Lr) := by
        rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
          have hc : tripleAlloc B A C = tripleAlloc A B C ∘ e := by
            funext s; fin_cases s <;> simp [e, Equiv.swap_apply_def]
          rw [hc]; exact isAllocationOn_comp_equiv hABC e
        · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
          have hc : tripleAlloc C A B = tripleAlloc A B C ∘ e := by
            funext s; match s with
              | 0 => simp [e, Equiv.swap_apply_def]
              | 1 => simp [e]
              | 2 => simp [e, Equiv.swap_apply_def]
          rw [hc]; exact isAllocationOn_comp_equiv hABC e
      have hW_alloc : GameTheory.IsAllocationOn M W :=
        assignTriple_isAllocationOn hir hil hrl hAZL
      have hWi : W i = Zr := assignTriple_apply_i _ _ _
      have hWr : W r = A := assignTriple_apply_j hir.symm _ _ _
      have hWl : W l = Lr := assignTriple_apply_k hil.symm hrl.symm _ _ _
      have hZr_idx : ∃ sZ : Fin 3, Zr = Mi sZ ∧ sZ ≠ sA ∧
          ∃ sL : Fin 3, Lr = Mi sL ∧ sL ≠ sA ∧ sL ≠ sZ := by
        rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨sB, rfl, hsAB.symm, sC, rfl, hsAC.symm, hsBC.symm⟩
        · exact ⟨sC, rfl, hsAC.symm, sB, rfl, hsAB.symm, hsBC⟩
      obtain ⟨sZ, hZeq, hsZA, sL, hLeq, hsLA, hsLZ⟩ := hZr_idx
      have hW_efx_r : IsEFXSatisfied (v r) W r :=
        top_isEFXSatisfied hM (hv r) (hnn r) hW_alloc fun t ↦ by
          by_cases hti : t = i
          · subst hti; rw [hWi, hWr]
            rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hrBA
            · exact hrCA
          · by_cases htr : t = r
            · subst htr; exact le_rfl
            · have htl : t = l := by
                rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
                · exact (hti rfl).elim
                · exact (htr rfl).elim
                · rfl
              subst htl; rw [hWl, hWr]
              rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hrCA
              · exact hrBA
      have hW_efx_i : IsEFXSatisfied (v i) W i := by
        rw [isEFXSatisfied_iff]
        intro t ht
        by_cases htr : t = r
        · subst htr; rw [hWi, hWr, hZeq]
          exact (isEFXSatisfied_iff.mp (hMi_efx sZ)) sA hsZA.symm
        · have htl : t = l := by
            rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
            · exact (ht rfl).elim
            · exact (htr rfl).elim
            · rfl
          subst htl; rw [hWi, hWl, hZeq, hLeq]
          exact (isEFXSatisfied_iff.mp (hMi_efx sZ)) sL hsLZ
      have hprop_r : propShare M 3 (v r) ≤ v r (W r) := by
        rw [hWr]; simpa using htop_prop r (tripleAlloc A B C) 0 hABC fun s ↦ by
          fin_cases s <;> simp [hrBA, hrCA]
      have hprop_l : propShare M 3 (v l) ≤ v l (W l) := by
        rw [hWl]; simpa using htop_prop l (tripleAlloc Pr1 Pr2 Lr) 2 hPr_tri fun s ↦ by
          match s with
          | 0 => simpa using le_of_lt ((le_max_left _ _).trans_lt hlt)
          | 1 => simpa using le_of_lt ((le_max_right _ _).trans_lt hlt)
          | 2 => exact le_rfl
      have heefx_l : IsEEFXSatisfied M (v l) (Fin 3) l (W l) :=
        isEEFXSatisfied_of_exists_slot (j := 2) (isEEFXCertificate_iff.mpr ⟨hPr_tri, by simp [hWl],
          top_isEFXSatisfied hM (hv l) (hnn l) hPr_tri fun s ↦ by
            match s with
            | 0 => simpa using le_of_lt ((le_max_left _ _).trans_lt hlt)
            | 1 => simpa using le_of_lt ((le_max_right _ _).trans_lt hlt)
            | 2 => exact le_rfl⟩) l
      have hspecW : ThreeAgentExPostSpec M v δ W := by
        refine ⟨r, i, l, hir.symm, hrl, hil, hW_efx_r, hprop_r, hW_efx_i, ?_, ?_, heefx_l, ?_⟩
        · rw [hWi, hZeq]
          exact (min_le_left _ _).trans (hMi_val sZ)
        · rw [hWi, hZeq]
          have hr_le := rmmsVal_le_mmsVal hM 3 (hv i) (hnn i)
          have := hMi_val sZ
          nlinarith
        · have hm_nn := mmsVal_nonneg hM 3 (hv l) (hnn l)
          have hm_le := mmsVal_le_propShare hM 3 (hv l)
          nlinarith
      have hgv_r := lemma_guarantee_value hM (hv r) hABC hrBA hrCA
      have hPr_tri' : GameTheory.IsAllocationOn M (tripleAlloc Lr Pr1 Pr2) := by
        let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
        have hc : tripleAlloc Lr Pr1 Pr2 = tripleAlloc Pr1 Pr2 Lr ∘ e := by
          funext s; match s with
            | 0 => simp [e, Equiv.swap_apply_def]
            | 1 => simp [e]
            | 2 => simp [e, Equiv.swap_apply_def]
        rw [hc]; exact isAllocationOn_comp_equiv hPr_tri e
      have hgv_l := lemma_guarantee_value hM (hv l) hPr_tri'
        (le_of_lt ((le_max_left _ _).trans_lt hlt)) (le_of_lt ((le_max_right _ _).trans_lt hlt))
      exact ⟨hW_alloc, hspecW, by rw [hWi, hZeq]; exact hMi_val sZ,
        by rw [hWr]; linarith, by rw [hWl]; linarith⟩
    -- Check Subcase 2.A conditions!
    by_cases h2Aj : max (v k Pj1) (v k Pj2) < v k Lj
    · have hW1 := h2A_alloc j k hij hik hjk Pj1 Pj2 Zj Lj hZLj hPj_tri hjBA hjCA h2Aj
      let W1 := assignTriple i j k Zj A Lj
      by_cases h2Ak : max (v j Pk1) (v j Pk2) < v j Lk
      · have hW2 := h2A_alloc k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hkBA hkCA h2Ak
        let W2 := assignTriple i k j Zk A Lk
        refine ⟨W1, W2, hW1.1, hW2.1, hW1.2.1, hW2.2.1, hW1.2.2.1, hW2.2.2.1, fun t ht ↦ ?_⟩
        rcases hcover t ht with rfl | rfl
        · have h1 := hW1.2.2.2.1; have h2 := hW2.2.2.2.2
          have hnn1 : 0 ≤ v j (W1 j) :=
            (hv j).nonneg_of_isNonnegOn (hnn j) (hW1.1.subset j) (hW1.1.finite hM j)
          have hnn2 : 0 ≤ v j (W2 j) :=
            (hv j).nonneg_of_isNonnegOn (hnn j) (hW2.1.subset j) (hW2.1.finite hM j)
          nlinarith
        · have h1 := hW1.2.2.2.2; have h2 := hW2.2.2.2.1
          have hnn1 : 0 ≤ v k (W1 k) :=
            (hv k).nonneg_of_isNonnegOn (hnn k) (hW1.1.subset k) (hW1.1.finite hM k)
          have hnn2 : 0 ≤ v k (W2 k) :=
            (hv k).nonneg_of_isNonnegOn (hnn k) (hW2.1.subset k) (hW2.1.finite hM k)
          nlinarith
      · refine ⟨W1, W1, hW1.1, hW1.1, hW1.2.1, hW1.2.1, hW1.2.2.1, hW1.2.2.1, fun t ht ↦ ?_⟩
        rcases hcover t ht with rfl | rfl
        · have h1 := hW1.2.2.2.1
          have hnn1 : 0 ≤ v j (W1 j) :=
            (hv j).nonneg_of_isNonnegOn (hnn j) (hW1.1.subset j) (hW1.1.finite hM j)
          nlinarith
        · have h2 := hW1.2.2.2.2
          have hnn2 : 0 ≤ v k (W1 k) :=
            (hv k).nonneg_of_isNonnegOn (hnn k) (hW1.1.subset k) (hW1.1.finite hM k)
          nlinarith
    · by_cases h2Ak : max (v j Pk1) (v j Pk2) < v j Lk
      · have hW2 := h2A_alloc k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hkBA hkCA h2Ak
        let W2 := assignTriple i k j Zk A Lk
        refine ⟨W2, W2, hW2.1, hW2.1, hW2.2.1, hW2.2.1, hW2.2.2.1, hW2.2.2.1, fun t ht ↦ ?_⟩
        rcases hcover t ht with rfl | rfl
        · have h2 := hW2.2.2.2.2
          have hnn2 : 0 ≤ v j (W2 j) :=
            (hv j).nonneg_of_isNonnegOn (hnn j) (hW2.1.subset j) (hW2.1.finite hM j)
          nlinarith
        · have h1 := hW2.2.2.2.1
          have hnn1 : 0 ≤ v k (W2 k) :=
            (hv k).nonneg_of_isNonnegOn (hnn k) (hW2.1.subset k) (hW2.1.finite hM k)
          nlinarith
      · -- Subcase 2.B: neither `2.A` condition holds!
        push Not at h2Aj h2Ak
        -- Build allocation `R^r` where `r` is subdivider, `l` is chooser, `i` gets `L_r`.
        have h2B_build : ∀ (r l : Fin 3) (hir : i ≠ r) (hil : i ≠ l) (hrl : r ≠ l)
            (Pr1 Pr2 Zr Lr : Set α),
            ((Zr = B ∧ Lr = C) ∨ (Zr = C ∧ Lr = B)) →
            GameTheory.IsAllocationOn M (tripleAlloc Pr1 Pr2 Lr) →
            (∀ s : Fin 3, s ≠ 2 → IsEFXSatisfied (v r) (tripleAlloc Pr1 Pr2 Lr) s) →
            (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v r)) ≤ min (v r Pr1) (v r Pr2) →
            (1 - δ) * rmmsVal M 3 (v r) ≤ min (v r Pr1) (v r Pr2) →
            v l Lr ≤ max (v l Pr1) (v l Pr2) →
            ∃ R : Fin 3 → Set α,
              GameTheory.IsAllocationOn M R ∧
              ThreeAgentExPostSpec M v δ R ∧
              R i = Lr ∧
              (R r = Pr1 ∧ R l = Pr2 ∨ R r = Pr2 ∧ R l = Pr1) ∧
              v l (R r) ≤ v l (R l) ∧
              min (v r Pr1) (v r Pr2) ≤ v r (R r) := by
          intro r l hir hil hrl Pr1 Pr2 Zr Lr hZLr hPr_tri hPr_efx hPr_910 hPr_rmms hnot2A
          have hLr_idx : ∃ sL : Fin 3, Lr = Mi sL := by
            rcases hZLr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨sC, rfl⟩
            · exact ⟨sB, rfl⟩
          obtain ⟨sL, hLeq⟩ := hLr_idx
          -- Chooser `l` picks her favorite of `(Pr1, Pr2)`.
          have hchoose : ∃ Bc Bs : Set α,
              ((Bs = Pr1 ∧ Bc = Pr2) ∨ (Bs = Pr2 ∧ Bc = Pr1)) ∧
              v l Bs ≤ v l Bc ∧
              v l Lr ≤ v l Bc ∧
              GameTheory.IsAllocationOn M (tripleAlloc Lr Bs Bc) ∧
              IsEFXSatisfied (v r) (tripleAlloc Lr Bs Bc) 1 := by
            rcases le_total (v l Pr1) (v l Pr2) with hle | hle
            · refine ⟨Pr2, Pr1, Or.inl ⟨rfl, rfl⟩, hle, by rwa [max_eq_right hle] at hnot2A, ?_, ?_⟩
              · let e : Fin 3 ≃ Fin 3 := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
                have hc : tripleAlloc Lr Pr1 Pr2 = tripleAlloc Pr1 Pr2 Lr ∘ e := by
                  funext s; match s with
                    | 0 => simp [e, Equiv.swap_apply_def]
                    | 1 => simp [e]
                    | 2 => simp [e, Equiv.swap_apply_def]
                rw [hc]; exact isAllocationOn_comp_equiv hPr_tri e
              · rw [isEFXSatisfied_iff]; intro s hs
                match s with
                | 0 => simpa using (isEFXSatisfied_iff.mp (hPr_efx 0 (by decide))) 2 (by decide)
                | 1 => exact (hs rfl).elim
                | 2 => simpa using (isEFXSatisfied_iff.mp (hPr_efx 0 (by decide))) 1 (by decide)
            · refine ⟨Pr1, Pr2, Or.inr ⟨rfl, rfl⟩, hle, by rwa [max_eq_left hle] at hnot2A, ?_, ?_⟩
              · let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
                have hc : tripleAlloc Lr Pr2 Pr1 = tripleAlloc Pr1 Pr2 Lr ∘ e := by
                  funext s; match s with
                    | 0 => simp [e]
                    | 1 => simp [e, Equiv.swap_apply_def]
                    | 2 => simp [e]
                rw [hc]; exact isAllocationOn_comp_equiv hPr_tri e
              · rw [isEFXSatisfied_iff]; intro s hs
                match s with
                | 0 => simpa using (isEFXSatisfied_iff.mp (hPr_efx 1 (by decide))) 2 (by decide)
                | 1 => exact (hs rfl).elim
                | 2 => simpa using (isEFXSatisfied_iff.mp (hPr_efx 1 (by decide))) 0 (by decide)
          obtain ⟨Bc, Bs, hcases, hle_l, hL_le_l, htri_R, hefx_r_tri⟩ := hchoose
          let R : Fin 3 → Set α := assignTriple i r l Lr Bs Bc
          have hR_alloc : GameTheory.IsAllocationOn M R :=
            assignTriple_isAllocationOn hir hil hrl htri_R
          have hRi : R i = Lr := assignTriple_apply_i _ _ _
          have hRr : R r = Bs := assignTriple_apply_j hir.symm _ _ _
          have hRl : R l = Bc := assignTriple_apply_k hil.symm hrl.symm _ _ _
          have hR_efx_l : IsEFXSatisfied (v l) R l :=
            top_isEFXSatisfied hM (hv l) (hnn l) hR_alloc fun t ↦ by
              by_cases hti : t = i
              · subst hti; rw [hRi, hRl]; exact hL_le_l
              · by_cases htr : t = r
                · subst htr; rw [hRr, hRl]; exact hle_l
                · have htl : t = l := by
                    rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
                    · exact (hti rfl).elim
                    · exact (htr rfl).elim
                    · rfl
                  subst htl; exact le_rfl
          have hR_efx_r : IsEFXSatisfied (v r) R r := by
            rw [isEFXSatisfied_iff]; intro t ht
            by_cases hti : t = i
            · subst hti; rw [hRi, hRr]
              simpa using (isEFXSatisfied_iff.mp hefx_r_tri) 0 (by decide)
            · have htl : t = l := by
                rcases fin3_cover hir hil hrl t with rfl | rfl | rfl
                · exact (hti rfl).elim
                · exact (ht rfl).elim
                · rfl
              subst htl; rw [hRr, hRl]
              simpa using (isEFXSatisfied_iff.mp hefx_r_tri) 2 (by decide)
          have hprop_l : propShare M 3 (v l) ≤ v l (R l) := by
            rw [hRl]; simpa using htop_prop l (tripleAlloc Lr Bs Bc) 2 htri_R fun s ↦ by
              fin_cases s <;> simp [hL_le_l, hle_l]
          have heefx_i : IsEEFXSatisfied M (v i) (Fin 3) i (R i) :=
            isEEFXSatisfied_of_exists_slot (j := sL)
              (isEEFXCertificate_iff.mpr ⟨hMi_alloc, by rw [hRi, hLeq], hMi_efx sL⟩) i
          have hmin_r : min (v r Pr1) (v r Pr2) ≤ v r (R r) := by
            rw [hRr]
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact min_le_left _ _
            · exact min_le_right _ _
          have hspecR : ThreeAgentExPostSpec M v δ R :=
            ⟨l, r, i, hrl.symm, hil.symm, hir.symm, hR_efx_l, hprop_l, hR_efx_r,
              (min_le_right _ _).trans (hPr_910.trans hmin_r), hPr_rmms.trans hmin_r, heefx_i,
              by rw [hRi, hLeq]; exact hMi_val sL⟩
          exact ⟨R, hR_alloc, hspecR, hRi, by rw [hRr, hRl]; exact hcases,
            by rw [hRr, hRl]; exact hle_l, hmin_r⟩
        obtain ⟨Rj, hRj_alloc, hRj_spec, hRji, hRj_cases, hRj_le, hRj_min⟩ :=
          h2B_build j k hij hik hjk Pj1 Pj2 Zj Lj hZLj hPj_tri hPj_efx hPj_910 hPj_rmms h2Aj
        obtain ⟨Rk, hRk_alloc, hRk_spec, hRki, hRk_cases, hRk_le, hRk_min⟩ :=
          h2B_build k j hik hij hjk.symm Pk1 Pk2 Zk Lk hZLk hPk_tri hPk_efx hPk_910 hPk_rmms h2Ak
        have hRji_mms : (1 - δ) * mmsVal M 3 (v i) ≤ v i (Rj i) := by
          rw [hRji]; rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hMi_val sC
          · exact hMi_val sB
        have hRki_mms : (1 - δ) * mmsVal M 3 (v i) ≤ v i (Rk i) := by
          rw [hRki]; rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hMi_val sC
          · exact hMi_val sB
        -- Apply Lemma 3.4 (`lemma_total_val_case_2_approx`) to both `j` and `k`!
        have htot_j : (1 - δ) * (v j M - mmsVal M 3 (v j)) ≤ v j (Rj j) + v j (Rk j) := by
          have hRk_tri : GameTheory.IsAllocationOn M (tripleAlloc (Rk j) (Rk k) (Rk i)) := by
            let e : Fin 3 ≃ Fin 3 := (perm3 hjk hij.symm hik.symm).symm
            have hc : tripleAlloc (Rk j) (Rk k) (Rk i) = Rk ∘ e := by
              funext s; match s with
                | 0 => simp [e, perm3, j]
                | 1 => simp [e, perm3, k]
                | 2 => simp [e, perm3]
            rw [hc]; exact isAllocationOn_comp_equiv hRk_alloc e
          have hRki_le : v j (Rk i) ≤ v j (Rj j) := by
            have h1 : v j Lk ≤ max (v j B) (v j C) := by
              rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact le_max_right _ _
              · exact le_max_left _ _
            rw [hRki]; exact h1.trans (hPj_maxBC.trans hRj_min)
          have hRkk_le : (1 - δ) * v j (Rk k) ≤ v j (Rj j) := by
            have hpair_Rk : GameTheory.IsAllocationOn (A ∪ Zk) (pairAlloc (Rk k) (Rk j)) := by
              rcases hRk_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact hPk_pair
              · rw [h1, h2]
                obtain ⟨hu, hd⟩ := isAllocationOn_pairAlloc_iff.mp hPk_pair
                exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hu, hd.symm⟩
            have hAZk_fin : (A ∪ Zk).Finite := by
              rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hM.subset hABM
              · exact hM.subset hACM
            have hbm : v j (Rk k) ≤ mmsVal (A ∪ Zk) 2 (v j) := by
              have h := bundleMin_le_mmsVal hAZk_fin (v := v j) hpair_Rk
              rw [bundleMin_pairAlloc, min_eq_left hRk_le] at h
              exact h
            have hle_max : mmsVal (A ∪ Zk) 2 (v j) ≤
                max (mmsVal (A ∪ B) 2 (v j)) (mmsVal (A ∪ C) 2 (v j)) := by
              rcases hZLk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact le_max_left _ _
              · exact le_max_right _ _
            have h1 := mul_le_mul_of_nonneg_left (hbm.trans hle_max) (by linarith : 0 ≤ 1 - δ)
            exact h1.trans (hPj_maxMMS.trans hRj_min)
          exact lemma_total_val_case_2_approx hM (hv j) (hnn j) hδ0 hδ1 hRk_tri
            hRki_le hRk_le hRkk_le
        have htot_k : (1 - δ) * (v k M - mmsVal M 3 (v k)) ≤ v k (Rj k) + v k (Rk k) := by
          have hRj_tri : GameTheory.IsAllocationOn M (tripleAlloc (Rj k) (Rj j) (Rj i)) := by
            let e : Fin 3 ≃ Fin 3 := (perm3 hjk.symm hik.symm hij.symm).symm
            have hc : tripleAlloc (Rj k) (Rj j) (Rj i) = Rj ∘ e := by
              funext s; match s with
                | 0 => simp [e, perm3, k]
                | 1 => simp [e, perm3, j]
                | 2 => simp [e, perm3]
            rw [hc]; exact isAllocationOn_comp_equiv hRj_alloc e
          have hRji_le : v k (Rj i) ≤ v k (Rk k) := by
            have h1 : v k Lj ≤ max (v k B) (v k C) := by
              rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact le_max_right _ _
              · exact le_max_left _ _
            rw [hRji]; exact h1.trans (hPk_maxBC.trans hRk_min)
          have hRjj_le : (1 - δ) * v k (Rj j) ≤ v k (Rk k) := by
            have hpair_Rj : GameTheory.IsAllocationOn (A ∪ Zj) (pairAlloc (Rj j) (Rj k)) := by
              rcases hRj_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact hPj_pair
              · rw [h1, h2]
                obtain ⟨hu, hd⟩ := isAllocationOn_pairAlloc_iff.mp hPj_pair
                exact isAllocationOn_pairAlloc_iff.mpr ⟨by rw [Set.union_comm]; exact hu, hd.symm⟩
            have hAZj_fin : (A ∪ Zj).Finite := by
              rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hM.subset hABM
              · exact hM.subset hACM
            have hbm : v k (Rj j) ≤ mmsVal (A ∪ Zj) 2 (v k) := by
              have h := bundleMin_le_mmsVal hAZj_fin (v := v k) hpair_Rj
              rw [bundleMin_pairAlloc, min_eq_left hRj_le] at h
              exact h
            have hle_max : mmsVal (A ∪ Zj) 2 (v k) ≤
                max (mmsVal (A ∪ B) 2 (v k)) (mmsVal (A ∪ C) 2 (v k)) := by
              rcases hZLj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact le_max_left _ _
              · exact le_max_right _ _
            have h1 := mul_le_mul_of_nonneg_left (hbm.trans hle_max) (by linarith : 0 ≤ 1 - δ)
            exact h1.trans (hPk_maxMMS.trans hRk_min)
          have hres := lemma_total_val_case_2_approx hM (hv k) (hnn k) hδ0 hδ1 hRj_tri
            hRji_le hRj_le hRjj_le
          linarith
        refine ⟨Rj, Rk, hRj_alloc, hRk_alloc, hRj_spec, hRk_spec, hRji_mms, hRki_mms, fun t ht ↦ ?_⟩
        rcases hcover t ht with rfl | rfl
        · exact htot_j
        · exact htot_k

/-- Lemma 3.2 (`lem:main-lemma`): Exact (`δ = 0`) version of the per-divider construction. -/
theorem lemma_three_agent_main {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) (i : Fin 3) :
    ∃ Xi Yi : Fin 3 → Set α,
      GameTheory.IsAllocationOn M Xi ∧
      GameTheory.IsAllocationOn M Yi ∧
      ThreeAgentExPostSpec M v 0 Xi ∧
      ThreeAgentExPostSpec M v 0 Yi ∧
      mmsVal M 3 (v i) ≤ v i (Xi i) ∧
      mmsVal M 3 (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i → v t M - mmsVal M 3 (v t) ≤ v t (Xi t) + v t (Yi t)) := by
  obtain ⟨B, hB, hBeq⟩ := exists_mms_partition hM 3 (v i)
  have hBmms : ∀ j, mmsVal M 3 (v i) ≤ v i (B j) := fun j ↦ by
    rw [hBeq]; exact GameTheory.bundleMin_le B (v i) j
  obtain ⟨hMi_alloc, hMi_mms_all, hMi_efx⟩ :=
    isMMSEFXPartition_iff.mp (corollary_poly_mms hM (hv i) (hnn i) hB hBmms)
  have hMi_mms :
      (1 - (0 : ℝ)) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin (realloc hM (v i) B) (v i) :=
    GameTheory.le_bundleMin_iff.mpr hMi_mms_all
  have h2oracle : ∀ (l sA sX : Fin 3), l ≠ i → sA ≠ sX →
      (∀ r, v l (realloc hM (v i) B r) ≤ v l (realloc hM (v i) B sA)) →
      ∃ X Y : Set α, GameTheory.IsAllocationOn
        (realloc hM (v i) B sA ∪ realloc hM (v i) B sX) (pairAlloc X Y) ∧
        (1 - (0 : ℝ)) * mmsVal (realloc hM (v i) B sA ∪ realloc hM (v i) B sX) 2 (v l) ≤
          min (v l X) (v l Y) := by
    intro l sA sX _ _ _
    have hSM : realloc hM (v i) B sA ∪ realloc hM (v i) B sX ⊆ M :=
      Set.union_subset (hMi_alloc.subset sA) (hMi_alloc.subset sX)
    obtain ⟨Q, hQ, hQm⟩ := exists_mms_partition (hM.subset hSM) 2 (v l)
    refine ⟨Q 0, Q 1, ?_, ?_⟩
    · have hp : pairAlloc (Q 0) (Q 1) = Q := by funext s; fin_cases s <;> simp
      rwa [hp]
    · simp only [sub_zero, one_mul, hQm]
      exact le_min (GameTheory.bundleMin_le Q (v l) 0) (GameTheory.bundleMin_le Q (v l) 1)
  obtain ⟨Xi, Yi, hXi, hYi, hSX, hSY, hviX, hviY, htot⟩ :=
    lemma_three_agent_main_approx hM hv hnn (δ := 0) le_rfl (by norm_num) i
      hMi_alloc hMi_efx hMi_mms (fun _ ↦ h2oracle)
  exact ⟨Xi, Yi, hXi, hYi, hSX, hSY, by simpa using hviX, by simpa using hviY,
    fun t ht ↦ by simpa using htot t ht⟩

/-- Unified assembly of the 6-allocation uniform lottery from per-divider `(X^i, Y^i)` pairs,
proving both Theorem 1.1 (`δ = 0`) and Theorem 3.2 (`δ > 0`), including Lemma F.1 (`RMMS`). -/
theorem assemble_six_allocation_lottery {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hpair : ∀ i : Fin 3, ∃ Xi Yi : Fin 3 → Set α,
      GameTheory.IsAllocationOn M Xi ∧
      GameTheory.IsAllocationOn M Yi ∧
      ThreeAgentExPostSpec M v δ Xi ∧
      ThreeAgentExPostSpec M v δ Yi ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (Xi i) ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i → (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (Xi t) + v t (Yi t))) :
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧
      IsExAnteAlphaProp μ v (1 - δ) ∧
      (∀ t, ThreeAgentExPostSpec M v δ (μ.alloc t)) ∧
      (∀ t, IsAlphaIMMX M 3 v (μ.alloc t) (1 - δ)) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t i, (1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v i)) ≤ v i (μ.alloc t i)) ∧
      (∀ t i, (1 - δ) * rmmsVal M 3 (v i) ≤ v i (μ.alloc t i)) := by
  obtain ⟨X0, Y0, hX0, hY0, hSX0, hSY0, hv0X, hv0Y, htot0⟩ := hpair 0
  obtain ⟨X1, Y1, hX1, hY1, hSX1, hSY1, hv1X, hv1Y, htot1⟩ := hpair 1
  obtain ⟨X2, Y2, hX2, hY2, hSX2, hSY2, hv2X, hv2Y, htot2⟩ := hpair 2
  let allocs' : Fin 6 → (Fin 3 → Set α) := ![X0, Y0, X1, Y1, X2, Y2]
  have hallocs : ∀ t : Fin 6, GameTheory.IsAllocationOn M (allocs' t) := fun t ↦ by
    fin_cases t <;> assumption
  let μ := uniformLottery (k := 6) allocs' hallocs
  have hprop : IsExAnteAlphaProp μ v (1 - δ) := by
    rw [isExAnteAlphaProp_iff]; intro i
    rw [propShare_def, uniformLottery_expectedVal, Fin.sum_univ_six]
    dsimp only [allocs', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases i
    · simp only [Fin.zero_eta]; have := htot1 0 (by decide); have := htot2 0 (by decide); linarith
    · simp only [Fin.mk_one]; have := htot0 1 (by decide); have := htot2 1 (by decide); linarith
    · simp only [Fin.reduceFinMk]
      have := htot0 2 (by decide); have := htot1 2 (by decide); linarith
  have hspec : ∀ t, ThreeAgentExPostSpec M v δ (μ.alloc t) := by
    rw [uniformLottery_forall_alloc]; intro t; fin_cases t <;> assumption
  have himp := fun t ↦ threeAgentExPostSpec_implies_eimmx hM hv hnn hδ0 hδ1 (μ.isAlloc t) (hspec t)
  exact ⟨μ, by simp [μ], hprop, hspec, fun t ↦ (himp t).1, fun t i ↦ (himp t).2.1 i,
    fun t i ↦ (himp t).2.2.1 i, fun t i ↦ (himp t).2.2.2 i⟩

/-- Theorem 1.1 (`thm:three-agents-main`) and Lemma F.1:
For `n = 3` agents with additive nonnegative valuations over finite `M`, there exists a uniform
randomized allocation `μ` supported on 6 allocations that is ex-ante proportional and ex-post
`ThreeAgentExPostSpec` (hence `IMMX`, `EEFX`, `9/10`-MMS, and `RMMS`). -/
theorem theorem_three_agents_main {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) :
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧ IsExAnteProp μ v ∧
      (∀ t, ThreeAgentExPostSpec M v 0 (μ.alloc t)) ∧
      (∀ t, IsIMMX M 3 v (μ.alloc t)) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10)) ∧
      (∀ t, IsRMMS M v (μ.alloc t)) := by
  have hpair : ∀ i : Fin 3, ∃ Xi Yi : Fin 3 → Set α,
      GameTheory.IsAllocationOn M Xi ∧ GameTheory.IsAllocationOn M Yi ∧
      ThreeAgentExPostSpec M v 0 Xi ∧ ThreeAgentExPostSpec M v 0 Yi ∧
      (1 - (0 : ℝ)) * mmsVal M 3 (v i) ≤ v i (Xi i) ∧
      (1 - (0 : ℝ)) * mmsVal M 3 (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i →
        (1 - (0 : ℝ)) * (v t M - mmsVal M 3 (v t)) ≤ v t (Xi t) + v t (Yi t)) := by
    intro i
    obtain ⟨Xi, Yi, hX, hY, hSX, hSY, hvX, hvY, htot⟩ := lemma_three_agent_main hM hv hnn i
    exact ⟨Xi, Yi, hX, hY, hSX, hSY, by simpa using hvX, by simpa using hvY,
      fun t ht ↦ by simpa using htot t ht⟩
  obtain ⟨μ, hsup, hprop, hspec, himmx, heefx, h910, hrmms⟩ :=
    assemble_six_allocation_lottery hM hv hnn (δ := 0) le_rfl (by norm_num) hpair
  refine ⟨μ, hsup, ?_, hspec, ?_, heefx, ?_, ?_⟩
  · rw [isExAnteProp_iff]; intro i; simpa using (isExAnteAlphaProp_iff.mp hprop) i
  · intro t; rw [isIMMX_iff]; intro i; simpa using (isAlphaIMMX_iff.mp (himmx t)) i
  · intro t; rw [isAlphaMMS_iff]; intro i; simpa using h910 t i
  · intro t; rw [isRMMS_iff]; intro i; simpa using hrmms t i

/-- Exact 2-way MMS oracle query list needed by Algorithm 1 for divider `i` given `Mi`:
empty (`0` queries) in Case 1, and the `4` pair-union queries `(l, Mi sA ∪ Mi sX)` for the
unique shared top bundle `sA` in Case 2. -/
noncomputable def alg1DividerQueries2 (v : Fin 3 → Set α → ℝ) (i : Fin 3)
    (Mi : Fin 3 → Set α) : List (Fin 3 × Set α) :=
  open scoped Classical in
  if alg1DividerCase1 v i Mi then []
  else
    let sA := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun r ↦ v (other1 i) (Mi r)) ⟨0, Finset.mem_univ 0⟩)
    [(other1 i, Mi sA ∪ Mi (other1 sA)), (other1 i, Mi sA ∪ Mi (other2 sA)),
     (other2 i, Mi sA ∪ Mi (other1 sA)), (other2 i, Mi sA ∪ Mi (other2 sA))]

/-- Combined Stage 2 list of 2-way MMS oracle queries across all 3 dividers given `P3`. -/
noncomputable def alg1Stage2Queries {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (P3 : Fin 3 → Fin 3 → Set α) : List (Fin 3 × Set α) :=
  alg1DividerQueries2 v 0 (realloc hM (v 0) (P3 0)) ++
  alg1DividerQueries2 v 1 (realloc hM (v 1) (P3 1)) ++
  alg1DividerQueries2 v 2 (realloc hM (v 2) (P3 2))

/-- Stage 2 makes at most `12` two-way MMS oracle queries (`3 + 12 = 15` total with `P3`). -/
lemma alg1Stage2Queries_length_le {M : Set α} (hM : M.Finite) (v : Fin 3 → Set α → ℝ)
    (P3 : Fin 3 → Fin 3 → Set α) :
    (alg1Stage2Queries hM v P3).length ≤ 12 := by
  have hlen : ∀ i Mi, (alg1DividerQueries2 v i Mi).length ≤ 4 := fun i Mi ↦ by
    unfold alg1DividerQueries2; split_ifs <;> simp
  simp only [alg1Stage2Queries, List.length_append]
  have h0 := hlen 0 (realloc hM (v 0) (P3 0))
  have h1 := hlen 1 (realloc hM (v 1) (P3 1))
  have h2 := hlen 2 (realloc hM (v 2) (P3 2))
  omega

/-- Lemma 3.1 (`lem:poly-time-3`):
Given ONLY the `3` three-way MMS partitions `P3` (one per agent) and 2-way MMS answers `ans2`
restricted strictly to the `≤ 12` queries in `alg1Stage2Queries hM v P3` (`≤ 15` oracle calls
in total), Algorithm 1 constructs the 6-allocation distribution `μ` of Theorem 1.1 without any
further oracle access. -/
theorem lemma_poly_time_3 {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i))
    (P3 : Fin 3 → Fin 3 → Set α)
    (hP3_alloc : ∀ i, GameTheory.IsAllocationOn M (P3 i))
    (hP3_mms : ∀ i, mmsVal M 3 (v i) ≤ GameTheory.bundleMin (P3 i) (v i))
    (ans2 : ∀ q ∈ alg1Stage2Queries hM v P3,
      {Q : Set α × Set α // GameTheory.IsAllocationOn q.2 (pairAlloc Q.1 Q.2) ∧
        mmsVal q.2 2 (v q.1) ≤ min (v q.1 Q.1) (v q.1 Q.2)}) :
    3 + (alg1Stage2Queries hM v P3).length ≤ 15 ∧
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧ IsExAnteProp μ v ∧
      (∀ t, ThreeAgentExPostSpec M v 0 (μ.alloc t)) ∧
      (∀ t, IsIMMX M 3 v (μ.alloc t)) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10)) ∧
      (∀ t, IsRMMS M v (μ.alloc t)) := by
  let Mi : Fin 3 → Fin 3 → Set α := fun i ↦ realloc hM (v i) (P3 i)
  have hpair : ∀ i : Fin 3, ∃ Xi Yi : Fin 3 → Set α,
      GameTheory.IsAllocationOn M Xi ∧ GameTheory.IsAllocationOn M Yi ∧
      ThreeAgentExPostSpec M v 0 Xi ∧ ThreeAgentExPostSpec M v 0 Yi ∧
      (1 - (0 : ℝ)) * mmsVal M 3 (v i) ≤ v i (Xi i) ∧
      (1 - (0 : ℝ)) * mmsVal M 3 (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i →
        (1 - (0 : ℝ)) * (v t M - mmsVal M 3 (v t)) ≤ v t (Xi t) + v t (Yi t)) := by
    intro i
    have h2 : ¬ alg1DividerCase1 v i (Mi i) →
        ∀ (l s0 sX : Fin 3), l ≠ i → s0 ≠ sX → (∀ r, v l (Mi i r) ≤ v l (Mi i s0)) →
          ∃ X Y : Set α, GameTheory.IsAllocationOn (Mi i s0 ∪ Mi i sX) (pairAlloc X Y) ∧
            (1 - (0 : ℝ)) * mmsVal (Mi i s0 ∪ Mi i sX) 2 (v l) ≤ min (v l X) (v l Y) := by
      intro hnot1 l s0 sX hl hs hs0
      have hmem_i : (l, Mi i s0 ∪ Mi i sX) ∈ alg1DividerQueries2 v i (Mi i) := by
        unfold alg1DividerQueries2; simp only [hnot1, ↓reduceIte]
        set sA := Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin 3))
          (fun r ↦ v (other1 i) (Mi i r)) ⟨0, Finset.mem_univ 0⟩)
        have hsA : ∀ r, v (other1 i) (Mi i r) ≤ v (other1 i) (Mi i sA) := fun r ↦
          (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin 3))
            (fun r ↦ v (other1 i) (Mi i r)) ⟨0, Finset.mem_univ 0⟩)).2 r (Finset.mem_univ r)
        obtain ⟨sK, _, hsK⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
          (fun r ↦ v (other2 i) (Mi i r)) ⟨0, Finset.mem_univ 0⟩
        have hsK' : ∀ r, v (other2 i) (Mi i r) ≤ v (other2 i) (Mi i sK) :=
          fun r ↦ hsK r (Finset.mem_univ r)
        have hsAK : sA = sK := by
          by_contra hne; exact hnot1 ⟨sA, sK, hne, hsA, hsK'⟩
        have hsA_k : ∀ r, v (other2 i) (Mi i r) ≤ v (other2 i) (Mi i sA) := hsAK ▸ hsK'
        have hs0_eq : s0 = sA := by
          by_contra hne
          rcases other_cover i l hl with rfl | rfl
          · exact hnot1 ⟨s0, sA, hne, hs0, hsA_k⟩
          · exact hnot1 ⟨sA, s0, Ne.symm hne, hsA, hs0⟩
        subst hs0_eq
        rcases other_cover i l hl with rfl | rfl <;>
          rcases other_cover sA sX hs.symm with rfl | rfl <;> simp
      have hmem : (l, Mi i s0 ∪ Mi i sX) ∈ alg1Stage2Queries hM v P3 := by
        simp only [alg1Stage2Queries, List.mem_append]
        fin_cases i
        · exact Or.inl (Or.inl hmem_i)
        · exact Or.inl (Or.inr hmem_i)
        · exact Or.inr hmem_i
      let res := ans2 (l, Mi i s0 ∪ Mi i sX) hmem
      exact ⟨res.1.1, res.1.2, res.2.1, by simpa using res.2.2⟩
    exact lemma_three_agent_main_approx hM hv hnn (δ := 0) le_rfl (by norm_num) i
      (realloc_isAllocationOn hM (v i) (hP3_alloc i))
      (realloc_isEFXSatisfied hM (hv i) (hnn i) (hP3_alloc i))
      (by simp only [sub_zero, one_mul]
          exact (hP3_mms i).trans (realloc_bundleMin_ge hM (hv i) (hnn i) (hP3_alloc i))) h2
  obtain ⟨μ, hsup, hprop, hspec, himmx, heefx, h910, hrmms⟩ :=
    assemble_six_allocation_lottery hM hv hnn (δ := 0) le_rfl (by norm_num) hpair
  refine ⟨by have := alg1Stage2Queries_length_le hM v P3; omega, μ, hsup, ?_, hspec, ?_, heefx,
    ?_, ?_⟩
  · rw [isExAnteProp_iff]; intro i; simpa using (isExAnteAlphaProp_iff.mp hprop) i
  · intro t; rw [isIMMX_iff]; intro i; simpa using (isAlphaIMMX_iff.mp (himmx t)) i
  · intro t; rw [isAlphaMMS_iff]; intro i; simpa using h910 t i
  · intro t; rw [isRMMS_iff]; intro i; simpa using hrmms t i

/-- Theorem 3.1 (`lem:verification`):
For any `ε > 0` and any 6-allocation distribution `μ` produced by Theorem 1.1, each agent `i`
can compute (via the 3-agent MMS FPTAS from `FPTAS.lean`) a value `m_hat` with
`(1 - ε) * MMS_i ≤ m_hat ≤ MMS_i` such that:
1. `μ` is ex-ante proportional (verifiable directly over its 6 supporting allocations),
2. for every realization `t`, `i` has an explicit EEFX certificate, and
3. ex-post, either `v_i(μ.alloc t i) ≥ (1 - ε) * m_hat` (in fact `≥ m_hat`), or `i` is
   EFX-satisfied and `v_i(μ.alloc t i) ≥ (9 / 10 - ε) * m_hat` (in fact `≥ (9 / 10) * m_hat`). -/
theorem theorem_verification {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ : RandomizedAllocation M 3) (mHat : Fin 3 → ℝ),
      μ.supportSize = 6 ∧
      IsExAnteProp μ v ∧
      (∀ i, (1 - ε) * mmsVal M 3 (v i) ≤ mHat i ∧ mHat i ≤ mmsVal M 3 (v i)) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t i, (1 - ε) * mHat i ≤ v i (μ.alloc t i) ∨
        (IsEFXSatisfied (v i) (μ.alloc t) i ∧ (9 / 10 - ε) * mHat i ≤ v i (μ.alloc t i))) := by
  obtain ⟨μ, hsup, hprop, _, himmx, heefx, h910, _⟩ := theorem_three_agents_main hM hv hnn
  have hex_hat : ∀ i : Fin 3, ∃ m : ℝ,
      0 ≤ m ∧ (1 - ε) * mmsVal M 3 (v i) ≤ m ∧ m ≤ mmsVal M 3 (v i) := fun i ↦ by
    obtain ⟨A, hA, hbm⟩ := exists_fptas_mms3 hM (hv i) (hnn i) hε
    have hnn_bm : 0 ≤ GameTheory.bundleMin A (v i) := GameTheory.le_bundleMin_iff.mpr fun j ↦
      (hv i).nonneg_of_isNonnegOn (hnn i) (hA.subset j) (hA.finite hM j)
    exact ⟨GameTheory.bundleMin A (v i), hnn_bm, GameTheory.le_bundleMin_iff.mpr hbm,
      bundleMin_le_mmsVal hM hA⟩
  choose mHat hmHat using hex_hat
  refine ⟨μ, mHat, hsup, hprop, fun i ↦ ⟨(hmHat i).2.1, (hmHat i).2.2⟩, heefx, fun t i ↦ ?_⟩
  have hm_nn := (hmHat i).1; have h1 := (hmHat i).2.2
  rcases (isIMMX_iff.mp (himmx t)) i with hmms | hefx
  · left; nlinarith
  · right; have h9 := (isAlphaMMS_iff.mp (h910 t)) i; exact ⟨hefx, by nlinarith⟩

/-- Theorem 3.2 (`thm:bobw-poly-approx`), Remark 3.1 (`remark1`), and Appendix F.1 note:
Unconditional FPTAS for `n = 3` additive agents. For any `ε > 0`, instantiating Algorithm 1
with the 3-agent and 2-agent MMS FPTAS from `FPTAS.lean` at `δ = min ε (1 / 10)` yields a
6-allocation distribution `μ` that is:
1. ex-ante `(1 - ε)`-proportional,
2. in every realized allocation:
   - one agent is EFX-satisfied and receives `≥ PROP`,
   - one agent is EFX-satisfied and receives `≥ max((9 / 10 - ε) * MMS, (1 - ε) * RMMS)`,
   - one agent is EEFX-satisfied and receives `≥ (1 - ε) * MMS`,
3. hence every realized allocation is `(1 - ε)`-IMMX, EEFX, `(9 / 10 - ε)`-MMS, and
   `(1 - ε)`-RMMS. -/
theorem theorem_three_agents_fptas_approx {M : Set α} (hM : M.Finite)
    {v : Fin 3 → Set α → ℝ} (hv : ∀ i, GameTheory.IsAdditiveOn M (v i))
    (hnn : ∀ i, GameTheory.IsNonnegOn M (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedAllocation M 3,
      μ.supportSize = 6 ∧
      IsExAnteAlphaProp μ v (1 - ε) ∧
      (∀ t, ∃ c s d : Fin 3, c ≠ s ∧ c ≠ d ∧ s ≠ d ∧
        IsEFXSatisfied (v c) (μ.alloc t) c ∧ propShare M 3 (v c) ≤ v c (μ.alloc t c) ∧
        IsEFXSatisfied (v s) (μ.alloc t) s ∧
          (9 / 10 - ε) * mmsVal M 3 (v s) ≤ v s (μ.alloc t s) ∧
        IsEEFXSatisfied M (v d) (Fin 3) d (μ.alloc t d) ∧
          (1 - ε) * mmsVal M 3 (v d) ≤ v d (μ.alloc t d)) ∧
      (∀ t, IsAlphaIMMX M 3 v (μ.alloc t) (1 - ε)) ∧
      (∀ t i, IsEEFXSatisfied M (v i) (Fin 3) i (μ.alloc t i)) ∧
      (∀ t, IsAlphaMMS M v (μ.alloc t) (9 / 10 - ε)) ∧
      (∀ t, IsAlphaRMMS M v (μ.alloc t) (1 - ε)) := by
  set δ := min ε (1 / 10 : ℝ)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ0 : 0 ≤ δ := le_of_lt hδ_pos
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_10 : δ ≤ 1 / 10 := min_le_right _ _
  have hpair : ∀ i : Fin 3, ∃ Xi Yi : Fin 3 → Set α,
      GameTheory.IsAllocationOn M Xi ∧
      GameTheory.IsAllocationOn M Yi ∧
      ThreeAgentExPostSpec M v δ Xi ∧
      ThreeAgentExPostSpec M v δ Yi ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (Xi i) ∧
      (1 - δ) * mmsVal M 3 (v i) ≤ v i (Yi i) ∧
      (∀ t : Fin 3, t ≠ i → (1 - δ) * (v t M - mmsVal M 3 (v t)) ≤ v t (Xi t) + v t (Yi t)) := by
    intro i
    obtain ⟨A, hA, hbm⟩ := exists_fptas_mms3 hM (hv i) (hnn i) hδ_pos
    let Mi := realloc hM (v i) A
    have hMi_alloc : GameTheory.IsAllocationOn M Mi := realloc_isAllocationOn hM (v i) hA
    have hMi_efx : ∀ k, IsEFXSatisfied (v i) Mi k := realloc_isEFXSatisfied hM (hv i) (hnn i) hA
    have hMi_mms : (1 - δ) * mmsVal M 3 (v i) ≤ GameTheory.bundleMin Mi (v i) :=
      (GameTheory.le_bundleMin_iff.mpr hbm).trans (realloc_bundleMin_ge hM (hv i) (hnn i) hA)
    have h2oracle : ∀ (l sA sX : Fin 3), l ≠ i → sA ≠ sX → (∀ r, v l (Mi r) ≤ v l (Mi sA)) →
        ∃ X Y : Set α, GameTheory.IsAllocationOn (Mi sA ∪ Mi sX) (pairAlloc X Y) ∧
          (1 - δ) * mmsVal (Mi sA ∪ Mi sX) 2 (v l) ≤ min (v l X) (v l Y) := by
      intro l sA sX _ _ _
      have hSM : Mi sA ∪ Mi sX ⊆ M := Set.union_subset (hMi_alloc.subset sA) (hMi_alloc.subset sX)
      obtain ⟨Q, hQ, hbm2⟩ := exists_fptas_mms2 (hM.subset hSM) ((hv l).mono hSM)
        (GameTheory.isNonnegOn_iff.mpr fun g hg ↦ GameTheory.isNonnegOn_iff.mp (hnn l) g (hSM hg))
        hδ_pos
      refine ⟨Q 0, Q 1, ?_, ?_⟩
      · have hp : pairAlloc (Q 0) (Q 1) = Q := by funext s; fin_cases s <;> simp
        rwa [hp]
      · exact le_min (hbm2 0) (hbm2 1)
    exact lemma_three_agent_main_approx hM hv hnn hδ0 hδ1 i hMi_alloc hMi_efx hMi_mms
      (fun _ ↦ h2oracle)
  obtain ⟨μ, hsup, hprop, hspec, himmx, heefx, h910, hrmms⟩ :=
    assemble_six_allocation_lottery hM hv hnn hδ0 hδ1 hpair
  have hprop_nn : ∀ i, 0 ≤ propShare M 3 (v i) := fun i ↦ by
    rw [propShare_def]
    exact div_nonneg ((hv i).nonneg_of_isNonnegOn (hnn i) Set.Subset.rfl hM) (by positivity)
  have hmms_nn : ∀ i, 0 ≤ mmsVal M 3 (v i) := fun i ↦ mmsVal_nonneg hM 3 (hv i) (hnn i)
  have hrmms_nn : ∀ i, 0 ≤ rmmsVal M 3 (v i) := fun i ↦ rmmsVal_nonneg hM 3 (hv i) (hnn i)
  refine ⟨μ, hsup, ?_, ?_, ?_, heefx, ?_, ?_⟩
  · rw [isExAnteAlphaProp_iff]; intro i
    have h1 := (isExAnteAlphaProp_iff.mp hprop) i
    have := hprop_nn i; nlinarith
  · intro t
    obtain ⟨c, s, d, hcs, hcd, hsd, hefx_c, hpc, hefx_s, hms, _, heefx_d, hmd⟩ := hspec t
    have hms_nn := hmms_nn s
    have hmd_nn := hmms_nn d
    have hms' : (9 / 10 - ε) * mmsVal M 3 (v s) ≤ v s (μ.alloc t s) := by
      have hmin : (9 / 10 - ε) * mmsVal M 3 (v s) ≤
          min ((1 - δ) * mmsVal M 3 (v s)) ((1 - δ) * ((9 / 10 : ℝ) * mmsVal M 3 (v s))) :=
        le_min (by nlinarith) (by nlinarith)
      exact hmin.trans hms
    exact ⟨c, s, d, hcs, hcd, hsd, hefx_c, hpc, hefx_s, hms', heefx_d, by nlinarith⟩
  · intro t; rw [isAlphaIMMX_iff]; intro i
    rcases (isAlphaIMMX_iff.mp (himmx t)) i with hm | he
    · left; have := hmms_nn i; nlinarith
    · right; exact he
  · intro t; rw [isAlphaMMS_iff]; intro i
    have h := h910 t i; have := hmms_nn i; nlinarith
  · intro t; rw [isAlphaRMMS_iff]; intro i
    have h := hrmms t i; have := hrmms_nn i; nlinarith

end ThreeAgentAlgorithm

end Papers.arxiv_2602_14668
