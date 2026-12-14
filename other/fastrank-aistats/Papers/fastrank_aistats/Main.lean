module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bougiatiotis, Georgios
   Paliouras, "FastRank: Fast Tensor Rank Approximation Based on Spectral Energy",
   fastrank-aistats.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.fastrank_aistats.CollapseBounds
public import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Cumulative Spectral Energy and FastRank Estimation (Algorithms 1 & 2)

Formalizes the spectral-energy rank estimator of *FastRank: Fast Tensor Rank Approximation Based
on Spectral Energy* (Bougiatiotis & Paliouras, AISTATS 2026 / PMLR Vol. 300):

1. **Cumulative Spectral Energy (`cumulativeSpectralEnergy`)**: Normalized cumulative sum of
   squared singular values of a matrix `M` (guarded on `M ≠ 0`), using `Matrix.canonicalThinSVD`.
2. **Noiseless exactness (`cumulativeSpectralEnergy_eq_one_iff`, `noiselessCSERank_eq_rank`)**:
   For any nonzero matrix `M`, `cumulativeSpectralEnergy M k = 1 ↔ M.rank ≤ k`, so the minimal
   `k` where CSE reaches `1` equals `M.rank`, and hence `≤ cpRank3D T` (3-D) and
   `≤ Matrix.cpRank T` (N-D) when applied to the sum-reduced matrix.
3. **Elbow-finding estimator (`HasFastRankElbow`, `fastRankEstimate`, `fastRankEstimate3D`)**:
   Formalizes Step 5 of Algorithm 1 and Step 9 of Algorithm 2, proving nonemptiness in the
   low-rank regime `M.rank < min I J`, exact recovery on a concrete `3 × 3 × 1` rank-2 witness,
   and the full-rank boundary counterexample on `I₂`.
-/

public section

namespace Papers.fastrank_aistats

/-! ### 1. Singular values and Cumulative Spectral Energy (CSE) -/

section CSE

/-- Ordered thin singular values `σ₀ ≥ σ₁ ≥ ⋯` of a real matrix `M`, extracted from
`Matrix.canonicalThinSVD M`. -/
noncomputable def matrixSingularValues {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) :
    Fin (min I J) → ℝ :=
  (Matrix.canonicalThinSVD M).s

/-- Total spectral energy `∑ r, σ r ^ 2` of a real matrix `M`. -/
noncomputable def totalSpectralEnergy {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  ∑ r : Fin (min I J), matrixSingularValues M r ^ 2

/-- Parseval identity: `totalSpectralEnergy M` equals the squared Frobenius norm
`∑ i, ∑ j, M i j ^ 2`. -/
theorem totalSpectralEnergy_eq_frobenius_sq {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) :
    totalSpectralEnergy M = ∑ i : Fin I, ∑ j : Fin J, M i j ^ 2 :=
  (Matrix.isOrderedThinSVD_canonicalThinSVD M).1.sum_sq_eq_sum_sq_entries

/-- Every singular value of `M` is nonnegative. -/
theorem matrixSingularValues_nonneg {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ)
    (r : Fin (min I J)) : 0 ≤ matrixSingularValues M r :=
  (Matrix.isOrderedThinSVD_canonicalThinSVD M).1.2.2.1 r

/-- `matrixSingularValues M` is antitone (nonincreasing). -/
theorem matrixSingularValues_antitone {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) :
    Antitone (matrixSingularValues M) :=
  (Matrix.isOrderedThinSVD_canonicalThinSVD M).2

/-- Positivity of the `r`-th singular value characterizes `(r : ℕ) < M.rank`. -/
theorem matrixSingularValues_pos_iff_lt_rank {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ)
    (r : Fin (min I J)) : 0 < matrixSingularValues M r ↔ (r : ℕ) < M.rank :=
  (Matrix.isOrderedThinSVD_canonicalThinSVD M).singularValues_pos_iff_lt_rank r

/-- A nonzero matrix has strictly positive total spectral energy. -/
theorem totalSpectralEnergy_pos_of_ne_zero {I J : ℕ} {M : Matrix (Fin I) (Fin J) ℝ}
    (hM : M ≠ 0) : 0 < totalSpectralEnergy M := by
  rw [totalSpectralEnergy_eq_frobenius_sq]
  have hex : ∃ i : Fin I, ∃ j : Fin J, M i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hM
    ext i j
    exact hall i j
  rcases hex with ⟨i₀, j₀, hij⟩
  have hsq_pos : 0 < M i₀ j₀ ^ 2 := sq_pos_of_ne_zero hij
  have hinner : 0 < ∑ j : Fin J, M i₀ j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (M i₀ j)) ⟨j₀, Finset.mem_univ j₀, hsq_pos⟩
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))
    ⟨i₀, Finset.mem_univ i₀, hinner⟩

/-- Cumulative Spectral Energy `CSE_k` of `M` at index `k : ℕ`:
the cumulative normalized sum of squared singular values up to `r < k` (guarded to `0` when
`M = 0`). -/
noncomputable def cumulativeSpectralEnergy {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ)
    (k : ℕ) : ℝ :=
  if M = 0 then 0
  else (∑ r : Fin (min I J), if (r : ℕ) < k then matrixSingularValues M r ^ 2 else 0) /
    totalSpectralEnergy M

/-- `cumulativeSpectralEnergy M 0 = 0`. -/
@[simp] theorem cumulativeSpectralEnergy_zero {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) :
    cumulativeSpectralEnergy M 0 = 0 := by
  simp [cumulativeSpectralEnergy]

/-- `cumulativeSpectralEnergy M k` is always nonnegative. -/
theorem cumulativeSpectralEnergy_nonneg {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) (k : ℕ) :
    0 ≤ cumulativeSpectralEnergy M k := by
  by_cases hM : M = 0
  · simp [cumulativeSpectralEnergy, hM]
  · simp only [cumulativeSpectralEnergy, hM, ↓reduceIte]
    refine div_nonneg (Finset.sum_nonneg fun r _ ↦ ?_)
      (le_of_lt (totalSpectralEnergy_pos_of_ne_zero hM))
    split_ifs <;> positivity

/-- `cumulativeSpectralEnergy M k` never exceeds `1`. -/
theorem cumulativeSpectralEnergy_le_one {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) (k : ℕ) :
    cumulativeSpectralEnergy M k ≤ 1 := by
  by_cases hM : M = 0
  · simp [cumulativeSpectralEnergy, hM]
  · simp only [cumulativeSpectralEnergy, hM, ↓reduceIte]
    have hpos : 0 < totalSpectralEnergy M := totalSpectralEnergy_pos_of_ne_zero hM
    rw [div_le_one hpos]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _

/-- `cumulativeSpectralEnergy M` is monotone nondecreasing in `k`. -/
theorem cumulativeSpectralEnergy_mono {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) :
    Monotone (cumulativeSpectralEnergy M) := by
  intro k₁ k₂ hk
  by_cases hM : M = 0
  · simp [cumulativeSpectralEnergy, hM]
  · simp only [cumulativeSpectralEnergy, hM, ↓reduceIte]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_)
      (le_of_lt (totalSpectralEnergy_pos_of_ne_zero hM))
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h₁ hk) h₂
    · exact sq_nonneg _
    · exact le_rfl

/-- For `M ≠ 0`, `cumulativeSpectralEnergy M k = 1` if and only if `M.rank ≤ k`
(Section 3: CSE reaches `1` at `M.rank` and remains `1` thereafter). -/
theorem cumulativeSpectralEnergy_eq_one_iff {I J : ℕ} {M : Matrix (Fin I) (Fin J) ℝ}
    (hM : M ≠ 0) (k : ℕ) :
    cumulativeSpectralEnergy M k = 1 ↔ M.rank ≤ k := by
  have hpos : 0 < totalSpectralEnergy M := totalSpectralEnergy_pos_of_ne_zero hM
  simp only [cumulativeSpectralEnergy, hM, ↓reduceIte]
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  have hdiff :
      totalSpectralEnergy M -
          ∑ r : Fin (min I J), (if (r : ℕ) < k then matrixSingularValues M r ^ 2 else 0) =
        ∑ r : Fin (min I J), if k ≤ (r : ℕ) then matrixSingularValues M r ^ 2 else 0 := by
    rw [totalSpectralEnergy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hlt hle
    · exfalso; omega
    · ring
    · ring
    · exfalso; omega
  have htail :
      (∑ r : Fin (min I J), if (r : ℕ) < k then matrixSingularValues M r ^ 2 else 0) =
        totalSpectralEnergy M ↔
      ∀ r : Fin (min I J), k ≤ (r : ℕ) → matrixSingularValues M r = 0 := by
    constructor
    · intro heq r hr
      have hsum0 :
          (∑ s : Fin (min I J), if k ≤ (s : ℕ) then matrixSingularValues M s ^ 2 else 0) = 0 := by
        rw [← hdiff, heq, sub_self]
      have hterm0 :
          (if k ≤ (r : ℕ) then matrixSingularValues M r ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ by split_ifs <;> positivity)).mp
          hsum0 r (Finset.mem_univ r)
      simp only [hr, ite_true] at hterm0
      exact sq_eq_zero_iff.mp hterm0
    · intro hzero
      have hsum0 :
          (∑ s : Fin (min I J), if k ≤ (s : ℕ) then matrixSingularValues M s ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hs
        · simp [hzero s hs]
        · rfl
      rw [← hdiff, sub_eq_zero] at hsum0
      exact hsum0.symm
  rw [htail]
  constructor
  · intro hzero
    by_contra hlt
    have hlt' : k < M.rank := Nat.lt_of_not_le hlt
    have hrank_le : M.rank ≤ min I J :=
      le_min (by simpa using Matrix.rank_le_card_height M)
        (by simpa using Matrix.rank_le_card_width M)
    let r0 : Fin (min I J) := ⟨k, lt_of_lt_of_le hlt' hrank_le⟩
    have hpos_r0 : 0 < matrixSingularValues M r0 :=
      (matrixSingularValues_pos_iff_lt_rank M r0).mpr hlt'
    have hz_r0 : matrixSingularValues M r0 = 0 := hzero r0 (le_refl k)
    linarith
  · intro hle r hr
    have hnot : ¬ (r : ℕ) < M.rank := by omega
    have hle0 : matrixSingularValues M r ≤ 0 :=
      le_of_not_gt fun hpos_r ↦ hnot ((matrixSingularValues_pos_iff_lt_rank M r).mp hpos_r)
    exact le_antisymm hle0 (matrixSingularValues_nonneg M r)

/-- For `M ≠ 0` and `min I J ≤ k`, `cumulativeSpectralEnergy M k = 1`. -/
theorem cumulativeSpectralEnergy_of_min_le {I J : ℕ} {M : Matrix (Fin I) (Fin J) ℝ}
    (hM : M ≠ 0) {k : ℕ} (hk : min I J ≤ k) :
    cumulativeSpectralEnergy M k = 1 :=
  (cumulativeSpectralEnergy_eq_one_iff hM k).mpr
    ((le_min (by simpa using Matrix.rank_le_card_height M)
      (by simpa using Matrix.rank_le_card_width M)).trans hk)

end CSE

/-! ### 2. Noiseless CSE exactness and FastRank elbow estimator (Algorithms 1 & 2) -/

section Estimators

/-- Noiseless CSE rank estimate (Section 3): minimal `k` at which `cumulativeSpectralEnergy M k`
reaches `1` (returns `0` when `M = 0`). -/
noncomputable def noiselessCSERank {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) : ℕ :=
  if M = 0 then 0 else sInf {k : ℕ | cumulativeSpectralEnergy M k = 1}

/-- In the noiseless case (`M ≠ 0`), `noiselessCSERank M = M.rank`. -/
theorem noiselessCSERank_eq_rank {I J : ℕ} {M : Matrix (Fin I) (Fin J) ℝ} (hM : M ≠ 0) :
    noiselessCSERank M = M.rank := by
  simp only [noiselessCSERank, hM, ↓reduceIte]
  have hmem : M.rank ∈ {k : ℕ | cumulativeSpectralEnergy M k = 1} :=
    (cumulativeSpectralEnergy_eq_one_iff hM M.rank).mpr le_rfl
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨M.rank, hmem⟩ fun k hk ↦ ?_)
  exact (cumulativeSpectralEnergy_eq_one_iff hM k).mp hk

/-- For any 3-D tensor `T` with nonzero sum-reduction `sumReduce3D T`, the noiseless CSE rank
estimate satisfies `noiselessCSERank (sumReduce3D T) ≤ cpRank3D T`. -/
theorem noiselessCSERank_sumReduce3D_le_cpRank3D {I J K : ℕ} (T : Fin I → Fin J → Fin K → ℝ)
    (hM : sumReduce3D T ≠ 0) :
    noiselessCSERank (sumReduce3D T) ≤ cpRank3D T := by
  rw [noiselessCSERank_eq_rank hM]
  exact rank_sumReduce3D_le_cpRank3D T

/-- For any N-D tensor `T` with nonzero sum-reduction `sumReduceToTwoModes T hm`, the noiseless
CSE rank estimate satisfies `noiselessCSERank (sumReduceToTwoModes T hm) ≤ Matrix.cpRank T`. -/
theorem noiselessCSERank_sumReduceToTwoModes_le_cpRank {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂)
    (hM : sumReduceToTwoModes T hm ≠ 0) :
    noiselessCSERank (sumReduceToTwoModes T hm) ≤ Matrix.cpRank T := by
  rw [noiselessCSERank_eq_rank hM]
  exact rank_sumReduceToTwoModes_le_cpRank T hm

/-- Elbow-finding predicate from Step 5 of Algorithm 1 (and Step 9 of Algorithm 2):
`1 ≤ k ≤ min I J`, `CSE_k ≥ t`, and `|CSE_k - CSE_{k-1}| ≤ 0.01`. -/
def HasFastRankElbow {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) (t : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ min I J ∧ t ≤ cumulativeSpectralEnergy M k ∧
    |cumulativeSpectralEnergy M k - cumulativeSpectralEnergy M (k - 1)| ≤ (1 / 100 : ℝ)

/-- FastRank threshold/elbow estimator on a matrix `M` (`sInf` of indices satisfying
`HasFastRankElbow M t`, returning `0` when the set is empty). -/
noncomputable def fastRankEstimate {I J : ℕ} (M : Matrix (Fin I) (Fin J) ℝ) (t : ℝ) : ℕ :=
  sInf {k : ℕ | HasFastRankElbow M t k}

/-- FastRank 3-D estimator (Algorithm 1): sum-reduce `T` over its third mode and apply
`fastRankEstimate` with threshold `t`. -/
noncomputable def fastRankEstimate3D {I J K : ℕ} (T : Fin I → Fin J → Fin K → ℝ) (t : ℝ) : ℕ :=
  fastRankEstimate (sumReduce3D T) t

/-- FastRank N-D estimator (Algorithm 2): sum-reduce `T` to two modes `m₁ ≠ m₂` and apply
`fastRankEstimate` with threshold `t`. -/
noncomputable def fastRankEstimateND {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) (t : ℝ) : ℕ :=
  fastRankEstimate (sumReduceToTwoModes T hm) t

/-- In the low-rank regime (`M ≠ 0` and `M.rank < min I J`), for any threshold `t ≤ 1`,
`M.rank + 1` witnesses `HasFastRankElbow M t (M.rank + 1)` (because CSE reaches `1` at `M.rank`
and plateaus with `CSE_{M.rank+1} - CSE_{M.rank} = 0 ≤ 0.01`). -/
theorem exists_fastRankElbow_of_rank_lt_min {I J : ℕ} {M : Matrix (Fin I) (Fin J) ℝ}
    (hM : M ≠ 0) (hlt : M.rank < min I J) {t : ℝ} (ht : t ≤ 1) :
    HasFastRankElbow M t (M.rank + 1) := by
  have h1 : cumulativeSpectralEnergy M M.rank = 1 :=
    (cumulativeSpectralEnergy_eq_one_iff hM M.rank).mpr le_rfl
  have h2 : cumulativeSpectralEnergy M (M.rank + 1) = 1 :=
    (cumulativeSpectralEnergy_eq_one_iff hM (M.rank + 1)).mpr (Nat.le_succ _)
  refine ⟨Nat.succ_pos _, hlt, ?_, ?_⟩
  · simpa [h2] using ht
  · rw [Nat.add_sub_cancel, h2, h1, sub_self, abs_zero]
    norm_num

/-- In the low-rank regime `(sumReduce3D T).rank < min I J` with `sumReduce3D T ≠ 0` and `t ≤ 1`,
`fastRankEstimate3D T t ≤ cpRank3D T + 1`. -/
theorem fastRankEstimate3D_le_cpRank3D_add_one {I J K : ℕ} (T : Fin I → Fin J → Fin K → ℝ)
    (hM : sumReduce3D T ≠ 0) (hlt : (sumReduce3D T).rank < min I J) {t : ℝ} (ht : t ≤ 1) :
    fastRankEstimate3D T t ≤ cpRank3D T + 1 := by
  have hw := exists_fastRankElbow_of_rank_lt_min hM hlt ht
  exact (Nat.sInf_le hw).trans (Nat.succ_le_succ (rank_sumReduce3D_le_cpRank3D T))

/-- Boundary counterexample for the full-rank regime in Algorithm 1: on `M = I₂` with threshold
`t = 99 / 100`, no index `k` satisfies `HasFastRankElbow M t k` because `CSE 1 = 1/2 < 99/100`
and `|CSE 2 - CSE 1| = 1/2 > 1/100`. -/
theorem not_exists_fastRankElbow_id_fin_two :
    ¬ ∃ k, HasFastRankElbow (1 : Matrix (Fin 2) (Fin 2) ℝ) (99 / 100) k := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix.CompactSVD 2 2 (min 2 2) :=
    ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), ![1, 1], (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩
  have hD : D.IsOrderedThinSVD M := by
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, ?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · rw [Matrix.CompactSVD.eval_eq_sum_vecMulVec]
      ext i j
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
        ∑ x : Fin 2, D.s x • Matrix.vecMulVec (fun i ↦ D.U i x) (fun j ↦ D.V j x) i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Fin.sum_univ_two, Matrix.vecMulVec_apply]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; exact absurd hij (by decide)) | norm_num [D]
  have hs : matrixSingularValues M = ![1, 1] :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD M).singularValues_unique hD
  have hM0 : M ≠ 0 := one_ne_zero
  have htot : totalSpectralEnergy M = 2 := by
    change ∑ r : Fin 2, matrixSingularValues M r ^ 2 = 2
    simp [hs, Fin.sum_univ_two]
    norm_num
  have hc1 : cumulativeSpectralEnergy (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 / 2 := by
    change cumulativeSpectralEnergy M 1 = 1 / 2
    simp only [cumulativeSpectralEnergy, hM0, ↓reduceIte, htot, hs]
    change (∑ r : Fin 2, if (r : ℕ) < 1 then ![1, 1] r ^ 2 else 0) / 2 = 1 / 2
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
      Matrix.cons_val_zero, Fin.val_one, Nat.lt_irrefl]
    norm_num
  have hc2 : cumulativeSpectralEnergy (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 = 1 :=
    cumulativeSpectralEnergy_of_min_le hM0 le_rfl
  rintro ⟨k, hk1, hk2, hct, hplat⟩
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · linarith
  · norm_num [hc1, hc2] at hplat

/-- Positive non-vacuity and exactness witness for Algorithm 1 (`fastRankEstimate3D`):
on a `3 × 3 × 1` tensor `T` with diagonal matrix `diag(10, 1, 0)` (so `cpRank3D T = 2`),
`fastRankEstimate3D T (99 / 100) = 2 = cpRank3D T`. -/
theorem exists_fastRankEstimate3D_eq_cpRank3D :
    ∃ T : Fin 3 → Fin 3 → Fin 1 → ℝ,
      cpRank3D T = 2 ∧ fastRankEstimate3D T (99 / 100) = 2 := by
  let T : Fin 3 → Fin 3 → Fin 1 → ℝ :=
    fun i j _ ↦ if i = 0 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 1 else 0
  let M := sumReduce3D T
  have hM_diag : M = Matrix.diagonal ![10, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, sumReduce3D_apply, T]
  let D : Matrix.CompactSVD 3 3 (min 3 3) :=
    ⟨(1 : Matrix (Fin 3) (Fin 3) ℝ), ![10, 1, 0], (1 : Matrix (Fin 3) (Fin 3) ℝ)⟩
  have hD : D.IsOrderedThinSVD M := by
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, ?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · rw [hM_diag, Matrix.CompactSVD.eval_eq_sum_vecMulVec]
      ext i j
      change Matrix.diagonal ![10, 1, 0] i j =
        ∑ x : Fin 3, D.s x • Matrix.vecMulVec (fun i ↦ D.U i x) (fun j ↦ D.V j x) i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Fin.sum_univ_three, Matrix.vecMulVec_apply]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; exact absurd hij (by decide)) | norm_num [D]
  have hs : matrixSingularValues M = ![10, 1, 0] :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD M).singularValues_unique hD
  have hM0 : M ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (hM_diag ▸ h0) 0) 0
    norm_num at h00
  have htot : totalSpectralEnergy M = 101 := by
    change ∑ r : Fin 3, matrixSingularValues M r ^ 2 = 101
    simp only [hs, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hc1 : cumulativeSpectralEnergy M 1 = 100 / 101 := by
    simp only [cumulativeSpectralEnergy, hM0, ↓reduceIte, htot, hs]
    change (∑ r : Fin 3, if (r : ℕ) < 1 then ![10, 1, 0] r ^ 2 else 0) / 101 = 100 / 101
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
      Matrix.cons_val_zero, Fin.val_one, Nat.lt_irrefl, Fin.val_two, Nat.reduceLT]
    norm_num
  have hc2 : cumulativeSpectralEnergy M 2 = 1 := by
    simp only [cumulativeSpectralEnergy, hM0, ↓reduceIte, htot, hs]
    change (∑ r : Fin 3, if (r : ℕ) < 2 then ![10, 1, 0] r ^ 2 else 0) / 101 = 1
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Nat.reduceLT, ↓reduceIte,
      Matrix.cons_val_zero, Fin.val_one, Matrix.cons_val_one, Fin.val_two, Nat.lt_irrefl]
    norm_num
  have helbow2 : HasFastRankElbow M (99 / 100) 2 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · norm_num [hc2]
    · norm_num [hc1, hc2]
  have hno1 : ¬ HasFastRankElbow M (99 / 100) 1 := by
    rintro ⟨_, _, _, hplat⟩
    norm_num [hc1] at hplat
  have hest : fastRankEstimate3D T (99 / 100) = 2 := by
    change fastRankEstimate M (99 / 100) = 2
    refine le_antisymm (Nat.sInf_le helbow2) (le_csInf ⟨2, helbow2⟩ fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := hk.1
    by_contra hlt
    have hk_eq : k = 1 := by omega
    exact hno1 (hk_eq ▸ hk)
  have hrank_le : M.rank ≤ 2 := (cumulativeSpectralEnergy_eq_one_iff hM0 2).mp hc2
  have hrank_not_le : ¬ M.rank ≤ 1 := fun h ↦ by
    have h1 := (cumulativeSpectralEnergy_eq_one_iff hM0 1).mpr h
    linarith [h1, hc1]
  have hrankM : M.rank = 2 := by omega
  have hcp_le : cpRank3D T ≤ 2 := by
    refine cpRank3D_le_of_isCPDecomp3D
      ⟨fun t i ↦ if t = 0 then (if i = 0 then 10 else 0) else (if i = 1 then 1 else 0),
       fun t j ↦ if t = 0 then (if j = 0 then 1 else 0) else (if j = 1 then 1 else 0),
       fun _ _ ↦ 1, fun i j k ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [T]
  have hcp_ge : 2 ≤ cpRank3D T :=
    calc
      2 = M.rank := hrankM.symm
      _ ≤ cpRank3D T := rank_sumReduce3D_le_cpRank3D T
  exact ⟨T, le_antisymm hcp_le hcp_ge, hest⟩

end Estimators

end Papers.fastrank_aistats
