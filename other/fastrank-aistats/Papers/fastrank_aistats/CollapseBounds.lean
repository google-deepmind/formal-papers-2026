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

public import PaperLib.LinearAlgebra.TensorProduct.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sum-Reduction Rank Bounds for FastRank (3-D and N-D)

Formalizes the core theoretical claims of *FastRank: Fast Tensor Rank Approximation Based on
Spectral Energy* (Bougiatiotis & Paliouras, AISTATS 2026 / PMLR Vol. 300):

1. **Claim 3 (`rank_sumReduceToTwoModes_le_cpRank`)**: Collapsing an order-`d` coordinate tensor
   `T` over all modes except two distinct modes `m₁ ≠ m₂` produces a matrix `M` with
   `M.rank ≤ Matrix.cpRank T`, via the explicit outer-product factorization
   `M = ∑ r, γ_r • (a_r^{(m₁)} ⊗ a_r^{(m₂)})`.
2. **Sequential sum-reduction (`cpRank_sumReduceSingleMode_le`)**: Single-mode sum-reduction
   (the reduction loop of Algorithm 2) does not increase `Matrix.cpRank`.
3. **Claim 1 & Claim 2 (`rank_sumReduce3D_le_cpRank3D`)**: For a 3-D tensor `T`, summing over the
   third mode yields `M[i, j] = ∑ k, T i j k` with `M.rank ≤ cpRank3D T`, together with the
   explicit factor formula `sumReduce3D_eq_sum_smul_vecMulVec` (Eqs. (5), (9)–(10)).
4. **Noisy regime & unfolding comparison (`rank_sumReduce3D_add_le`, `rank_modeUnfold_add_le`)**:
   Subadditivity and dimension upper bounds comparing sum-reduction against mode unfolding
   (Appendix Section C.3).
5. **Non-vacuity and strict-inequality witnesses** (Appendix Section B.1): Concrete `2 × 2 × 2`
   witnesses realizing equality `R_M = R_T = 2`, strict drop via zero scalar weight `γ_r = 0`, and
   strict drop via linear dependence of outer products.
-/

public section

namespace Papers.fastrank_aistats

/-! ### 1. General N-D sum-reduction to two modes (Claim 3) -/

section NDCollapse

/-- Sum-reduce an order-`d` coordinate tensor `T` over all modes other than `m₁` and `m₂`
(`hm : m₁ ≠ m₂`), producing an `n m₁ × n m₂` matrix. -/
@[expose] def sumReduceToTwoModes {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (T : ((k : Fin d) → Fin (n k)) → R) {m₁ m₂ : Fin d} (_hm : m₁ ≠ m₂) :
    Matrix (Fin (n m₁)) (Fin (n m₂)) R :=
  Matrix.of fun i₁ i₂ ↦
    ∑ rest : (j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}) → Fin (n j.1),
      T fun j ↦ if h₁ : j = m₁ then h₁ ▸ i₁ else if h₂ : j = m₂ then h₂ ▸ i₂ else rest ⟨j, h₁, h₂⟩

/-- Entrywise evaluation of `sumReduceToTwoModes`. -/
@[simp] theorem sumReduceToTwoModes_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (T : ((k : Fin d) → Fin (n k)) → R) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂)
    (i₁ : Fin (n m₁)) (i₂ : Fin (n m₂)) :
    sumReduceToTwoModes T hm i₁ i₂ =
      ∑ rest : (j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}) → Fin (n j.1),
        T fun j ↦ if h₁ : j = m₁ then h₁ ▸ i₁ else if h₂ : j = m₂ then h₂ ▸ i₂
          else rest ⟨j, h₁, h₂⟩ := rfl

/-- Additivity of `sumReduceToTwoModes`. -/
theorem sumReduceToTwoModes_add {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (T₁ T₂ : ((k : Fin d) → Fin (n k)) → R) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    sumReduceToTwoModes (T₁ + T₂) hm =
      sumReduceToTwoModes T₁ hm + sumReduceToTwoModes T₂ hm := by
  ext i₁ i₂
  simp only [sumReduceToTwoModes_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]

/-- Scalar-multiplication compatibility of `sumReduceToTwoModes`. -/
theorem sumReduceToTwoModes_smul {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (a : R) (T : ((k : Fin d) → Fin (n k)) → R) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    sumReduceToTwoModes (a • T) hm = a • sumReduceToTwoModes T hm := by
  ext i₁ i₂
  simp only [sumReduceToTwoModes_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- Sum-reducing a rank-one outer product `Matrix.outerProd u` over all modes except `m₁ ≠ m₂`
yields a scaled outer-product matrix `(∏ j ≠ m₁, m₂, ∑ idx, u j idx) • vecMulVec (u m₁) (u m₂)`. -/
theorem sumReduceToTwoModes_outerProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u : (k : Fin d) → Fin (n k) → R) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    sumReduceToTwoModes (Matrix.outerProd u) hm =
      (∏ j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}, ∑ idx : Fin (n j.1), u j.1 idx) •
        Matrix.vecMulVec (u m₁) (u m₂) := by
  ext i₁ i₂
  simp only [sumReduceToTwoModes_apply, Matrix.outerProd_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  have hprod (rest : (j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}) → Fin (n j.1)) :
      (∏ j : Fin d, u j (if h₁ : j = m₁ then h₁ ▸ i₁
        else if h₂ : j = m₂ then h₂ ▸ i₂ else rest ⟨j, h₁, h₂⟩)) =
      (∏ j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}, u j.1 (rest j)) * (u m₁ i₁ * u m₂ i₂) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁)]
    have hm₂_mem : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨hm.symm, Finset.mem_univ m₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase m₁) _ hm₂_mem]
    simp only [↓reduceDIte]
    have hrest :
        (∏ x ∈ (Finset.univ.erase m₁).erase m₂,
          u x (if h₁ : x = m₁ then h₁ ▸ i₁
            else if h₂ : x = m₂ then h₂ ▸ i₂ else rest ⟨x, h₁, h₂⟩)) =
        ∏ j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}, u j.1 (rest j) := by
      refine Finset.prod_bij
        (fun x hx ↦
          ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ _ a₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨j, hj₁, hj₂⟩ _
        exact ⟨j, Finset.mem_erase.mpr ⟨hj₂, Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j⟩⟩, rfl⟩
      · intro x hx
        have hx₁ : x ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hx₂ : x ≠ m₂ := (Finset.mem_erase.mp hx).1
        simp [hx₁, hx₂]
    rw [hrest, dite_eq_right_iff.mpr fun h ↦ absurd h hm.symm]
    ring
  simp_rw [hprod, ← Finset.sum_mul, ← Fintype.prod_sum]

/-- Explicit weighted outer-product decomposition of `sumReduceToTwoModes T hm` given a CP
decomposition of `T` (Appendix, "Extension to N-D Tensors"). -/
theorem sumReduceToTwoModes_eq_sum_smul_vecMulVec {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] {T : ((k : Fin d) → Fin (n k)) → R} {r : ℕ} (c : Fin r → R)
    (u : Fin r → (k : Fin d) → Fin (n k) → R)
    (hT : T = ∑ t : Fin r, c t • Matrix.outerProd (u t)) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    sumReduceToTwoModes T hm =
      ∑ t : Fin r,
        (c t * ∏ j : {j : Fin d // j ≠ m₁ ∧ j ≠ m₂}, ∑ idx : Fin (n j.1), u t j.1 idx) •
          Matrix.vecMulVec (u t m₁) (u t m₂) := by
  subst hT
  ext i₁ i₂
  simp only [sumReduceToTwoModes_apply, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h := congrFun (congrFun (sumReduceToTwoModes_outerProd (u t) hm) i₁) i₂
  simp only [sumReduceToTwoModes_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← Finset.mul_sum, h, mul_assoc]

/-- Any CP decomposition of length `r` bounds the rank of `sumReduceToTwoModes T hm` by `r`. -/
theorem rank_sumReduceToTwoModes_le_of_isCPDecomp {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K] {T : ((k : Fin d) → Fin (n k)) → K} {r : ℕ}
    (h : Matrix.IsCPDecomp T r) {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    (sumReduceToTwoModes T hm).rank ≤ r := by
  rcases h with ⟨c, u, hT⟩
  rw [sumReduceToTwoModes_eq_sum_smul_vecMulVec c u hT hm]
  exact Matrix.rank_sum_smul_vecMulVec_le _ (fun t ↦ u t m₁) (fun t ↦ u t m₂)

/-- **Claim 3 (N-D extension)**: Collapsing an order-`d` tensor `T` over all modes other than
two distinct modes `m₁ ≠ m₂` gives `(sumReduceToTwoModes T hm).rank ≤ Matrix.cpRank T`. -/
theorem rank_sumReduceToTwoModes_le_cpRank {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K] (T : ((k : Fin d) → Fin (n k)) → K)
    {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    (sumReduceToTwoModes T hm).rank ≤ Matrix.cpRank T :=
  rank_sumReduceToTwoModes_le_of_isCPDecomp (Matrix.isCPDecomp_cpRank T) hm

/-- Dimension upper bound on the sum-reduced matrix rank: `(sumReduceToTwoModes T hm).rank` never
exceeds `min (n m₁) (n m₂)` (motivating summing along the smallest modes in FastRank). -/
theorem rank_sumReduceToTwoModes_le_min {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [CommSemiring K] [StrongRankCondition K] (T : ((k : Fin d) → Fin (n k)) → K)
    {m₁ m₂ : Fin d} (hm : m₁ ≠ m₂) :
    (sumReduceToTwoModes T hm).rank ≤ min (n m₁) (n m₂) := by
  refine le_min ?_ ?_
  · simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_height (sumReduceToTwoModes T hm)
  · simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_width (sumReduceToTwoModes T hm)

end NDCollapse

/-! ### 2. Sequential single-mode sum-reduction (Algorithm 2 reduction step) -/

section SequentialSumReduce

/-- Collapse a single mode `k : Fin (d + 1)` of an order-`(d + 1)` tensor by summing over
`Fin (n k)`. Iterating this step (Algorithm 2) preserves the CP rank upper bound. -/
@[expose] def sumReduceSingleMode {d : ℕ} {n : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    (k : Fin (d + 1)) (T : ((j : Fin (d + 1)) → Fin (n j)) → R) :
    ((j : Fin d) → Fin (n (k.succAbove j))) → R :=
  fun θ ↦ ∑ idx : Fin (n k), T (Fin.insertNth (α := fun j ↦ Fin (n j)) k idx θ)

/-- Coordinate evaluation of `sumReduceSingleMode`. -/
@[simp] theorem sumReduceSingleMode_apply {d : ℕ} {n : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] (k : Fin (d + 1)) (T : ((j : Fin (d + 1)) → Fin (n j)) → R)
    (θ : (j : Fin d) → Fin (n (k.succAbove j))) :
    sumReduceSingleMode k T θ =
      ∑ idx : Fin (n k), T (Fin.insertNth (α := fun j ↦ Fin (n j)) k idx θ) := rfl

/-- Single-mode sum-reduction of a rank-one outer product scales the complementary outer product
by the sum of the collapsed mode factor. -/
theorem sumReduceSingleMode_outerProd {d : ℕ} {n : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    (k : Fin (d + 1)) (u : (j : Fin (d + 1)) → Fin (n j) → R) :
    sumReduceSingleMode k (Matrix.outerProd u) =
      (∑ idx : Fin (n k), u k idx) • Matrix.outerProd (fun j ↦ u (k.succAbove j)) := by
  ext θ
  simp only [sumReduceSingleMode_apply, Matrix.outerProd_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (idx : Fin (n k)) :
      (∏ j : Fin (d + 1), u j (Fin.insertNth (α := fun j ↦ Fin (n j)) k idx θ j)) =
        u k idx * ∏ j : Fin d, u (k.succAbove j) (θ j) := by
    rw [Fin.prod_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp_rw [hterm, ← Finset.sum_mul]

/-- Single-mode sum-reduction never increases CP decomposition length. -/
theorem isCPDecomp_sumReduceSingleMode {d : ℕ} {n : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    {T : ((j : Fin (d + 1)) → Fin (n j)) → R} {r : ℕ} (k : Fin (d + 1))
    (h : Matrix.IsCPDecomp T r) : Matrix.IsCPDecomp (sumReduceSingleMode k T) r := by
  rcases h with ⟨c, u, rfl⟩
  refine ⟨fun t ↦ c t * ∑ idx : Fin (n k), u t k idx,
    fun t j ↦ u t (k.succAbove j), ?_⟩
  ext θ
  simp only [sumReduceSingleMode_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.outerProd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h := congrFun (sumReduceSingleMode_outerProd k (u t)) θ
  simp only [sumReduceSingleMode_apply, Pi.smul_apply, smul_eq_mul, Matrix.outerProd_apply] at h
  rw [← Finset.mul_sum, h, mul_assoc]

/-- Single-mode sum-reduction never increases `Matrix.cpRank`. -/
theorem cpRank_sumReduceSingleMode_le {d : ℕ} {n : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    (k : Fin (d + 1)) (T : ((j : Fin (d + 1)) → Fin (n j)) → R) :
    Matrix.cpRank (sumReduceSingleMode k T) ≤ Matrix.cpRank T :=
  Matrix.cpRank_le_of_isCPDecomp (isCPDecomp_sumReduceSingleMode k (Matrix.isCPDecomp_cpRank T))

end SequentialSumReduce

/-! ### 3. 3-D tensors, Claim 1, and Claim 2 -/

section ThreeD

/-- Embed a 3-way array `T : Fin I → Fin J → Fin K → R` as a coordinate tensor on `Fin 3`. -/
@[expose] def tensor3ToCoord {I J K : ℕ} {R : Type*} (T : Fin I → Fin J → Fin K → R) :
    ((k : Fin 3) → Fin (![I, J, K] k)) → R :=
  fun θ ↦ T (θ 0) (θ 1) (θ 2)

/-- Extract a 3-way array from a coordinate tensor on `Fin 3`. -/
@[expose] def coordToTensor3 {I J K : ℕ} {R : Type*}
    (A : ((k : Fin 3) → Fin (![I, J, K] k)) → R) : Fin I → Fin J → Fin K → R :=
  fun i j k ↦ A (Fin.cons i (Fin.cons j (Fin.cons k finZeroElim)))

@[simp] theorem coordToTensor3_tensor3ToCoord {I J K : ℕ} {R : Type*}
    (T : Fin I → Fin J → Fin K → R) : coordToTensor3 (tensor3ToCoord T) = T := rfl

@[simp] theorem tensor3ToCoord_coordToTensor3 {I J K : ℕ} {R : Type*}
    (A : ((k : Fin 3) → Fin (![I, J, K] k)) → R) : tensor3ToCoord (coordToTensor3 A) = A := by
  ext θ
  simp only [tensor3ToCoord, coordToTensor3]
  congr 1
  ext m
  fin_cases m <;> rfl

/-- Explicit 3-D canonical polyadic decomposition of length `r` (Eq. (1) / Problem 1):
`T[i, j, k] = ∑ t : Fin r, a t i * b t j * c t k`. -/
@[expose] def IsCPDecomp3D {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Fin I → R) (b : Fin r → Fin J → R) (c : Fin r → Fin K → R),
    ∀ i j k, T i j k = ∑ t : Fin r, a t i * b t j * c t k

/-- Equivalence between `IsCPDecomp3D T r` and `Matrix.IsCPDecomp (tensor3ToCoord T) r`. -/
theorem isCPDecomp3D_iff_isCPDecomp {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) (r : ℕ) :
    IsCPDecomp3D T r ↔ Matrix.IsCPDecomp (tensor3ToCoord T) r := by
  rw [Matrix.isCPDecomp_iff_unweighted (by decide : 0 < 3)]
  constructor
  · rintro ⟨a, b, c, hT⟩
    refine ⟨fun t k ↦ match k with | 0 => a t | 1 => b t | 2 => c t, ?_⟩
    ext θ
    simp only [tensor3ToCoord, Finset.sum_apply, Matrix.outerProd_apply, Fin.prod_univ_three]
    exact hT (θ 0) (θ 1) (θ 2)
  · rintro ⟨u, hA⟩
    refine ⟨fun t ↦ u t 0, fun t ↦ u t 1, fun t ↦ u t 2, fun i j k ↦ ?_⟩
    have h := congrFun hA (Fin.cons i (Fin.cons j (Fin.cons k finZeroElim)))
    simp only [tensor3ToCoord, Finset.sum_apply, Matrix.outerProd_apply, Fin.prod_univ_three] at h
    exact h

/-- Canonical CP rank `R_T` of a 3-way tensor `T : Fin I → Fin J → Fin K → R`. -/
noncomputable def cpRank3D {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) : ℕ :=
  Matrix.cpRank (tensor3ToCoord T)

/-- Definitional bridge equating `cpRank3D T` with `Matrix.cpRank (tensor3ToCoord T)`. -/
theorem cpRank3D_eq_cpRank {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) :
    cpRank3D T = Matrix.cpRank (tensor3ToCoord T) := by rfl

/-- Characterization `cpRank3D T ≤ r ↔ IsCPDecomp3D T r`. -/
theorem cpRank3D_le_iff {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) (r : ℕ) :
    cpRank3D T ≤ r ↔ IsCPDecomp3D T r :=
  Matrix.cpRank_le_iff.trans (isCPDecomp3D_iff_isCPDecomp T r).symm

/-- Every 3-way tensor realizes a 3-D CP decomposition of length `cpRank3D T`. -/
theorem isCPDecomp3D_cpRank3D {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) : IsCPDecomp3D T (cpRank3D T) :=
  (isCPDecomp3D_iff_isCPDecomp T (cpRank3D T)).mpr (Matrix.isCPDecomp_cpRank (tensor3ToCoord T))

/-- Any 3-D CP decomposition of length `r` bounds `cpRank3D T ≤ r`. -/
theorem cpRank3D_le_of_isCPDecomp3D {I J K : ℕ} {R : Type*} [CommSemiring R]
    {T : Fin I → Fin J → Fin K → R} {r : ℕ} (h : IsCPDecomp3D T r) : cpRank3D T ≤ r :=
  (cpRank3D_le_iff T r).mpr h

/-- Sum-reduction of a 3-D tensor `T : Fin I → Fin J → Fin K → R` along its third mode (Eq. (5)):
`M[i, j] = ∑ k : Fin K, T i j k`. -/
@[expose] def sumReduce3D {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) : Matrix (Fin I) (Fin J) R :=
  Matrix.of fun i j ↦ ∑ k : Fin K, T i j k

/-- Entrywise evaluation of `sumReduce3D`. -/
@[simp] theorem sumReduce3D_apply {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) (i : Fin I) (j : Fin J) :
    sumReduce3D T i j = ∑ k : Fin K, T i j k := rfl

/-- Additivity of `sumReduce3D`. -/
theorem sumReduce3D_add {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T₁ T₂ : Fin I → Fin J → Fin K → R) :
    sumReduce3D (T₁ + T₂) = sumReduce3D T₁ + sumReduce3D T₂ := by
  ext i j
  simp only [sumReduce3D_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]

/-- `sumReduce3D` agrees with `sumReduceToTwoModes` applied to `tensor3ToCoord T` keeping
modes `0` and `1`. -/
theorem sumReduce3D_eq_sumReduceToTwoModes {I J K : ℕ} {R : Type*} [CommSemiring R]
    (T : Fin I → Fin J → Fin K → R) :
    sumReduce3D T = sumReduceToTwoModes (tensor3ToCoord T) (by decide : (0 : Fin 3) ≠ 1) := by
  ext i j
  simp only [sumReduce3D_apply]
  let e : ((m : {m : Fin 3 // m ≠ 0 ∧ m ≠ 1}) → Fin (![I, J, K] m.1)) ≃ Fin K :=
    { toFun := fun rest ↦ rest ⟨2, by decide, by decide⟩
      invFun := fun k ⟨m, hm₀, hm₁⟩ ↦ by
        have hm₂ : m = 2 := by omega
        subst hm₂
        exact k
      left_inv := fun rest ↦ by
        ext ⟨m, hm₀, hm₁⟩
        have hm₂ : m = 2 := by omega
        subst hm₂
        rfl
      right_inv := fun _ ↦ rfl }
  refine (Fintype.sum_equiv e _ (fun k ↦ T i j k) fun rest ↦ ?_).symm
  simp only [tensor3ToCoord]
  rfl

/-- **Eqs. (9)–(10)** (Appendix, Section "Proof for 3-D Tensors"): if
`T i j k = ∑ t, a t i * b t j * c t k`, then `sumReduce3D T = ∑ t, γ t • vecMulVec (a t) (b t)`
where `γ t = ∑ k, c t k`. -/
theorem sumReduce3D_eq_sum_smul_vecMulVec {I J K r : ℕ} {R : Type*} [CommSemiring R]
    {T : Fin I → Fin J → Fin K → R} (a : Fin r → Fin I → R) (b : Fin r → Fin J → R)
    (c : Fin r → Fin K → R) (hT : ∀ i j k, T i j k = ∑ t : Fin r, a t i * b t j * c t k) :
    sumReduce3D T =
      ∑ t : Fin r, (∑ k : Fin K, c t k) • Matrix.vecMulVec (a t) (b t) := by
  ext i j
  simp only [sumReduce3D_apply, hT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Any 3-D CP decomposition of length `r` bounds `(sumReduce3D T).rank ≤ r`. -/
theorem rank_sumReduce3D_le_of_isCPDecomp3D {I J K r : ℕ} {R : Type*} [CommSemiring R]
    [StrongRankCondition R] {T : Fin I → Fin J → Fin K → R} (h : IsCPDecomp3D T r) :
    (sumReduce3D T).rank ≤ r := by
  rcases h with ⟨a, b, c, hT⟩
  rw [sumReduce3D_eq_sum_smul_vecMulVec a b c hT]
  exact Matrix.rank_sum_smul_vecMulVec_le _ a b

/-- **Claim 1 & Claim 2 (3-D rank bound)**: For `T : Fin I → Fin J → Fin K → ℝ` and
`M[i, j] = ∑ k, T i j k`, the matrix rank satisfies `M.rank ≤ cpRank3D T`. -/
theorem rank_sumReduce3D_le_cpRank3D {I J K : ℕ} (T : Fin I → Fin J → Fin K → ℝ) :
    (sumReduce3D T).rank ≤ cpRank3D T :=
  rank_sumReduce3D_le_of_isCPDecomp3D (isCPDecomp3D_cpRank3D T)

/-- Dimension upper bound for 3-D sum-reduction: `(sumReduce3D T).rank ≤ min I J`. -/
theorem rank_sumReduce3D_le_min {I J K : ℕ} (T : Fin I → Fin J → Fin K → ℝ) :
    (sumReduce3D T).rank ≤ min I J := by
  refine le_min ?_ ?_
  · simpa only [Fintype.card_fin] using Matrix.rank_le_card_height (sumReduce3D T)
  · simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (sumReduce3D T)

end ThreeD

/-! ### 4. Noisy regime & comparison with unfolding-based matricization (Appendix C.3) -/

section NoisyAndUnfolding

/-- In the noisy 3-D model `T_obs = T + N`, the sum-reduced matrix `M_obs = sumReduce3D (T + N)`
satisfies `rank(M_obs) ≤ min (min I J) (rank(M) + rank(M_noise))`. -/
theorem rank_sumReduce3D_add_le {I J K : ℕ} (T N : Fin I → Fin J → Fin K → ℝ) :
    (sumReduce3D (T + N)).rank ≤
      min (min I J) ((sumReduce3D T).rank + (sumReduce3D N).rank) := by
  refine le_min (rank_sumReduce3D_le_min (T + N)) ?_
  rw [sumReduce3D_add]
  exact Matrix.rank_add_le (sumReduce3D T) (sumReduce3D N)

/-- In the noisy N-D model `T_obs = T + N`, mode-`k` unfolding satisfies
`rank(U_obs) ≤ min (min (n k) (∏ j ≠ k, n j)) (rank(U) + rank(U_noise))`. -/
theorem rank_modeUnfold_add_le {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (T N : ((j : Fin d) → Fin (n j)) → ℝ) :
    (Matrix.modeUnfold k (T + N)).rank ≤
      min (min (n k) (∏ j : {j : Fin d // j ≠ k}, n j.1))
        ((Matrix.modeUnfold k T).rank + (Matrix.modeUnfold k N).rank) := by
  refine le_min (le_min ?_ ?_) ?_
  · simpa only [Fintype.card_fin] using
      Matrix.rank_le_card_height (Matrix.modeUnfold k (T + N))
  · simpa only [Fintype.card_pi, Fintype.card_fin] using
      Matrix.rank_le_card_width (Matrix.modeUnfold k (T + N))
  · have hadd : Matrix.modeUnfold k (T + N) = Matrix.modeUnfold k T + Matrix.modeUnfold k N := by
      ext i rest; simp
    rw [hadd]
    exact Matrix.rank_add_le (Matrix.modeUnfold k T) (Matrix.modeUnfold k N)

end NoisyAndUnfolding

/-! ### 5. Non-vacuity and strict-inequality witnesses (Appendix B.1 Discussion) -/

section Witnesses

/-- Non-vacuous equality witness (`R_M = R_T = 2`): on `Fin 2 → Fin 2 → Fin 2 → ℝ`, taking slice
`k = 0` to be the `2 × 2` identity matrix and slice `k = 1` to be `0` yields `cpRank3D T = 2` and
`(sumReduce3D T).rank = 2`. -/
theorem exists_rank_sumReduce3D_eq_cpRank3D :
    ∃ T : Fin 2 → Fin 2 → Fin 2 → ℝ, cpRank3D T = 2 ∧ (sumReduce3D T).rank = 2 := by
  let T : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun i j k ↦ if k = 0 ∧ i = j then 1 else 0
  have hM : sumReduce3D T = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have hrankM : (sumReduce3D T).rank = 2 := by
    rw [hM, Matrix.rank_one, Fintype.card_fin]
  have hcp_le : cpRank3D T ≤ 2 := by
    refine cpRank3D_le_of_isCPDecomp3D
      ⟨fun t i ↦ if t = i then 1 else 0,
       fun t j ↦ if t = j then 1 else 0,
       fun _ k ↦ if k = 0 then 1 else 0, fun i j k ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [T]
  have hcp_ge : 2 ≤ cpRank3D T :=
    calc
      2 = (sumReduce3D T).rank := hrankM.symm
      _ ≤ cpRank3D T := rank_sumReduce3D_le_cpRank3D T
  exact ⟨T, le_antisymm hcp_le hcp_ge, hrankM⟩

/-- Strict-inequality witness via zero scalar weight `γ_r = ∑ k, c r k = 0` (Appendix B.1):
a nonzero rank-1 tensor whose third-mode factor sums to `0` collapses to `sumReduce3D T = 0`. -/
theorem exists_rank_sumReduce3D_lt_of_zero_weight :
    ∃ T : Fin 2 → Fin 2 → Fin 2 → ℝ, T ≠ 0 ∧ cpRank3D T = 1 ∧ (sumReduce3D T).rank = 0 := by
  let T : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ k ↦ if k = 0 then 1 else -1
  have hne : T ≠ 0 := by
    intro h0
    have h := congrFun (congrFun (congrFun h0 0) 0) 0
    norm_num [T] at h
  have hM : sumReduce3D T = 0 := by
    ext i j
    simp [sumReduce3D_apply, Fin.sum_univ_two, T]
  have hrankM : (sumReduce3D T).rank = 0 := by rw [hM, Matrix.rank_zero]
  have hcp_le : cpRank3D T ≤ 1 := by
    refine cpRank3D_le_of_isCPDecomp3D
      ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ k ↦ if k = 0 then 1 else -1, fun i j k ↦ ?_⟩
    simp [T]
  have hcp_pos : 0 < cpRank3D T := by
    by_contra h0
    have hle : cpRank3D T = 0 := Nat.eq_zero_of_not_pos h0
    have hcoord0 : tensor3ToCoord T = 0 := Matrix.cpRank_eq_zero_iff.mp hle
    exact hne (by rw [← coordToTensor3_tensor3ToCoord T, hcoord0]; rfl)
  exact ⟨T, hne, le_antisymm hcp_le hcp_pos, hrankM⟩

/-- Strict-inequality witness via linear dependence of outer products (Appendix B.1):
`T = e₀ ⊗ e₀ ⊗ e₀ + e₀ ⊗ e₁ ⊗ e₁` has `cpRank3D T = 2` while
`sumReduce3D T = e₀ ⊗ (e₀ + e₁)` has rank `1 < 2`. -/
theorem exists_rank_sumReduce3D_lt_of_linear_dep :
    ∃ T : Fin 2 → Fin 2 → Fin 2 → ℝ, cpRank3D T = 2 ∧ (sumReduce3D T).rank = 1 := by
  let T : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun i j k ↦ if i = 0 ∧ j = k then 1 else 0
  have hM : sumReduce3D T = Matrix.vecMulVec ![1, 0] ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have hrankM : (sumReduce3D T).rank = 1 := by
    have hle : (sumReduce3D T).rank ≤ 1 := by
      rw [hM]
      simpa using Matrix.rank_sum_smul_vecMulVec_le (r := 1)
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 1])
    have hpos : 0 < (sumReduce3D T).rank := by
      by_contra h0
      have hbot : LinearMap.range (sumReduce3D T).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have hmem : ![1, 0] ∈ LinearMap.range (sumReduce3D T).mulVecLin := by
        refine ⟨![1, 0], ?_⟩
        rw [hM]
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      rw [hbot, Submodule.mem_bot] at hmem
      have h00 := congrFun hmem 0
      norm_num at h00
    omega
  have hcp_le : cpRank3D T ≤ 2 := by
    refine cpRank3D_le_of_isCPDecomp3D
      ⟨fun _ i ↦ if i = 0 then 1 else 0,
       fun t j ↦ if t = j then 1 else 0,
       fun t k ↦ if t = k then 1 else 0, fun i j k ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [T]
  have hcp_ge : 2 ≤ cpRank3D T := by
    by_contra hlt
    have hle1 : cpRank3D T ≤ 1 := by omega
    rcases (cpRank3D_le_iff T 1).mp hle1 with ⟨a, b, c, hT⟩
    have h000 : a 0 0 * b 0 0 * c 0 0 = 1 := by simpa [T] using (hT 0 0 0).symm
    have h011 : a 0 0 * b 0 1 * c 0 1 = 1 := by simpa [T] using (hT 0 1 1).symm
    have h001 : a 0 0 * b 0 0 * c 0 1 = 0 := by simpa [T] using (hT 0 0 1).symm
    have hmul : (a 0 0 * b 0 0 * c 0 1) * (a 0 0 * b 0 1 * c 0 0) =
        (a 0 0 * b 0 0 * c 0 0) * (a 0 0 * b 0 1 * c 0 1) := by ring
    rw [h000, h011, h001] at hmul
    norm_num at hmul
  exact ⟨T, le_antisymm hcp_le hcp_ge, hrankM⟩

end Witnesses

end Papers.fastrank_aistats
