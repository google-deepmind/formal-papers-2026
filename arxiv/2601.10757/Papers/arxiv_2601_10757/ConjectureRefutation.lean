module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Rank Duality of
   Circulant Matrices from Primitive Roots", arXiv:2601.10757 (v1),
   https://arxiv.org/abs/2601.10757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10757.Defs
public import Papers.arxiv_2601_10757.ExamplesAndApplications
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FinCases

/-!
# Refutation of the Smith normal form conjecture

This module ports the verified `p = 23`, `g = 5` rank obstruction directly to the
primitive-root circulant and Smith-normal-form conjecture defined in
`Papers.arxiv_2601_10757.Defs` and `Papers.arxiv_2601_10757.ExamplesAndApplications`.

The obstruction is a linearly independent family of eleven vectors in the kernel of the
circulant reduced modulo `3`. Consequently its rank modulo `3` is at most `11`, whereas the
conjectured Smith diagonal has rank `12`. Integer unimodular equivalence preserves rank after
reduction modulo `3`, so the conjectured Smith normal form is impossible.

## Main declarations

- `twentyThreeRoot`: the primitive root `5` modulo `23`.
- `isPrimitiveRoot_five_mod_twentyThree`: verification that `5` has order `22`.
- `smithEquivalent`: integer unimodular matrix equivalence.
- `conjecturedDiagonal`: the diagonal predicted by the Smith-normal-form conjecture.
- `witnessCirculant`: the frozen `22 × 22` primitive-root circulant.
- `witness_circulant_kernel_certificate`: the eleven-vector kernel certificate.
- `not_smithEquivalent_primRootCirculantNat_twentyThree_five`: the concrete refutation.
- `not_smithNormalFormConjecture`: refutation of the universally quantified conjecture.
-/

@[expose] public section

namespace Papers.arxiv_2601_10757

open Finset Matrix

/-! ### Integer Smith equivalence and reduction modulo three -/
/-- Integer unimodular (Smith normal form) equivalence of square integer matrices: `A` and `B`
are equivalent when there exist square integer matrices `U`, `V` with unit determinants
(i.e. determinants `± 1`) such that `U * A * V = B`. -/
def smithEquivalent {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ U V : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = B
/-- The diagonal predicted for the Smith normal form of the primitive-root circulant at the odd
prime `p`: one entry `1`, followed by `(p - 1) / 2` copies of `p`, followed by zeros. -/
def conjecturedDiagonal (p : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ :=
  Matrix.diagonal fun j : Fin (p - 1) ↦
    if j.1 = 0 then 1 else if j.1 ≤ (p - 1) / 2 then (p : ℤ) else 0
/-- Entrywise reduction of an integer matrix modulo `3`. -/
def modThree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) (ZMod 3) :=
  A.map fun x ↦ (x : ZMod 3)
/-- Entrywise reduction of a natural-number matrix modulo `3`. -/
def modThreeNat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 3) :=
  A.map fun x ↦ (x : ZMod 3)
/-- The local Smith-normal-form conjecture is exactly the corresponding statement formulated
using `smithEquivalent` and `conjecturedDiagonal`. -/
theorem smithNormalFormConjecture_eq_smithEquivalent :
    smithNormalFormConjecture =
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ), IsPrimitiveRoot g (p - 1) →
        smithEquivalent ((primRootCirculantNat p g).map Nat.cast) (conjecturedDiagonal p) := by
  rw [smithNormalFormConjecture_def]
  apply propext
  simp only [smithEquivalent, conjecturedDiagonal, Matrix.isUnit_iff_isUnit_det]

/-- Reduction modulo `3` commutes with matrix multiplication. -/
theorem modThree_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    modThree (M * N) = modThree M * modThree N := by
  ext i j
  simp [modThree, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- The determinant of the reduction modulo `3` is the reduction of the determinant. -/
theorem modThree_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (modThree M).det = (M.det : ZMod 3) := by
  simpa [modThree] using
    (RingHom.map_det (Int.castRingHom (ZMod 3)) M).symm
/-- A unit integer matrix has unit determinant. -/
theorem isUnit_det_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsUnit M) :
    IsUnit M.det := by
  exact hM.map Matrix.detMonoidHom

/-- Reduction modulo `3` sends a unit integer matrix to a matrix with unit determinant. -/
theorem isUnit_modThree_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsUnit M) :
    IsUnit (modThree M).det := by
  rw [modThree_det]
  exact IsUnit.map (Int.castRingHom (ZMod 3)) (isUnit_det_of_isUnit hM)
/-- Integer unimodular equivalence preserves matrix rank after reduction modulo `3`. -/
theorem smithEquivalent_preserves_modThree_rank {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (h : smithEquivalent A B) : (modThree A).rank = (modThree B).rank := by
  rcases h with ⟨U, V, hU, hV, hUV⟩
  have hU' : IsUnit (modThree U).det := by
    rw [modThree_det]
    exact IsUnit.map (Int.castRingHom (ZMod 3)) hU
  have hV' : IsUnit (modThree V).det := by
    rw [modThree_det]
    exact IsUnit.map (Int.castRingHom (ZMod 3)) hV
  have hB : modThree B = modThree U * modThree A * modThree V := by
    rw [← hUV, modThree_mul, modThree_mul]
  rw [hB,
    Matrix.rank_mul_eq_left_of_isUnit_det (modThree V) (modThree U * modThree A) hV',
    Matrix.rank_mul_eq_right_of_isUnit_det (modThree U) (modThree A) hU']

/-- Reducing the integer cast of a natural-number matrix modulo `3` agrees with reducing its
natural-number entries directly. -/
theorem modThree_map_natCast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    modThree (A.map Nat.cast) = modThreeNat A := by
  ext i j
  simp [modThree, modThreeNat]

/-! ### The primitive root `5` modulo `23` -/
/-- The unit `5` in `ZMod 23`, with explicit inverse `14`. -/
def twentyThreeRoot : (ZMod 23)ˣ :=
  ⟨5, 14, by decide, by decide⟩

private theorem twentyThreeRoot_pow_one_ne_one : twentyThreeRoot ^ 1 ≠ 1 := by
  decide

private theorem twentyThreeRoot_pow_two_ne_one : twentyThreeRoot ^ 2 ≠ 1 := by
  decide

private theorem twentyThreeRoot_pow_eleven_ne_one : twentyThreeRoot ^ 11 ≠ 1 := by
  decide

private theorem twentyThreeRoot_pow_twenty_two_eq_one : twentyThreeRoot ^ 22 = 1 := by
  decide

private theorem orderOf_twentyThreeRoot_ne_of_pow_ne_one {n : ℕ}
    (h : twentyThreeRoot ^ n ≠ 1) : orderOf twentyThreeRoot ≠ n := by
  intro hn
  apply h
  rw [← orderOf_dvd_iff_pow_eq_one, hn]

private theorem dvd_twenty_two_eq {d : ℕ} (hd : d ∣ 22) (h1 : d ≠ 1) (h2 : d ≠ 2)
    (h11 : d ≠ 11) : d = 22 := by
  have hle : d ≤ 22 := Nat.le_of_dvd (by decide) hd
  have key : ∀ m ≤ 22, m ∣ 22 → m ≠ 1 → m ≠ 2 → m ≠ 11 → m = 22 := by decide
  exact key d hle hd h1 h2 h11

/-- The unit `5` is a primitive root modulo `23`, of order `22 = 23 - 1`. -/
theorem isPrimitiveRoot_five_mod_twentyThree : IsPrimitiveRoot twentyThreeRoot 22 := by
  have hdvd : orderOf twentyThreeRoot ∣ 22 :=
    orderOf_dvd_iff_pow_eq_one.mpr twentyThreeRoot_pow_twenty_two_eq_one
  have hord : orderOf twentyThreeRoot = 22 :=
    dvd_twenty_two_eq hdvd
      (orderOf_twentyThreeRoot_ne_of_pow_ne_one twentyThreeRoot_pow_one_ne_one)
      (orderOf_twentyThreeRoot_ne_of_pow_ne_one twentyThreeRoot_pow_two_ne_one)
      (orderOf_twentyThreeRoot_ne_of_pow_ne_one twentyThreeRoot_pow_eleven_ne_one)
  refine ⟨twentyThreeRoot_pow_twenty_two_eq_one, fun m hm ↦ ?_⟩
  rw [← hord]
  exact orderOf_dvd_iff_pow_eq_one.mpr hm

/-! ### The frozen witness circulant -/
/-- The frozen first row of the primitive-root circulant for `p = 23`, `g = 5`. -/
def witnessRow : Fin 22 → ℕ :=
  ![1, 5, 2, 10, 4, 20, 8, 17, 16, 11, 9, 22, 18, 21, 13, 19, 3, 15, 6, 7, 12, 14]
/-- The frozen `22 × 22` primitive-root circulant for `p = 23`, `g = 5`. -/
def witnessCirculant : Matrix (Fin 22) (Fin 22) ℕ :=
  Matrix.rowCirculant witnessRow

/-- The frozen witness row is the canonical primitive-root residue sequence at `p = 23`,
`g = 5`. -/
theorem witnessRow_eq_primRootSeq :
    witnessRow = primRootSeq 23 twentyThreeRoot := by
  ext j
  fin_cases j <;> decide

/-- The frozen witness circulant is exactly `primRootCirculantNat 23 twentyThreeRoot`. -/
theorem witnessCirculant_eq_primRootCirculantNat :
    witnessCirculant = primRootCirculantNat 23 twentyThreeRoot := by
  unfold witnessCirculant primRootCirculantNat
  rw [← witnessRow_eq_primRootSeq]

/-! ### Rank of the conjectured diagonal modulo three -/

private instance factPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem modThree_conjecturedDiagonal_eq_diagonal :
    modThree (conjecturedDiagonal 23) =
      Matrix.diagonal (fun i : Fin 22 ↦
        if i.1 = 0 then (1 : ZMod 3)
        else if i.1 ≤ (23 - 1) / 2 then ((23 : ℤ) : ZMod 3)
        else 0) := by
  ext i j
  simp [modThree, conjecturedDiagonal, Matrix.diagonal_apply]

/-- The conjectured `22 × 22` Smith diagonal has rank `12` modulo `3`. -/
theorem expected_witness_diagonal_rank_mod_three :
    (modThree (conjecturedDiagonal 23)).rank = 12 := by
  rw [modThree_conjecturedDiagonal_eq_diagonal, Matrix.rank_diagonal]
  decide

/-! ### Eleven-vector kernel certificate -/

private def kernelCoeff : Fin 12 → ZMod 3 :=
  ![2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1]

private def kernelVector (i : Fin 11) (j : Fin 22) : ZMod 3 :=
  if h : i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 11 then
    kernelCoeff ⟨j.1 - i.1, by omega⟩
  else 0

private theorem kernelVector_mulVec_eq_zero :
    ∀ i : Fin 11, (modThreeNat witnessCirculant).mulVec (kernelVector i) = 0 := by
  decide

private theorem kernelVector_linearIndependent :
    LinearIndependent (ZMod 3) kernelVector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoord : ∀ j : Fin 11,
      (∀ k : Fin 11, j.1 < k.1 → c k = 0) → c j = 0 := by
    intro j hhigher
    let p : Fin 22 := ⟨j.1 + 11, by omega⟩
    have hsum : (∑ k : Fin 11, c k • kernelVector k) p = c j := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · have hp : j.1 ≤ p.1 ∧ p.1 ≤ j.1 + 11 := by
          dsimp [p]
          omega
        simp only [kernelVector, hp, and_self, ↓reduceDIte]
        have hidx : (⟨p.1 - j.1, by omega⟩ : Fin 12) = 11 := by
          ext
          dsimp [p]
          omega
        rw [hidx]
        have hcoeff : kernelCoeff (11 : Fin 12) = 1 := by decide
        rw [hcoeff, mul_one]
      · intro k _ hkj
        by_cases hk : k.1 < j.1
        · have hnot : ¬(k.1 ≤ p.1 ∧ p.1 ≤ k.1 + 11) := by
            dsimp [p]
            omega
          have hz : kernelVector k p = 0 := by
            simp only [kernelVector, hnot, ↓reduceDIte]
          rw [hz, mul_zero]
        · have hgt : j.1 < k.1 := by
            have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
            omega
          rw [hhigher k hgt, zero_mul]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hzero := congr_fun hc p
    rw [hsum] at hzero
    simpa using hzero
  have hdown : ∀ n : ℕ, ∀ j : Fin 11, 10 - j.1 ≤ n → c j = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      apply hcoord j
      intro k hk
      omega
    | succ n ih =>
      intro j hj
      apply hcoord j
      intro k hk
      apply ih k
      omega
  exact hdown 10 i (by omega)

private theorem witness_rank_le_eleven :
    (modThreeNat witnessCirculant).rank ≤ 11 := by
  let A := modThreeNat witnessCirculant
  let f := A.mulVecLin
  have hzero : ∀ i : Fin 11, f (kernelVector i) = 0 := by
    intro i
    exact kernelVector_mulVec_eq_zero i
  let w : Fin 11 → f.ker := fun i ↦ ⟨kernelVector i, hzero i⟩
  have hwcomp : f.ker.subtype ∘ w = kernelVector := by
    funext i
    rfl
  have hw : LinearIndependent (ZMod 3) w :=
    LinearIndependent.of_comp f.ker.subtype (by
      rw [hwcomp]
      exact kernelVector_linearIndependent)
  have hcard : 11 ≤ Module.finrank (ZMod 3) f.ker := by
    have h := hw.fintype_card_le_finrank
    simpa using h
  have hnullity := LinearMap.finrank_range_add_finrank_ker f
  have hdim : Module.finrank (ZMod 3) (Fin 22 → ZMod 3) = 22 := by
    simp
  have hrank : A.rank = Module.finrank (ZMod 3) f.range := by
    dsimp only [f]
    rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
  change A.rank ≤ 11
  omega

/-- Kernel certificate for the counterexample: the reduction modulo `3` annihilates a linearly
independent family of eleven vectors, and therefore has rank at most `11`. -/
theorem witness_circulant_kernel_certificate :
    (∃ v : Fin 11 → Fin 22 → ZMod 3,
      LinearIndependent (ZMod 3) v ∧
        ∀ i, (modThreeNat witnessCirculant).mulVec (v i) = 0) ∧
    (modThreeNat witnessCirculant).rank ≤ 11 := by
  exact ⟨⟨kernelVector, kernelVector_linearIndependent, kernelVector_mulVec_eq_zero⟩,
    witness_rank_le_eleven⟩

/-! ### Refutation -/

/-- The primitive-root circulant at `p = 23`, `g = 5` is not integer-unimodularly equivalent to
the diagonal predicted by the Smith-normal-form conjecture. -/
theorem not_smithEquivalent_primRootCirculantNat_twentyThree_five :
    ¬ smithEquivalent ((primRootCirculantNat 23 twentyThreeRoot).map Nat.cast)
        (conjecturedDiagonal 23) := by
  intro h
  have hrank := smithEquivalent_preserves_modThree_rank
    ((primRootCirculantNat 23 twentyThreeRoot).map Nat.cast) (conjecturedDiagonal 23) h
  rw [modThree_map_natCast, ← witnessCirculant_eq_primRootCirculantNat] at hrank
  have hdiag := expected_witness_diagonal_rank_mod_three
  have hcirc := witness_circulant_kernel_certificate.2
  omega
/-- The verified `p = 23`, `g = 5` counterexample refutes the universally quantified Smith
normal form conjecture for primitive-root circulants. -/
theorem not_smithNormalFormConjecture : ¬ smithNormalFormConjecture := by
  intro h
  rw [smithNormalFormConjecture_eq_smithEquivalent] at h
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h23 := h 23 (by decide) twentyThreeRoot isPrimitiveRoot_five_mod_twentyThree
  exact not_smithEquivalent_primRootCirculantNat_twentyThree_five h23

end Papers.arxiv_2601_10757
