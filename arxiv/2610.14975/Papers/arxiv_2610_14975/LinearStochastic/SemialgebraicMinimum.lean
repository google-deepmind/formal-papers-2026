module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.MatrixSemialgebraic
public import Papers.arxiv_2610_14975.LinearStochastic.MinimumGraph

namespace Papers.arxiv_2610_14975

public section


noncomputable section
namespace LinearStochastic.SemialgebraicMinimum
open scoped Matrix.Norms.Frobenius
open MvPolynomial MatrixNormalization QuadraticMinimum SemialgebraicCoordinates
open RealQEFiniteProjection MatrixSemialgebraic
variable {n r m : ℕ}

/-- The disjoint index set for the entries of the n-by-n matrix P and the r-by-n matrix K. -/
abbrev PairIndex (n r : ℕ) := (Fin n × Fin n) ⊕ (Fin r × Fin n)

/-- The n-by-n matrix read from the P coordinates of a joint coordinate assignment. -/
@[expose]
def readP (u : PairIndex n r → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => u (.inl (i,j))
/-- The r-by-n matrix read from the K coordinates of a joint coordinate assignment. -/
@[expose]
def readK (u : PairIndex n r → ℝ) : Matrix (Fin r) (Fin n) ℝ := fun i j => u (.inr (i,j))
/-- The joint real coordinate assignment whose first block contains P and whose second block
contains K. -/
@[expose]
def encode (P : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin r) (Fin n) ℝ) : PairIndex n r → ℝ :=
  Sum.elim (fun ij => P ij.1 ij.2) (fun ij => K ij.1 ij.2)

theorem exists_pair_iff (R : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ → Prop) :
    (∃ u, R (readP u) (readK u)) ↔ ∃ P K, R P K := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨readP u,readK u,hu⟩
  · rintro ⟨P,K,h⟩
    exact ⟨encode P K,h⟩

/-- The matrix of polynomial indeterminates for the entries of P in the joint parameter space. -/
@[expose]
def pVariables : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2 ⊕ PairIndex n r) ℝ) :=
  fun i j => X (.inr (.inl (i,j)))
/-- The matrix of polynomial indeterminates for the entries of K in the joint parameter space. -/
@[expose]
def kVariables : Matrix (Fin r) (Fin n) (MvPolynomial (Fin 2 ⊕ PairIndex n r) ℝ) :=
  fun i j => X (.inr (.inr (i,j)))

theorem eval_pVariables (v : Fin 2 → ℝ) (u : PairIndex n r → ℝ) :
    (pVariables (n := n) (r := r)).map (MvPolynomial.eval (Sum.elim v u)) = readP u := by
  ext i j
  simp [pVariables,readP]

theorem eval_kVariables (v : Fin 2 → ℝ) (u : PairIndex n r → ℝ) :
    (kVariables (n := n) (r := r)).map (MvPolynomial.eval (Sum.elim v u)) = readK u := by
  ext i j
  simp [kVariables,readK]

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (C₀ : Fin m → Matrix (Fin n) (Fin n) ℝ) (D : Fin m → Matrix (Fin n) (Fin r) ℝ)

theorem isSemialgebraic_attainable_value : IsSemialgebraic {v : Fin 2 → ℝ |
    ∃ P K, Feasible A B C₀ D (v 0) P K ∧ matrixObjective (P,K) = v 1} := by
  have hf := isSemialgebraic_feasible A B C₀ D (X (.inl (0 : Fin 2))) pVariables kVariables
  have he := isSemialgebraic_eq (LMIPolynomial.objective (n := n) (r :=
    r) pVariables kVariables) (X (.inl (1 : Fin 2)))
  have h := exists_finite _ (hf.inter he)
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,MvPolynomial.eval_X,Sum.elim_inl,
    eval_pVariables,eval_kVariables,LMIPolynomial.eval_objective] at h
  convert h using 1
  ext v
  exact (exists_pair_iff (fun P K => Feasible A B C₀ D (v 0) P K ∧
    matrixObjective (P,K) = v 1)).symm

theorem isSemialgebraic_smaller_value : IsSemialgebraic {v : Fin 2 → ℝ |
    ∃ P K, Feasible A B C₀ D (v 0) P K ∧ matrixObjective (P,K) < v 1} := by
  have hf := isSemialgebraic_feasible A B C₀ D (X (.inl (0 : Fin 2))) pVariables kVariables
  have he := isSemialgebraic_lt (LMIPolynomial.objective (n := n) (r :=
    r) pVariables kVariables) (X (.inl (1 : Fin 2)))
  have h := exists_finite _ (hf.inter he)
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,MvPolynomial.eval_X,Sum.elim_inl,
    eval_pVariables,eval_kVariables,LMIPolynomial.eval_objective] at h
  convert h using 1
  ext v
  exact (exists_pair_iff (fun P K => Feasible A B C₀ D (v 0) P K ∧
    matrixObjective (P,K) < v 1)).symm

/-- The minimum graph is semialgebraic for the literal manuscript matrices and
Frobenius objective, using the fully proved real quantifier-elimination theorem. -/
theorem isSemialgebraic_minimum_graph
    (hfeas : ∀ ρ : Set.Ici (1 : ℝ), ∃ P K, Feasible A B C₀ D ρ P K) :
    IsSemialgebraic (rayGraph (MatrixValue.valueReal A B C₀ D hfeas)) := by
  have hr : IsSemialgebraic {v : Fin 2 → ℝ | 1 ≤ v 0} := by
    simpa only [map_one,MvPolynomial.eval_X] using
      isSemialgebraic_le (1 : MvPolynomial (Fin 2) ℝ) (X 0)
  have h := hr.inter ((isSemialgebraic_attainable_value A B C₀ D).inter
    (isSemialgebraic_smaller_value A B C₀ D).compl)
  convert h using 1
  ext v
  rw [MatrixValue.rayGraph_iff]
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_compl_iff]
  constructor
  · rintro ⟨hρ,P,K,hf,he,hn⟩
    exact ⟨hρ,⟨P,K,hf,he⟩,hn⟩
  · rintro ⟨hρ,⟨P,K,hf,he⟩,hn⟩
    exact ⟨hρ,P,K,hf,he,hn⟩

end LinearStochastic.SemialgebraicMinimum

end
end
end Papers.arxiv_2610_14975
