/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeBestRank

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
open Phase.MemorySchedule

theorem tail_count (p j : ℕ) : (Phase.MemorySchedule.slice p j).card = p - j := by
  by_cases hj : j < p
  · have h : Phase.MemorySchedule.slice p j = Finset.Ici (⟨j,hj⟩ : Fin p) := by
      ext x
      simp only [Phase.MemorySchedule.slice,mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def]
    rw [h,Fin.card_Ici]
  have h : Phase.MemorySchedule.slice p j = ∅ := by
    ext x
    simp [Phase.MemorySchedule.slice]
    omega
  rw [h,Finset.card_empty,Nat.sub_eq_zero_of_le (le_of_not_gt hj)]

omit [DecidableEq b] in
theorem residual_lower {A : Matrix b a ℂ}
    (hA : (Aᴴ * A - (1 / 2 : ℂ) • (1 : Mat a)).PosSemidef) (j : ℕ) :
    ((Fintype.card a - j : ℕ) : ℝ) / 2 ≤ residual A j := by
  rw [residual,spectral_tail,← tail_count]
  refine le_trans (b:=∑ _i ∈ Phase.MemorySchedule.slice (Fintype.card a) j, (1/2 : ℝ))
    (by rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)) ?_
  apply Finset.sum_le_sum
  intro i _
  have h := ordered_lower hA (frame (ordered A) i)
  rwa [(frame _).norm_eq_one,one_pow,mul_one] at h

omit [Fintype ι] in
theorem Window.extend [Finite ι] {G : Mat ι} (hw : Window G) : Window (adjoinOne G) := by
  let _ := Fintype.ofFinite ι
  let e : Option ι ≃ ι ⊕ Unit := Equiv.optionEquivSumPUnit ι
  have he : (Matrix.fromBlocks G 0 0 (1 : Mat Unit)).submatrix e e = adjoinOne G := by
    ext (i|i) (j|j) <;> rfl
  rw [← he]
  exact (hw.sum one_window).reorder e.toEmbedding

omit [Fintype ι] in
theorem Window.external [Finite ι] {G : Mat ι} (hw : Window G)
    (a : Type) [DecidableEq a] :
    (adjoinOne G ⊗ₖ (1 : Mat a) - (1/2 : ℂ) • (1 : Mat (Option ι × a))).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have h := hw.extend.lower.kronecker (Matrix.PosSemidef.one (R:=ℂ) (n:=a))
  have he (A B : Mat (Option ι)) :
      (A-B) ⊗ₖ (1 : Mat a) = A ⊗ₖ (1 : Mat a) - B ⊗ₖ (1 : Mat a) := by
    ext i j
    simp [Matrix.kroneckerMap,sub_mul]
  rwa [he,Matrix.smul_kronecker,Matrix.one_kronecker_one] at h

/-- `deficit` is given by `residual (pack P W) j / Fintype.card a`. -/
def deficit (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) (j : ℕ) : ℝ :=
  residual (pack P W) j / Fintype.card a

omit [DecidableEq b] in
theorem pack_deficit {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}
    (hp : Pᴴ * P = 1) (hz : ∀ i, (W i)ᴴ * P = 0)
    (hg : ∀ i j, (W i)ᴴ * W j = G i j • (1 : Mat a)) (hw : Window G) (j : ℕ) :
    ((Fintype.card a * (Fintype.card ι + 1) - j : ℕ) : ℝ) /
      (2 * Fintype.card a) ≤ deficit P W j := by
  have ha : ((pack P W)ᴴ * pack P W - (1/2 : ℂ) • 1).PosSemidef := by
    rw [pack_gram hp hz hg]
    exact hw.external a
  have h := residual_lower ha j
  rw [Fintype.card_prod,Fintype.card_option,mul_comm] at h
  rw [deficit,← div_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
