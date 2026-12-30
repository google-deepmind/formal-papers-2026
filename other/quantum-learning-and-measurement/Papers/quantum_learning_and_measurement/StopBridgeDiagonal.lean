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

public import Papers.quantum_learning_and_measurement.StopBridgeEquipartition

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

/-- `pop` is given by `diagonal fun x => (w x : ℂ)`. -/
def pop (w : n → ℝ) : Mat n := diagonal fun x => (w x : ℂ)

/-- `purify` is given by `pop fun x => Real.sqrt (w x)`. -/
def purify (w : n → ℝ) : Mat n := pop fun x => Real.sqrt (w x)

theorem purify_eq {w : n → ℝ} (hw : ∀ x, 0 ≤ w x) :
    purify w * (purify w)ᴴ = pop w := by
  rw [purify,pop,pop,diagonal_conjTranspose,diagonal_mul_diagonal,
    diagonal_eq_diagonal_iff]
  intro x
  simp [← Complex.ofReal_mul,Real.mul_self_sqrt (hw x)]

theorem pop_trace (w : n → ℝ) : (pop w).trace = ((∑ x, w x : ℝ) : ℂ) := by
  simp [pop]

theorem pop_mul (w z : n → ℝ) : pop w * pop z = pop (fun x => w x * z x) := by
  simp [pop,diagonal_mul_diagonal]

omit [Fintype n] in
theorem pop_hermitian (w : n → ℝ) : (pop w).IsHermitian := by
  change (pop w)ᴴ = _
  rw [pop,diagonal_conjTranspose,diagonal_eq_diagonal_iff]
  intro x
  simp

variable (G : Groups n (Option ι)) (S : Simplex ι)

/-- `diagFamily` is given by `pop fun x => S.z (G.eqv x).1 i`. -/
def diagFamily (G : Groups n (Option ι)) (S : Simplex ι) (i : ι) : Mat n :=
  pop fun x => S.z (G.eqv x).1 i

omit [DecidableEq ι] in
theorem Groups.state (G : Groups n (Option ι)) :
    (pop G.w).trace = 1 ∧ (pop G.w).PosDef ∧ purify G.w * (purify G.w)ᴴ = pop G.w := by
  have hp (x : n) : 0 < G.w x := by
    have : Nonempty n := ⟨x⟩
    exact lt_of_lt_of_le (by positivity) (G.bounds x).1
  refine ⟨?_,Matrix.PosDef.diagonal (fun x => ?_),purify_eq (fun x => (hp x).le)⟩
  · have h := G.integral (fun _ => 1)
    have hn : (Fintype.card (Option ι) : ℝ) ≠ 0 := by positivity
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel₀ hn] at h
    rw [pop_trace,h,Complex.ofReal_one]
  rw [Complex.pos_iff]
  simp [hp x]

theorem diag_balance :
    ∑ i, diagFamily G S i * diagFamily G S i = (Fintype.card ι : ℂ) • (1 : Mat n) := by
  ext x y
  by_cases h : x = y
  · subst y
    simpa [diagFamily,pop,Matrix.sum_apply] using congrArg Complex.ofReal (S.length (G.eqv x).1)
  simp [diagFamily,pop,Matrix.sum_apply,h]

theorem diag_center (i : ι) : (pop G.w * diagFamily G S i).trace = 0 := by
  have h := G.integral (fun g => S.z g i)
  rw [S.mean,mul_zero] at h
  rw [diagFamily,pop_mul,pop_trace,h,Complex.ofReal_zero]

theorem diag_gram : gram (pop G.w) (diagFamily G S) = 1 := by
  ext i j
  have h := G.integral (fun g => S.z g i * S.z g j)
  have hn : (Fintype.card (Option ι) : ℝ) ≠ 0 := by positivity
  rw [S.second,← mul_assoc,inv_mul_cancel₀ hn,one_mul] at h
  simp only [gram,of_apply,diagFamily,pop_mul,pop_trace,h]
  simp [Matrix.one_apply,apply_ite Complex.ofReal]

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
