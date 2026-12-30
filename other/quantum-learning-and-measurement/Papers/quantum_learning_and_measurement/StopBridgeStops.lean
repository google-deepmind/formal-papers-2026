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

public import Papers.quantum_learning_and_measurement.StopBridgeAdaptiveLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
variable {A' : Mat (D × D) → Prop} {p : ℝ}

/-- Fields of `Stops` for the companion construction: `mass`, `pass`, `nonneg`, `included`,
`summable`, `subprob`, `certain`. -/
structure Stops (D : Type) [Fintype D] [DecidableEq D] where
  /-- `Stops.mass` has type `Mat (D × D) → ℕ → ℝ`. -/
  mass : Mat (D × D) → ℕ → ℝ
  /-- `Stops.pass` has type `Mat (D × D) → ℕ → ℝ`. -/
  pass : Mat (D × D) → ℕ → ℝ
  /-- `Stops.nonneg` has type `∀ J, Channel J → ∀ n, 0 ≤ pass J n`. -/
  nonneg : ∀ J, Channel J → ∀ n, 0 ≤ pass J n
  /-- `Stops.included` has type `∀ J, Channel J → ∀ n, pass J n ≤ mass J n`. -/
  included : ∀ J, Channel J → ∀ n, pass J n ≤ mass J n
  /-- `Stops.summable` has type `∀ J, Channel J → Summable (mass J)`. -/
  summable : ∀ J, Channel J → Summable (mass J)
  /-- `Stops.subprob` has type `∀ J, Channel J → ∑' n, mass J n ≤ 1`. -/
  subprob : ∀ J, Channel J → ∑' n, mass J n ≤ 1
  /-- `Stops.certain` has type `HasSum (mass (choiOp 1)) 1`. -/
  certain : HasSum (mass (choiOp 1)) 1

namespace Stops

variable (H : Stops D) {J : Mat (D × D)}

/-- `target` in the companion construction. -/
def target : Horizon where
  mass := H.mass (choiOp 1)
  pass := H.pass (choiOp 1)
  nonneg := H.nonneg _ (unitary_channel _ (by simp))
  included := H.included _ (unitary_channel _ (by simp))
  total := H.certain

/-- `rejection` is given by `∑' n, (H.mass J n - H.pass J n)`. -/
def rejection (J : Mat (D × D)) := ∑' n, (H.mass J n - H.pass J n)

/-- `approved` is given by `∑ n ∈ range (M+1), H.pass J n`. -/
def approved (M : ℕ) (J : Mat (D × D)) := ∑ n ∈ range (M+1), H.pass J n

/-- `remaining` is given by `1 - ∑ n ∈ range (M+1), H.mass J n`. -/
def remaining (M : ℕ) (J : Mat (D × D)) := 1 - ∑ n ∈ range (M+1), H.mass J n

/-- `charge` is given by `(∑ n ∈ range (M+1), n * H.mass J n) + M * H.remaining M J`. -/
def charge (M : ℕ) (J : Mat (D × D)) :=
  (∑ n ∈ range (M+1), n * H.mass J n) + M * H.remaining M J

/-- `Reliable` is given by `∀ J, A J → 1-η ≤ H.rejection J`. -/
def Reliable (A : Mat (D × D) → Prop) (η : ℝ) :=
  ∀ J, A J → 1-η ≤ H.rejection J

theorem pass_sum (hj : Channel J) : Summable (H.pass J) :=
  Summable.of_nonneg_of_le (H.nonneg _ hj) (H.included _ hj) (H.summable _ hj)

theorem remaining_nonneg (hj : Channel J) (M : ℕ) : 0 ≤ H.remaining M J := by
  have hp (n : ℕ) : 0 ≤ H.mass J n := (H.nonneg _ hj n).trans (H.included _ hj n)
  exact sub_nonneg.mpr (((H.summable _ hj).sum_le_tsum _ (fun n _ => hp n)).trans (H.subprob _ hj))

theorem truncated (hj : Channel J) (M : ℕ) :
    H.approved M J ≤ 1 - H.rejection J := by
  have hh := (H.pass_sum hj).sum_le_tsum (range (M+1)) (fun n _ => H.nonneg _ hj n)
  rw [approved,rejection,(H.summable _ hj).tsum_sub (H.pass_sum hj)]
  linarith only [hh,H.subprob _ hj]

theorem target_charge (M : ℕ) :
    H.charge M (choiOp 1) = H.target.consumed M := by
  let T := H.target
  have h := (T.consumed_summable M).tsum_sub (T.total.summable.mul_left (M:ℝ))
  rw [tsum_mul_left,T.total.tsum_eq,mul_one] at h
  rw [tsum_eq_sum (s:=range (M+1)) (fun n hn => by
    have hh := not_lt.mp (mt mem_range.mpr hn)
    rw [min_eq_right (by omega : M ≤ n),sub_self])] at h
  have he (n : ℕ) (hn : n ∈ range (M+1)) : (min n M:ℕ) = n :=
    min_eq_left (Nat.le_of_lt_succ (mem_range.mp hn))
  rw [sum_sub_distrib,← Finset.mul_sum,
    sum_congr rfl (fun n hn => congrArg (fun t : ℕ => (t:ℝ)*T.mass n) (he n hn))] at h
  change (∑ n ∈ range (M+1), n*T.mass n) + M*(1-∑ n ∈ range (M+1), T.mass n) =
    ∑' n, (min n M:ℕ)*T.mass n
  linarith only [h]

end Stops
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
