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

public import Papers.quantum_learning_and_measurement.StopBridgeIntervalsFull

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

/-- `annotated` is given by `ls.flatMap (fun a => List.replicate a p ++ [k])`. -/
def annotated (p k : ℕ) (ls : List ℕ) : List ℕ :=
  ls.flatMap (fun a => List.replicate a p ++ [k])

/-- A list of the numbers of consecutive full cuts between small
registers. An empty run means two consecutive small registers. -/
def cuts (p k : ℕ) : List ℕ → List ℕ
  | [] => []
  | j::ls => List.replicate j p ++ (if ls = [] then [] else k::cuts p k ls)

theorem cuts_single (p k g : ℕ) : cuts p k [g] = List.replicate g p := by simp [cuts]
theorem cuts_cons (p k g a : ℕ) (ls : List ℕ) :
    cuts p k (g::a::ls) = List.replicate g p ++ k :: cuts p k (a::ls) := by
  rw [cuts,ite_eq_right (by simp)]

theorem annotated_last (hl : ls ≠ []) (p k : ℕ) : annotated p k ls = cuts p k ls ++ [k] := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    rw [annotated,List.flatMap_cons,← annotated]
    cases ls with
    | nil => simp [cuts_single,annotated]
    | cons b ls =>
      rw [cuts_cons,ih (by simp)]
      simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem annotated_length (p k : ℕ) (ls : List ℕ) :
    (annotated p k ls).length = ls.sum + ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [annotated,List.flatMap_cons,← annotated,List.length_append,List.length_append,
      List.length_replicate,List.length_singleton,ih,List.sum_cons,List.length_cons]
    omega

theorem cuts_length (hl : ls ≠ []) (p k : ℕ) :
    (cuts p k ls).length+1 = ls.sum+ls.length := by
  have h := annotated_length p k ls
  rwa [annotated_last hl,List.length_append,List.length_singleton] at h

theorem annotated_info {c : Counter p} (hp : 0 < p) (hk : k ≤ p) (hc : Flat c k)
    (hu : 0 ≤ u) (he : c.info = p * u ^ 2) (ls : List ℕ) :
    (c.run (annotated p k ls)).info = p*(walk (ratio p k) u ls)^2 := by
  induction ls generalizing c u with
  | nil => exact he
  | cons a ls ih =>
    rw [annotated,List.flatMap_cons,← annotated,Counter.run_append,Counter.run_last,walk_cons]
    exact ih (interval_flat hc hk a) (stretch_nonneg _ _ _) (interval_scaled hc hk hp hu he a)

theorem mapped (hp : 0 < p) (hk : k ≤ p) (hl : ls ≠ []) :
    precision p (cuts p k ls) = p*(walk (ratio p k) 0 ls)^2 := by
  have h := annotated_info hp hk (initial_flat p k) (u:=0) le_rfl
    (by simp [Counter.initial]) ls
  rw [annotated_last hl,← counter,final_info] at h
  exact h

theorem packed_cuts (p k g s : ℕ) :
    cuts p k (g::List.replicate s 0) = List.replicate g p ++ List.replicate s k := by
  induction s generalizing g with
  | zero => simp [cuts_single]
  | succ s ih =>
    rw [List.replicate_succ,cuts_cons,ih 0,List.replicate_succ,List.replicate_zero,
      List.nil_append]

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
