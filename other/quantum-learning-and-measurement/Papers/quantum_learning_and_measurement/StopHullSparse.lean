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

public import Papers.quantum_learning_and_measurement.StopHullSolve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Listing the maximizing masses in a single reverse pass

Each traversed edge creates one atom. The output is a list in descending
endpoint order. Vertices omitted by the hull receive mass zero. Using
the known first slope makes this pass independent of repeated slope
lookups in the piecewise description of the graph.
-/

namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] {A B s : ℕ → K} {i j n : ℕ} {xs : List ℕ}

/-- Abbreviation for `List (ℕ × K)`. -/
abbrev Atoms (K : Type*) := List (ℕ × K)

/-- `lookup` in listing the maximizing masses in a single reverse pass. -/
def lookup (u : ℕ) : Atoms K → K
  | [] => 0
  | (k,p) :: rest => if u + 1 = k then p else lookup u rest

/-- `capped` is given by `if u < j then r / s u else z`. -/
def capped (r z : K) (j : ℕ) (s : ℕ → K) (u : ℕ) :=
  if u < j then r / s u else z

/-- `diff` is given by `capped r z j s u ^ 2 - capped r z j s (u + 1) ^ 2`. -/
def diff (r z : K) (j : ℕ) (s : ℕ → K) (u : ℕ) :=
  capped r z j s u ^ 2 - capped r z j s (u + 1) ^ 2

theorem flat_lookup (r z t : K) (j u : ℕ) :
    lookup u [(j,(r/t)^2 - z^2)] = diff r z j (fun _ => t) u := by
  unfold diff capped
  rw [lookup, lookup]
  split_ifs <;> first | omega | rfl | ring

theorem join_lookup (hij : i < j) (r z t : K) (s : ℕ → K) (u : ℕ) :
    (if u + 1 = j then (r/t)^2 - z^2 else diff r (r/t) i s u) =
      diff r z j (join s i t) u := by
  unfold diff capped join
  split_ifs <;> first | omega | rfl | ring

variable [LinearOrder K]

/-- `emit` is given by `edge A B i j if front A j H < t then (j,(r/t)^2 - z^2) :: emit A B r (r/t)
i (spent A i j H t) xs else [(j,(r/front A j H)^2 - z^2)]`. -/
def emit (A B : ℕ → K) (r z : K) (j : ℕ) (H : K) : List ℕ → Atoms K
  | [] => [(j,(r/front A j H)^2 - z^2)]
  | i :: xs =>
    let t := edge A B i j
    if front A j H < t then
      (j,(r/t)^2 - z^2) :: emit A B r (r/t) i (spent A i j H t) xs
    else [(j,(r/front A j H)^2 - z^2)]

theorem emit_length (A B : ℕ → K) (r z : K) (j : ℕ) (H : K) (xs : List ℕ) :
    (emit A B r z j H xs).length = scanVisits A B j H xs := by
  induction xs generalizing j H z with
  | nil => rfl
  | cons i xs ih =>
    rw [emit, scanVisits]
    dsimp only
    split
    · rw [List.length_cons,ih]
    · rfl

theorem emit_lookup (hc : Chain A B j xs) (r z H : K) (u : ℕ) :
    lookup u (emit A B r z j H xs) = diff r z j (scan A B j H xs).slope u := by
  induction xs generalizing j H z with
  | nil => exact flat_lookup r z _ j u
  | cons i xs ih =>
    have hp : Chain A B i xs := hc.tail
    rw [emit, scan]
    dsimp only
    split
    · rw [lookup,ih hp]
      exact join_lookup hc.2.2.1 _ _ _ _ _
    · exact flat_lookup r z _ j u

theorem emit_top (hc : Chain A B j xs) (u : ℕ) :
    let f := scan A B j 0 xs
    lookup u (emit A B (f.slope 0) 0 j 0 xs) = law f.slope j u := by
  dsimp only
  rw [emit_lookup hc]
  rfl

/-- Exact value and sparse distribution, including the zero-width case. -/
def pack (A B : ℕ → K) (n : ℕ) : K × Atoms K :=
  let k := best B n
  match hull A B n with
  | [] => (B k, [(k,1)])
  | j :: xs =>
    let f := scan A B j 0 xs
    if f.value ≤ B k then (B k, [(k,1)])
    else (f.value,emit A B (f.slope 0) 0 j 0 xs)

variable [IsStrictOrderedRing K]

theorem pack_eq (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → K) (n : ℕ) :
    (pack A B n).1 = (solve A B n).value ∧
      ∀ u, lookup u (pack A B n).2 = (solve A B n).mass u := by
  have hp := (hull_spec h₀ ha B n).proper
  unfold solve pack
  cases he : hull A B n with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons j xs =>
    rw [he] at hp
    dsimp only
    split
    · exact ⟨rfl,fun _ => rfl⟩
    · exact ⟨rfl,emit_top hp⟩


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
