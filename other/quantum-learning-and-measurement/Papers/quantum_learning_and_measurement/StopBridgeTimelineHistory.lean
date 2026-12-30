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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineBellman

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
variable {l r : List ℕ}
/-- `after` is given by `{r | l ++ r ∈ F}`. -/
def after (F : Set (List ℕ)) (l : List ℕ) := {r | l ++ r ∈ F}

/-- `remaining` is given by `m - l.sum`. -/
def remaining (m : ℕ) (l : List ℕ) := m - l.sum

theorem rest (h : Family m F) (hl : (after F l).Nonempty) :
    Family (remaining m l) (after F l) := by
  refine ⟨hl,?_,fun r hr i hi => h.positive _ hr i (List.mem_append_right l hi)⟩
  intro r hr
  have ht := h.total _ hr
  rw [List.sum_append] at ht
  unfold remaining
  omega

theorem prefix_budget (h : Family m F) (hl : (after F l).Nonempty) : l.sum ≤ m := by
  obtain ⟨r,hr⟩ := hl
  have he := h.total _ hr
  rw [List.sum_append] at he
  omega

theorem eligible (h : Family m F) (hl : (after F l).Nonempty) :
    i ∈ possible (remaining m l) (after F l) ↔ ∃ r, l ++ i :: r ∈ F :=
  mem (rest h hl)

/-- `score` is given by `value a l.sum (remaining m l) (after F l) v`. -/
def score (a : ℕ → Gate E) (m : ℕ) (F : Set (List ℕ)) (v : E) (l : List ℕ) :=
  value a l.sum (remaining m l) (after F l) v

theorem done (h : Family m F) (hl : l ∈ F) : score a m F v l = 0 := by
  have hh := rest h (l:=l) ⟨[],by simpa only [after,Set.mem_ofPred_eq,List.append_nil]⟩
  have he : remaining m l = 0 := by rw [remaining,h.total _ hl,Nat.sub_self]
  rw [score,he]
  rw [he] at hh
  exact terminal hh

theorem child (a : ℕ → Gate E) (m : ℕ) (F : Set (List ℕ)) (v : E) (l : List ℕ) (i : ℕ) :
    score a m F v (l ++ [i]) = next a l.sum (remaining m l) (after F l) v i := by
  have he : after F (l ++ [i]) = suffixes (after F l) i := by
    ext r
    simp [after,suffixes]
  rw [score,next,he,remaining,remaining,List.sum_append,List.sum_singleton,Nat.sub_add_eq]

theorem at_history (a : ℕ → Gate E) (v : E) (h : Family m F)
    (hl : (after F l).Nonempty) (hu : l ∉ F) :
    IsGreatest (opportunities a l.sum (remaining m l) v (possible (remaining m l) (after F l))
      (fun i => score a m F v (l ++ [i]))) (score a m F v l) := by
  have hh := rest h hl
  have hm : 0 < remaining m l := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at hh
    have hh' : [] ∈ after F l := by rw [hh.empty]; simp
    exact hu (by simpa only [after,Set.mem_ofPred_eq,List.append_nil] using hh')
  simp_rw [child]
  exact bellman a l.sum v hh hm

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
