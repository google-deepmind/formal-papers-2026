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

public import Papers.quantum_learning_and_measurement.ListQueries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Nonnegative slot weights and the resulting sequence
Only the scheduler sees all slots together. Each laboratory optimization
is on one slot, with the scalar query shared across the slots. -/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}
    {L : Menu B} (F : Local L) (O : Scheduler slots α) {s m l : ℕ}

/-- `level` is given by `selectAt (F.solve O) α s`. -/
def level (s : ℕ) := selectAt (F.solve O) α s
/-- `word` is given by `F.word O (level F O s)`. -/
def word (s : ℕ) := F.word O (level F O s)
/-- `controls` is given by `F.find (level F O s) i`. -/
def controls (s : ℕ) (i : slots (word F O s)) : B i := F.find (level F O s) i

lemma legal (s : ℕ) (i : slots (word F O s)) : controls F O s i ∈ L.K i :=
  F.mem _ _

/-- `value` is given by `(∑ i : I, L.x i (b i)) / (α + ∑ i : I, L.c i (b i))`. -/
def value (L : Menu B) (α : ℝ) (I : Finset ι) (b : ∀ i : I, B i) :=
  (∑ i : I, L.x i (b i)) / (α + ∑ i : I, L.c i (b i))

theorem score (s : ℕ) :
    value L α _ (controls F O s) = worth (F.solve O) α (level F O s) := by
  unfold value controls
  rw [Finset.sum_coe_sort _ (fun i => L.x i (F.find (level F O s) i)),
    Finset.sum_coe_sort _ (fun i => L.c i (F.find (level F O s) i))]
  rfl

theorem returned_bound (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m) (h : (m : ℝ) ≤ α * l)
    (w : Ω) (b : ∀ i : slots w, B i) (hb : ∀ i : slots w, b i ∈ L.K i) :
    0 ≤ value L α _ (controls F O (depth l)) ∧
    1024/1025 * value L 1 _ b ≤ value L α _ (controls F O (depth l)) := by
  rw [score]
  have hp : 0 ≤ ∑ i : slots w, L.c i (b i) :=
    Finset.sum_nonneg fun i _ => (L.bounds i _ (hb i)).1
  exact solve_price (F.solve O) hα hp
    (starting_scale _ h hα (F.cost O 0 hm)) (fun q _ => F.compare O q w b hb)

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
