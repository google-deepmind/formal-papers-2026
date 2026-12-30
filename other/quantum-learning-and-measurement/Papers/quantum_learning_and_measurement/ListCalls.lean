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

public import Papers.quantum_learning_and_measurement.ListPhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Counting actual weighted-sum selections
Store each returned sequence with its query. Computing its realized score
needs the local settings but no second call to the weighted-sum optimizer.
The following trace gives one query per update, including a rejected update.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}
    {L : Menu B} (F : Local L) (O : Scheduler slots α)

/-- `cached` is given by `(q,O.pick (F.weight q))`. -/
def cached (q : ℝ) : ℝ × Ω := (q,O.pick (F.weight q))

/-- `merit` is given by `value L α (slots a.2) (fun i => F.find a.1 i)`. -/
def merit (slots : Ω → Finset ι) (α : ℝ) (a : ℝ × Ω) :=
  value L α (slots a.2) (fun i => F.find a.1 i)

lemma cache_value (q : ℝ) :
    merit F slots α (cached F O q) = worth (F.solve O) α q := by
  change value L α (slots (F.word O q)) (fun i => F.find q i) = _
  unfold value
  rw [Finset.sum_coe_sort _ (fun i => L.x i (F.find q i)),
      Finset.sum_coe_sort _ (fun i => L.c i (F.find q i))]
  rfl

/-- Schedule in the companion construction. -/
inductive Schedule (F : Local L) (O : Scheduler slots α) :
    ℕ → ℝ × Ω → List (ℝ × Ω) → ℝ × Ω → Prop where
  | stop (a : ℝ × Ω) : Schedule F O 0 a [] a
  | step (k : ℕ) (a b c : ℝ × Ω) (rest : List (ℝ × Ω))
      (query : b.1 = magnify k * merit F slots α a)
      (answer : b.2 = O.pick (F.weight b.1))
      (follow : Schedule F O k (if b.1 ≤ merit F slots α b then b else a) rest c) :
      Schedule F O (k+1) a (b :: rest) c

theorem cached_trace (s : ℕ) (q : ℝ) :
    ∃ log, Schedule F O s (cached F O q) log
      (cached F O (refineAt (F.solve O) α s q)) ∧ log.length = s := by
  induction s generalizing q with
  | zero => exact ⟨[],.stop _,rfl⟩
  | succ k ih =>
    let z := magnify k * worth (F.solve O) α q
    let next := if z ≤ worth (F.solve O) α z then z else q
    obtain ⟨log,hr,hlen⟩ := ih next
    have he : (if (cached F O z).1 ≤ merit F slots α (cached F O z)
        then cached F O z else cached F O q) = cached F O next := by
      rw [cache_value]
      unfold next
      change (if z ≤ _ then _ else _) = _
      split <;> rfl
    refine ⟨cached F O z :: log,.step k _ _ _ log ?_ rfl ?_,by simp [hlen]⟩
    · rw [cache_value]
      rfl
    · rw [he]
      exact hr

theorem all_queries (s : ℕ) :
    ∃ log, Schedule F O s (cached F O 0) log (level F O s, word F O s) ∧
      (cached F O 0 :: log).length = s+1 ∧
      merit F slots α (level F O s, word F O s) = value L α _ (controls F O s) := by
  obtain ⟨log,h,hl⟩ := cached_trace F O s 0
  exact ⟨log,h,by simp [hl],rfl⟩

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
