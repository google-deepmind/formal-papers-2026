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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first differing moment is cubic
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

theorem first_two (flag : Bool) :
    inner ℂ initial (merged flag initial) = 0 ∧
    inner ℂ (merged flag initial) (merged flag initial) = 1/4 := by
  constructor
  · cases flag <;> simp [merged,initial,(prepZ_apply _).1,(prepZ_apply _).2,
      early,fst_diag,snd_diag,fst_X,snd_X]
  rw [Spin.inner_apply]
  cases flag <;>
    norm_num [merged,initial,(prepZ_apply _).1,(prepZ_apply _).2,
      early,fst_diag,snd_diag,fst_X,snd_X,Complex.real_smul,map_ofNat,RCLike.inner_apply]

theorem cubic :
    inner ℂ (merged true initial) (merged true (merged true initial)) -
      inner ℂ (merged false initial) (merged false (merged false initial)) = 1/8 := by
  norm_num [merged,initial,(prepZ_apply _).1,(prepZ_apply _).2,
    early,fst_diag,snd_diag,fst_X,snd_X,Complex.real_smul,map_ofNat,RCLike.inner_apply]

/-- `letter` is given by `fun _ => 0`. -/
def letter (n : ℕ) : Letters n := fun _ => 0

theorem linear_word (hT : 0 < T) (flag : Bool) (x : Times 1)
    (hx : x ∈ timeCube T 1) :
    (single hT flag).evolve (letter 1) x = merged flag initial := by
  change (single hT flag).field 0 (x 0) initial = _
  rw [field hT flag (hx 0 (Set.mem_univ _))]

theorem square_word (hT : 0 < T) (flag : Bool) (x : Times 2)
    (hx : x ∈ timeCube T 2) :
    (single hT flag).evolve (letter 2) x = merged flag (merged flag initial) := by
  change (single hT flag).field 0 (x 1) ((single hT flag).field 0 (x 0) initial) = _
  rw [field hT flag (hx 0 (Set.mem_univ _)),field hT flag (hx 1 (Set.mem_univ _))]

theorem third (hT : 0 < T) (x : Times 1 × Times 2)
    (hx : x ∈ timeCube T 1 ×ˢ timeCube T 2) :
    (single hT true).moment (letter 1) (letter 2) x -
      (single hT false).moment (letter 1) (letter 2) x = 1/8 := by
  simp only [Bath.moment,linear_word hT _ _ hx.1,square_word hT _ _ hx.2,cubic]


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
