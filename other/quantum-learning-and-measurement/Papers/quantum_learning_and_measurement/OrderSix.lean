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

public import Papers.quantum_learning_and_measurement.OrderFeasible

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict six-sided comparison of the information suprema in symmetry coordinates
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology

/-- `infoSet` is given by `{p : ℝ | ∃ (m : ℕ) (H : Fin m → CM), (∀ i, (H i).PosSemidef) ∧ (∑ i, H
i) ∈ S ∧ p = oneFisher H phaseState phaseDerivative}`. -/
def infoSet (S : Set CM) := {p : ℝ | ∃ (m : ℕ) (H : Fin m → CM),
    (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) ∈ S ∧ p = oneFisher H phaseState phaseDerivative}

/-- `best` is given by `sSup (infoSet S)`. -/
def best (S : Set CM) := sSup (infoSet S)

theorem interval (S : Set CM) (l u : ℝ) {F : QMatrix} {j U : ℚ}
    (hf : toC F ∈ S)
    (hl : ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC F ∧
      oneFisher H phaseState phaseDerivative = (j : ℝ) ∧
      l < oneFisher H phaseState phaseDerivative)
    (hu : (U : ℝ) < u)
    (hb : ∀ (m : ℕ) (H : Fin m → CM), (∀ i, (H i).PosSemidef) → (∑ i, H i) ∈ S →
      oneFisher H phaseState phaseDerivative ≤ (U : ℝ)) : l < best S ∧ best S < u := by
  have h₁ : ∀ p ∈ infoSet S, p ≤ (U : ℝ) := by
    rintro _ ⟨m,H,hh,hs,rfl⟩
    exact hb m H hh hs
  obtain ⟨H,hp,hs,_,h⟩ := hl
  have h₂ : oneFisher H phaseState phaseDerivative ∈ infoSet S :=
    ⟨8,H,hp,hs.symm ▸ hf,rfl⟩
  exact ⟨h.trans_le (le_csSup ⟨U,h₁⟩ h₂), lt_of_le_of_lt (csSup_le ⟨_,h₂⟩ h₁) hu⟩

theorem six :
    (2113401/1000000 < best parSet ∧ best parSet < 2113403/1000000) ∧
    (2177865/1000000 < best fixSet ∧ best fixSet < 2177869/1000000) ∧
    (2187460/1000000 < best jointSet ∧ best jointSet < 2187462/1000000) := by
  refine ⟨interval _ _ _ parallel_feasible parallel_lower strict_upper.1 ?_,?_,?_⟩
  · rintro m H hH ⟨a,b,q,h⟩
    exact parallel_upper hH q h
  · rw [show (2177865/1000000:ℝ) = 435573/200000 by norm_num]
    apply interval _ _ _ fixed_feasible fixed_lower strict_upper.2.1
    rintro m H hH ⟨a,b,c,t,q,h⟩
    exact fixed_upper hH q h
  · rw [show (2187460/1000000:ℝ) = 109373/50000 by norm_num]
    apply interval _ _ _ joint_feasible joint_lower strict_upper.2.2
    rintro m H hH ⟨a,b,t,q,h⟩
    exact joint_upper hH q h

theorem separated : best parSet < best fixSet ∧ best fixSet < best jointSet := by
  obtain ⟨⟨_,p⟩,⟨f,g⟩,⟨j,_⟩⟩ := six
  exact ⟨by linarith,by linarith⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
