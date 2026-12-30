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

public import Papers.quantum_learning_and_measurement.OrderClasses

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The three sharp intervals for the actual realizations and all normalized competitors
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology

variable {k : Type} [Fintype k] [DecidableEq k]

/-- `valuesOf` is given by `{p : ℝ | ∃ (m : ℕ) (E : Fin m → CM), Circuit Y E ∧ p = oneFisher E
phaseState phaseDerivative}`. -/
def valuesOf (Y : Matrix k Ix ℂ → Prop) :=
  {p : ℝ | ∃ (m : ℕ) (E : Fin m → CM), Circuit Y E ∧ p = oneFisher E phaseState phaseDerivative}

theorem compare_sets (raw reduced : Set CM) (Y : Matrix k Ix ℂ → Prop)
    (upper : ∀ {m} {E : Fin m → CM}, Realizes E raw → ∃ D, Simulates E D ∧ Realizes D reduced)
    (lower : ∀ ⦃F⦄, F ∈ reduced → ∃ B, Y B ∧ Bᴴ * B = F)
    (normal : ∀ ⦃B⦄, Y B → Bᴴ * B ∈ raw)
    (valid : ∀ ⦃F⦄, F ∈ raw → Normal F) :
    infoSet raw = infoSet reduced ∧ valuesOf Y = infoSet reduced := by
  have e₁ : infoSet raw ⊆ infoSet reduced := by
    rintro _ ⟨m,E,hE,hR,rfl⟩
    obtain ⟨D,hs,hd⟩ := upper (E:=E) ⟨hE,hR⟩
    exact ⟨m,D,hd.1,hd.2,(simulation_fisher hs).symm⟩
  have e₂ : infoSet reduced ⊆ valuesOf Y := by
    rintro _ ⟨m,E,hE,hR,rfl⟩
    exact ⟨m,E,realize_family reduced Y lower (fun _ h => valid (normal h)) ⟨hE,hR⟩,rfl⟩
  have e₃ : valuesOf Y ⊆ infoSet raw := by
    rintro _ ⟨m,E,⟨B,M,hB,hM,e⟩,rfl⟩
    obtain ⟨he,hs⟩ := total_effect hM e
    exact ⟨m,E,he,hs.symm ▸ normal hB,rfl⟩
  exact ⟨Set.Subset.antisymm e₁ (e₂.trans e₃),Set.Subset.antisymm (e₃.trans e₁) e₂⟩

theorem par_equal :
    infoSet parRaw = infoSet parSet ∧ valuesOf Parallel = infoSet parSet := by
  apply compare_sets
  · exact fun h => reduces_parallel h.1 h.2.1 h.2.2
  · exact @make_parallel
  · exact fun _ h => norm_parallel h
  · exact fun _ h => h.1

theorem fix_equal :
    infoSet fixRaw = infoSet fixSet ∧ valuesOf HasLast = infoSet fixSet := by
  apply compare_sets
  · exact fun h => reduces_fixed h.1 h.2.1 h.2.2
  · exact @make_last
  · exact fun _ h => norm_last h
  · exact fun _ h => h.1

theorem joint_equal :
    infoSet jointRaw = infoSet jointSet ∧ valuesOf HasChoice = infoSet jointSet := by
  apply compare_sets
  · exact fun h => reduces_joint h.1 h.2
  · exact @make_choice
  · exact fun _ h => norm_choice h
  · exact fun _ h => h

theorem three_calls :
    (2113401/1000000 < sSup (valuesOf Parallel) ∧ sSup (valuesOf Parallel) < 2113403/1000000) ∧
    (2177865/1000000 < sSup (valuesOf HasLast) ∧ sSup (valuesOf HasLast) < 2177869/1000000) ∧
    (2187460/1000000 < sSup (valuesOf HasChoice) ∧ sSup (valuesOf HasChoice) < 2187462/1000000) ∧
    sSup (valuesOf Parallel) = best parRaw ∧ sSup (valuesOf HasLast) = best fixRaw ∧
    sSup (valuesOf HasChoice) = best jointRaw := by
  unfold best
  rw [par_equal.2,fix_equal.2,joint_equal.2,par_equal.1,fix_equal.1,joint_equal.1]
  exact ⟨six.1,six.2.1,six.2.2,rfl,rfl,rfl⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
