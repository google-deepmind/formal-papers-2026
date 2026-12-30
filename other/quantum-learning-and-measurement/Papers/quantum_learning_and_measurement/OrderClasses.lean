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

public import Papers.quantum_learning_and_measurement.OrderExecute
public import Papers.quantum_learning_and_measurement.OrderNormalization

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realization of an entire observation law from a prescribed total
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology

variable {k Ω : Type} [Fintype k] [DecidableEq k] [Fintype Ω]
    {E : Ω → CM} {B : Matrix k Ix ℂ} {M : Ω → Mat k}

/-- `parRaw` is given by `{F | Normal F ∧ Diag F}`. -/
def parRaw : Set CM := {F | Normal F ∧ Diag F}
/-- `fixRaw` is given by `{F | Normal F ∧ Last F}`. -/
def fixRaw : Set CM := {F | Normal F ∧ Last F}
/-- `jointRaw` is given by `{F | Normal F}`. -/
def jointRaw : Set CM := {F | Normal F}

/-- `Circuit` is given by `∃ B M, Y B ∧ Observable M ∧ ∀ y, Bᴴ * M y * B = E y`. -/
def Circuit (Y : Matrix k Ix ℂ → Prop) (E : Ω → CM) :=
  ∃ B M, Y B ∧ Observable M ∧ ∀ y, Bᴴ * M y * B = E y

theorem total_effect (h : Observable M) (he : ∀ y, Bᴴ * M y * B = E y) :
    (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = Bᴴ * B := by
  have h' : E = fun y => Bᴴ * M y * B := funext fun y => (he y).symm
  rw [h']
  refine ⟨fun y => (h.1 y).conjTranspose_mul_mul_same B,?_⟩
  rw [← Matrix.sum_mul, ← Matrix.mul_sum,h.2,Matrix.mul_one]

theorem normalized_nonempty (n : Normal (∑ i, E i)) : Nonempty Ω := by
  by_contra! h
  have e := (normal_iff _).mp n 0 0 0 (by simp) (by simp) (by simp)
  simp [eval3] at e

theorem realize_family (S : Set CM) (Y : Matrix k Ix ℂ → Prop)
    (h : ∀ ⦃F⦄, F ∈ S → ∃ B, Y B ∧ Bᴴ * B = F)
    (q : ∀ ⦃B⦄, Y B → Normal (Bᴴ * B))
    (he : Realizes E S) : Circuit Y E := by
  obtain ⟨B,hB,hg⟩ := h he.2
  have hn := q hB
  rw [hg] at hn
  have := normalized_nonempty hn
  obtain ⟨M,hM,he⟩ := realize_split he.1 hg
  exact ⟨B,M,hB,hM,he⟩

theorem full_output {Y : Matrix k Ix ℂ → Prop} (c : Circuit Y E) :
    ∃ B M, Y B ∧ Observable M ∧ ∀ y (x z w : ℂ),
      (M y * (B * state3 x z w * Bᴴ)).trace = eval3 (E y) x z w := by
  obtain ⟨B,M,hB,hM,e⟩ := c
  exact ⟨B,M,hB,hM,fun y x z w => by rw [effect_output,e,eval3]⟩

theorem simulate_choices (he : Realizes E jointRaw) :
    ∃ D, Simulates E D ∧ Circuit HasChoice D := by
  obtain ⟨D,hs,hd⟩ := reduces_joint he.1 he.2
  exact ⟨D,hs,realize_family _ _ @make_choice (fun _ h => norm_choice h) hd⟩

theorem simulate_last (he : Realizes E fixRaw) :
    ∃ D, Simulates E D ∧ Circuit HasLast D := by
  obtain ⟨D,hs,hd⟩ := reduces_fixed he.1 he.2.1 he.2.2
  exact ⟨D,hs,realize_family _ _ @make_last (fun _ h => (norm_last h).1) hd⟩

theorem simulate_parallel (he : Realizes E parRaw) :
    ∃ D, Simulates E D ∧ Circuit Parallel D := by
  obtain ⟨D,hs,hd⟩ := reduces_parallel he.1 he.2.1 he.2.2
  exact ⟨D,hs,realize_family _ _ @make_parallel (fun _ h => (norm_parallel h).1) hd⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
