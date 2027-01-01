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

public import Papers.quantum_learning_and_measurement.BlockLaboratory
public import Papers.quantum_learning_and_measurement.BlockStoppingBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An independent-argument extension of the physical calculation

At a terminal record, insert normalized trace factors for unused slots.
At a feedback branch, the extensions selected by the different children
fit together on the disjoint subsets of complete records. At a last
delivery, label the newly requested specimen by the current count.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  {Ω : Type v} {r k : ℕ}
  {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat M}
  [Nonempty B] [Nonempty P]

namespace Laboratory

theorem lifted (h : Laboratory r p c k E ρ) (hk : k ≤ r)
    (σ : Input (Slot.{v} r) B P → Mat M)
    (he : ∀ X, Device X → σ (fun _ => X) = ρ X) :
    ∃ (f : Readout Ω (Slot.{v} r) B P) (a : Ω → Finset (Slot.{v} r)),
      Stopped (fun _ => serial r) f a (pending r k) E σ ∧
      ∀ y ∈ E, (a y).card = c y ∧ ∀ X, Device X → (f y (fun _ => X)).re = p X y := by
  induction h with
  | @finish M _ _ k E ρ F pos complete charge born =>
    let f : Readout Ω (Slot.{v} r) B P := fun y x =>
      Registers.ignored (pending r k) x * Matrix.trace (F y * σ x)
    refine ⟨f, fun _ => univ \ pending r k,
      .finish F pos complete (fun _ _ => rfl) (fun _ _ _ => rfl), ?_⟩
    intro y hy
    refine ⟨(count_used hk).trans (charge y hy).symm, ?_⟩
    intro X hx
    unfold f
    rw [he X hx, ignored_one (fun _ _ => hx), one_mul, born y hy X hx]
  | @branch M N G _ _ _ _ _ k E ρ n label K complete next ih =>
    have h' (j : Fin n) := ih j hk (fun x => instrument (K j) (σ x))
      (fun X hx => by rw [he X hx])
    choose f a htree hread using h'
    refine ⟨fun y => f (label y) y, fun y => a (label y) y,
      .branch label K complete (fun j => ?_), ?_⟩
    · exact (htree j).congr
        (fun y hy => by rw [(mem_filter.mp hy).2])
        (fun y hy => by rw [(mem_filter.mp hy).2])
    · exact fun y hy => hread (label y) y (mem_filter.mpr ⟨hy, rfl⟩)
  | @final R _ _ k E ρ room next ih =>
    let i : Slot.{v} r := ULift.up ⟨k, room⟩
    obtain ⟨f, a, htree, hread⟩ := ih room (fun x => channel (x i) (σ x))
      (fun X hx => by rw [he X hx])
    rw [pending_next room] at htree
    refine ⟨f, a, .use i (by simp [pending, i]) ?_ htree, hread⟩
    intro _ _ j hj hij
    rw [mem_later]
    obtain ⟨j⟩ := j
    have hle : k ≤ j.val := (mem_filter.mp hj).2
    exact lt_of_le_of_ne hle fun h => hij (congrArg ULift.up (Fin.ext h))

variable [Fintype Ω]

/-- The actual Born law on deterministic X is all that is needed to build
the original block model, including its derivative analysis. -/
theorem realize {σ : Mat M} (hσ : 0 ≤ σ) (ht : Matrix.trace σ = 1)
    (h : Laboratory r p c 0 univ (fun _ => σ)) :
    ∃ b : BlockRun Ω (Slot.{v} r) B P M, (∀ y, (b.live y).card = c y) ∧
      ∀ y X, Device X → (b.readout y (fun _ => X)).re = p X y := by
  obtain ⟨f, a, htree, hread⟩ := h.lifted (Nat.zero_le _) (fun _ => σ) (fun _ _ => rfl)
  rw [pending_zero] at htree
  exact ⟨⟨fun _ => serial r, f, a, σ, hσ, ht, htree⟩, fun y => (hread y (mem_univ _)).1,
    fun y => (hread y (mem_univ _)).2⟩

end Laboratory
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
