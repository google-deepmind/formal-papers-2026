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

public import Papers.quantum_learning_and_measurement.BlockSimulation
public import Papers.quantum_learning_and_measurement.BlockSurvey

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive reset protocols for physical multi-turn devices

A network comprises finitely many blocks. The full record of each block
may be used to select the next port tree. Only classical data pass to
the next block. Every opened specimen contributes one to the cost.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P]

variable {r : ℕ} {Ω : Type v} [Fintype Ω] {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ}
  {ε : ℝ} {Y : Ω → Mat (B × P)}
  {root : Stage P PUnit.{u + 1}}

omit [Fintype Ω] [Nonempty P] in
theorem Laboratory.distribution {M : Type u} [Fintype M] [DecidableEq M]
    {ρ : Mat (B × P) → Mat M} {k : ℕ} {E : Finset Ω}
    (h : Laboratory r p c k E ρ) {X : Mat (B × P)} (hx : Device X) (hp : 0 ≤ ρ X) :
    (∀ y ∈ E, 0 ≤ p X y) ∧ ∑ y ∈ E, p X y = (Matrix.trace (ρ X)).re := by
  induction h with
  | @finish M _ _ k E ρ F pos complete charge born =>
    constructor
    · intro y hy
      rw [born _ hy _ hx]
      exact (Complex.nonneg_iff.mp (Registers.trace_positive (pos y hy) hp)).1
    · rw [sum_congr (s₁ := E) rfl (fun y hy => born y hy X hx)]
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, complete, one_mul]
  | @branch M N G _ _ _ _ _ k E ρ n label K complete next ih =>
    have hh (b : Fin n) := ih b (instrument_positive (K b) hp)
    constructor
    · exact fun y hy => (hh (label y)).1 y (mem_filter.mpr ⟨hy, rfl⟩)
    · rw [← sum_fiberwise E label, sum_congr (s₁ := univ) rfl (fun b _ => (hh b).2)]
      rw [← Complex.re_sum, instrument_tp K complete]
  | final room next ih =>
    have hh := ih (channel_positive hx.1 hp)
    rw [channel_tp X hx] at hh
    exact hh

omit [Nonempty P] in
theorem Survey.distribution (h : Survey B P r p c) {X : Mat (B × P)} (hx : Device X) :
    (∀ y, 0 ≤ p X y) ∧ ∑ y, p X y = 1 := by
  induction h with
  | stop => simp
  | @step Ω _ M _ _ σ hσ ht p c block Γ _ f g next ih =>
    obtain ⟨hp, hs⟩ := block.distribution hx hσ
    rw [ht, Complex.one_re] at hs
    constructor
    · exact fun z => mul_nonneg (hp z.1 (mem_univ _)) ((ih z.1).1 z.2)
    · rw [Fintype.sum_sigma]
      refine Eq.trans ?_ hs
      exact sum_congr rfl fun y _ => by dsimp; rw [← Finset.mul_sum, (ih y).2, mul_one]

/-- Network in adaptive reset protocols for physical multi-turn devices. -/
inductive Network (B : Type u) [Fintype B] [DecidableEq B]
    {P : Type u} [Fintype P] [DecidableEq P] (root : Stage P PUnit.{u + 1}) (r : ℕ) :
    {Ω : Type v} → [Fintype Ω] → (Mat (B × P) → Ω → ℝ) → (Ω → ℕ) → Prop
  | stop : Network B root r (Ω := PUnit.{v+1}) (fun _ _ => 1) (fun _ => 0)
  | step {Ω : Type v} [Fintype Ω] {R : Type u} [Fintype R] [DecidableEq R]
      {σ : Mat (PUnit.{u+1} × R)} (hσ : 0 ≤ σ) (ht : Matrix.trace σ = 1)
      {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ}
      (block : PortTree root r p c .empty 0 univ (fun _ => σ))
      {Γ : Ω → Type v} [∀ y, Fintype (Γ y)]
      (f : ∀ y, Mat (B × P) → Γ y → ℝ) (g : ∀ y, Γ y → ℕ)
      (next : ∀ y, Network B root r (f y) (g y)) :
      Network B root r (Ω := Σ y, Γ y) (fun X z => p X z.1 * f z.1 X z.2)
        (fun z => c z.1 + g z.1 z.2)

namespace Network

omit [Nonempty B] [Nonempty P] in
theorem simulate (h : Network B root r p c) :
    ∃ a, Survey B P r p a ∧ ∀ y, a y ≤ c y := by
  induction h with
  | stop => exact ⟨_, .stop, fun _ => le_rfl⟩
  | step hσ ht block f g next ih =>
    obtain ⟨a, ha, hc⟩ := block.initial
    choose b hb hn using ih
    exact ⟨_, .step hσ ht ha f b hb, fun z => Nat.add_le_add (hc z.1) (hn z.1 z.2)⟩

omit [Nonempty P] in
theorem distribution (h : Network B root r p c) {X : Mat (B × P)} (hx : Device X) :
    (∀ y, 0 ≤ p X y) ∧ ∑ y, p X y = 1 := h.simulate.choose_spec.1.distribution hx

end Network
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
