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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitLab

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p : Eval n α} {q : α → Eval n β}


/-- `FiniteLaw` is given by `∃ (ι : Type) (_ : Fintype ι) (a : ι → α) (r : Mat n → ι → ℝ), (∀ X,
proc V X → (∀ i, 0 ≤ r X i) ∧ ∑ i, r X i = 1) ∧ ∀ X g, p X g = ∑ i, r X i * g (a i)`. -/
def FiniteLaw (V : Submodule ℝ (Mat n)) (p : Eval n α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → α) (r : Mat n → ι → ℝ),
    (∀ X, proc V X → (∀ i, 0 ≤ r X i) ∧ ∑ i, r X i = 1) ∧
    ∀ X g, p X g = ∑ i, r X i * g (a i)

omit [Nonempty n] [Fintype n] in
lemma FiniteLaw.bind (hp : FiniteLaw V p) (hq : ∀ a, FiniteLaw V (q a)) :
    FiniteLaw V (Fit.bind p q) := by
  obtain ⟨ι, fi, a, r, hr, he⟩ := hp
  choose κ fk b s hs he' using fun i => hq (a i)
  let : ∀ i, Fintype (κ i) := fk
  refine ⟨Σ i, κ i, inferInstance, fun x => b x.1 x.2,
    fun X x => r X x.1 * s x.1 X x.2, ?_, ?_⟩
  · intro X hx
    refine ⟨fun x => mul_nonneg ((hr X hx).1 x.1) ((hs x.1 X hx).1 x.2), ?_⟩
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,fun i => (hs i X hx).2,mul_one,(hr X hx).2]
  intro X g
  rw [Fit.bind,he,Fintype.sum_sigma]
  simp only [he', Finset.mul_sum,mul_assoc]

omit [Nonempty n] in
theorem Lab.finite (hp : Lab V R N p) : FiniteLaw V p := by
  induction hp with
  | pure a => exact ⟨Unit,inferInstance,fun _ => a,fun _ _ => 1,
      fun _ _ => ⟨fun _ => zero_le_one,by simp⟩,fun _ _ => by simp [ret]⟩
  | @single Ω _ H _ hp ht =>
    exact ⟨Ω,inferInstance,id,fun X i => rp (H i) X,fun _ => sample_law hp ht,fun _ _ => rfl⟩
  | @coherent m Z _ _ hz =>
    exact ⟨Bit,inferInstance,id,fun X i => prob (z Z X ^ m) i,
      fun _ hx => phase_law hz hx m,fun _ _ => rfl⟩
  | chain _ _ ih ih' => exact ih.bind ih'
  | cap _ _ ih => exact ih

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
