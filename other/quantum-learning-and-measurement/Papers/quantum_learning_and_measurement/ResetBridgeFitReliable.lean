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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitProjection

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : E} {a : Ω → E} {p : Eval n E}


omit [DecidableEq n] [Nonempty n] [Fintype n] in
lemma slots_le (V : Submodule ℝ (Mat n)) : (Fintype.card (Slots V) : ℝ) ≤ 2 * dim V := by
  rw [Fintype.card_fin]
  exact_mod_cast (show Design.slots (dim V) ≤ 2 * dim V from Nat.sub_le _ _)

omit [Nonempty n] in
theorem collect (hk : 0 < k) (p : Slots V → Eval n E) (hp : ∀ i, Lab V R N (p i)) :
    ∃ q : Eval n (Slots V → E), Lab V R (Fintype.card (Slots V)*(k*N)) q ∧
      ∀ X, proc V X → ∀ (a : Slots V → E) (s : ℝ), 0 ≤ s →
      (∀ i, Centered (p i X) (a i) ∧ p i X (risk (a i)) ≤ s) →
        q X (errors Finset.univ a) ≤ (2*dim V:ℝ) * s / k := by
  obtain ⟨q,hq,hg⟩ := gather_bound (fun i => (hp i).average k)
  refine ⟨q,hq,fun X hx a s hs h => ?_⟩
  have h₁ (i) : average (p i) k X (risk (a i)) ≤ s / k := by
    rw [(hp i).avg_risk hx (h i).1 hk]
    exact div_le_div_of_nonneg_right (h i).2 (Nat.cast_nonneg k)
  rw [mul_div_assoc]
  exact (hg X hx a _ h₁).trans (mul_le_mul_of_nonneg_right (slots_le V) (by positivity))

omit [Nonempty n] [InnerProductSpace ℝ E] in
theorem reliable {a : Mat n → ι → E} [Fintype ι] {s : Set (Mat n)}
    (hc : IsCompact s) (hne : s.Nonempty) (hs : ∀ X ∈ s, proc V X)
    (ha : ∀ i, Continuous fun X => a X i) {q : Eval n (ι → E)} (hq : Lab V R N q) :
    ∃ p : Eval n (Model V), Lab V R N p ∧
      ∀ X ∈ s, ∀ (G : Model V → Prop) (t ξ : ℝ), 0 < t →
      (∀ W : Model V, W.val ∈ s → errors Finset.univ (a X) (a W.val) ≤ 4*t → G W) →
      q X (errors Finset.univ (a X)) ≤ t * ξ → p X (miss G) ≤ ξ := by
  obtain ⟨Y,hy,he⟩ := project hc hne hs a ha
  refine ⟨mapped q Y,hq.map Y, fun X hx G t ξ ht h hq' => ?_⟩
  apply (hq.expectation (hs X hx)).markov (G := fun x => G (Y x)) (errors_nonneg _ _) ht _ hq'
  exact fun x h' => h (Y x) (hy x) ((he x X hx).trans (by linarith))

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
