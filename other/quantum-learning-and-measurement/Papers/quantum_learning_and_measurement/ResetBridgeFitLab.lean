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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitQuadrature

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


/-- Abbreviation for `Mat n → (α → ℝ) → ℝ`. -/
abbrev Eval (n α : Type) := Mat n → (α → ℝ) → ℝ
/-- Abbreviation for `{X // proc V X}`. -/
abbrev Model (V : Submodule ℝ (Mat n)) := {X // proc V X}

/-- `ret` is given by `fun _ f => f a`. -/
def ret (a : α) : Eval n α := fun _ f => f a
/-- `mapped` is given by `fun X f => p X (fun a => f (g a))`. -/
def mapped (p : Eval n α) (g : α → β) : Eval n β := fun X f => p X (fun a => f (g a))
/-- `bind` is given by `fun X f => p X (fun a => q a X f)`. -/
def bind (p : Eval n α) (q : α → Eval n β) : Eval n β :=
  fun X f => p X (fun a => q a X f)
/-- `draw` is given by `fun X g => ∑ i, p X i * g i`. -/
def draw (p : Mat n → Ω → ℝ) : Eval n Ω := fun X g => ∑ i, p X i * g i
/-- `sample` is given by `draw (fun X i => rp (H i) X)`. -/
def sample (H : Ω → Mat n) := draw (fun X i => rp (H i) X)
/-- `phase` is given by `draw (fun X i => prob (z Z X ^ m) i)`. -/
def phase (m : ℕ) (Z : Mat n) := draw (fun X i => prob (z Z X ^ m) i)

/-- Lab in the companion construction. -/
inductive Lab (V : Submodule ℝ (Mat n)) (R : ℕ) : {α : Type} → ℕ → Eval n α → Prop
  | pure {α : Type} (a : α) : Lab V R 0 (ret a)
  | single {Ω : Type} [Fintype Ω] {H : Ω → Mat n} (hr : 0 < R)
      (hp : ∀ i, (H i).PosSemidef) (ht : tester V (∑ i, H i)) :
      Lab V R 1 (sample H)
  | coherent {m : ℕ} {Z : Mat n} (hm : 0 < m) (hr : m ≤ R) (hz : cross V Z) :
      Lab V R m (phase m Z)
  | chain {α β : Type} {N M : ℕ} {p : Eval n α} {q : α → Eval n β}
      (hp : Lab V R N p) (hq : ∀ a, Lab V R M (q a)) :
      Lab V R (N + M) (bind p q)
  | cap {α : Type} {N M : ℕ} {p : Eval n α}
      (hp : Lab V R N p) (h : N ≤ M) : Lab V R M p

variable {p : Eval n α} {q : α → Eval n β}

omit [Nonempty n] in
theorem Lab.map (hp : Lab V R N p) (g : α → β) : Lab V R N (mapped p g) :=
  Lab.chain (M := 0) (q := fun a => ret (g a)) hp (fun _ => .pure _)

omit [Nonempty n] in
theorem Lab.change (hp : Lab V R N p) (h : N = M) : Lab V R M p := hp.cap h.le

omit [Nonempty n] in
lemma sample_law (hp : ∀ i, (H i).PosSemidef) (ht : tester V (∑ i, H i))
    (hx : proc V X) :
    (∀ i, 0 ≤ rp (H i) X) ∧ ∑ i, rp (H i) X = 1 := by
  refine ⟨fun i => rp_nonneg (hp i) hx.1, ?_⟩
  simp only [rp_comm _ X, ← rp_sum, ht.rp_eq hx]

omit [Nonempty n] in
lemma phase_law (hz : cross V Z) (hx : proc V X) (m : ℕ) :
    (∀ i, 0 ≤ prob (z Z X ^ m) i) ∧ ∑ i, prob (z Z X ^ m) i = 1 := by
  exact ⟨prob_nonneg (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz.disk hx)),
    prob_sum _⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
