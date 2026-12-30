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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitDimension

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

variable {p j : ℕ} {u : ℝ}


variable {ε : ℝ} {L : Set (List ℕ)}

/-- `enough` is given by `⌈(multiplier ξ * p)^2 * w / ε^2⌉₊`. -/
def enough (p : ℕ) (ξ w ε : ℝ) : ℕ := ⌈(multiplier ξ * p)^2 * w / ε^2⌉₊

/-- `Success` is given by `∀ X, proc V X → P X (miss (fun W => distance V L X W.val ≤ ε)) ≤ δ`. -/
def Success (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (ε δ : ℝ)
    (P : Eval n (Model V)) : Prop :=
  ∀ X, proc V X → P X (miss (fun W => distance V L X W.val ≤ ε)) ≤ δ

lemma margin_le (hn : 0 < N) (he : 0 < ε) (hw : 0 ≤ w)
    (hu : enough p ξ w ε ≤ N) :
    margin p N ξ w ≤ ε := by
  apply (sq_le_sq₀ (margin_nonneg _ _ _ _) he.le).mp
  rw [margin,mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [enough,Nat.ceil_le,div_le_iff₀ (by positivity)] at hu
  linarith only [hu]

theorem sufficient (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (he : 0 < ε) :
    ∃ P : Eval n (Model V), Lab V R N P ∧
      ∀ (L : Set (List ℕ)) (w : ℝ), 0 ≤ w → Paths R L w →
        enough (dim V) ξ w ε ≤ N → Success V L ε (2*ξ) P := by
  obtain ⟨P,hp,h⟩ := simultaneous hv hn hr hξ hξ'
  refine ⟨P,hp,fun L w hw hl hu X hx => ?_⟩
  apply hp.improve hx _ (h X hx)
  intro W hW
  exact (hW L w hw hl).trans ((min_le_right _ _).trans (margin_le hn he hw hu))

theorem states_sufficient (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (hn : 0 < N) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (he : 0 < ε) :
    ∃ P : Eval n (Model (states n)), Lab (states n) 1 N P ∧
      ∀ (L : Set (List ℕ)) (w : ℝ), 0 ≤ w → (∀ l ∈ L, (l.sum:ℝ) ≤ w) →
        enough (dim (states n)) ξ w ε ≤ N → Success (states n) L ε ξ P := by
  obtain ⟨P,hp,h⟩ := states_only n hn hξ hξ'
  refine ⟨P,hp,fun L w hw hl hu X hx => ?_⟩
  apply hp.improve hx _ (h X hx)
  intro W hW
  exact (hW L w hw hl).trans ((min_le_right _ _).trans (margin_le hn he hw hu))

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
