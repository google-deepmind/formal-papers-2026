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

public import Papers.quantum_learning_and_measurement.StopBridgePhaseAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

/-- Fields of `Law` for the companion construction: `pos`, `total`. -/
structure Law (P : X → ℝ) : Prop where
  /-- `Law.pos` has type `∀ x, 0 ≤ P x`. -/
  pos : ∀ x, 0 ≤ P x
  /-- `Law.total` has type `∑ x, P x = 1`. -/
  total : ∑ x, P x = 1

/-- `Supported` is given by `∀ x, 0 < P x → 0 < Q x`. -/
def Supported (P Q : X → ℝ) := ∀ x, 0 < P x → 0 < Q x

/-- `summand` is given by `p * log (p/q) - p + q`. -/
def summand (p q : ℝ) := p * log (p/q) - p + q

theorem Law.le_one (hp : Law P) (x : X) : P x ≤ 1 := by
  rw [← hp.total]
  exact single_le_sum (fun i _ => hp.pos i) (mem_univ x)

theorem Law.some (hp : Law P) : ∃ x, 0 < P x := by
  by_contra! hh
  have h : ∑ x, P x ≤ 0 := sum_nonpos fun x _ => hh x
  rw [hp.total] at h
  linarith

theorem supported_finite (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) (hs : Supported P Q) :
    divergence P Q = ENNReal.ofReal (∑ x, summand (P x) (Q x)) := by
  simp only [divergence,summand,fun x => klTerm_finite (hp x) (hs x)]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ => klTerm_nonneg (hp x) (hq x) (hs x)).symm

theorem divergence_top {x : X} (hp : 0 < P x) (hq : Q x = 0) : divergence P Q = ⊤ := by
  apply top_unique
  have hh := single_le_sum (f:=fun i => klTerm (P i) (Q i))
    (fun _ _ => bot_le) (mem_univ x)
  rw [hq,klTerm_singular hp] at hh
  exact hh

omit [Fintype X] in
theorem support_failure (hq : ∀ x, 0 ≤ Q x) (hs : ¬ Supported P Q) :
    ∃ x, 0 < P x ∧ Q x = 0 := by
  unfold Supported at hs
  push Not at hs
  obtain ⟨x,hx,hx'⟩ := hs
  exact ⟨x,hx,le_antisymm hx' (hq x)⟩

theorem divergence_infinite (hq : ∀ x, 0 ≤ Q x) (hs : ¬ Supported P Q) :
    divergence P Q = ⊤ := by
  obtain ⟨x,hx,hx'⟩ := support_failure hq hs
  exact divergence_top hx hx'

theorem Law.nonnegative (hp : Law P) (hq : Law Q) (hs : Supported P Q) :
    0 ≤ ∑ x, P x * log (P x/Q x) :=
  divergence_nonneg hp.pos hq.pos hp.total hq.total hs

theorem Law.finite (hp : Law P) (hq : Law Q) (hs : Supported P Q) :
    divergence P Q = ENNReal.ofReal (∑ x, P x * log (P x/Q x)) :=
  divergence_eq hp.pos hq.pos hp.total hq.total hs

end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
