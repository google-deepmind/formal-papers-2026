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

public import Papers.quantum_learning_and_measurement.LearnBridgePathEstimate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A time-partition certificate independent of the environment
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {u v δ ε : ℝ} {w : ℝ → ℝ}
open Set

/-- `budget` is given by `cost a * δ * (r-l) + 2*a * ∫ t in Ico l r, w t`. -/
def budget (a δ l r : ℝ) (w : ℝ → ℝ) :=
  cost a * δ * (r-l) + 2*a * ∫ t in Ico l r, w t

/-- Tracks in A time-partition certificate independent of the environment. -/
inductive Tracks (a : ℝ) (j : Fin 3) (f : ℝ → ℝ) :
    {l r : ℝ} → Path l r → ℝ → Prop
  | atom {l r x δ : ℝ} {w : ℝ → ℝ} (hl : l ≤ r) (hx : |x| ≤ 1)
      (hw : IntegrableOn w (Ico l r)) (he : ∀ t ∈ Ico l r, |x-f t| ≤ w t)
      (hr : r-l ≤ δ) (hδ : δ ≤ 1) :
      Tracks a j f (Path.pulse hl j hx) (budget a δ l r w)
  | append {l b r c d : ℝ} {p : Path l b} {q : Path b r}
      (hp : Tracks a j f p c) (hq : Tracks a j f q d) :
      Tracks a j f (p.append q) (c+d)
  | weaken {l r c d : ℝ} {p : Path l r} (hp : Tracks a j f p c) (hle : c ≤ d) :
      Tracks a j f p d

theorem Tracks.bound {P : Path l r} (hp : Tracks a j f P ε) (hf : Envelope f)
    (M : Bath E a) :
    ‖P.read M - channel (focus M j f) l r‖ ≤ ε := by
  induction hp with
  | atom hl hx hw he hr hδ => exact single_pulse M j hf hx hl hw he hr hδ
  | @append l b r c d p q _ _ hi hj =>
    have hg := focus_generator M j hf
    rw [Path.read, channel_comp hg p.ordered q.ordered]
    exact telescope (V := Action (Q E)) (A := p.read M) (B := channel (focus M j f) l b)
      (C := q.read M) (D := channel (focus M j f) b r) (p.bound M)
      (channel_norm hg (focus_skew _ _ _) q.ordered) hi hj
  | weaken _ h ihe => exact ihe.trans h

theorem budget_split (a δ : ℝ) (hl : l ≤ b) (hr : b ≤ r)
    (hw : IntegrableOn w (Ico l r)) :
    budget a δ l r w = budget a δ l b w + budget a δ b r w := by
  have h₁ := hw.mono_set (Ico_subset_Ico_right hr)
  have h₂ := hw.mono_set (Ico_subset_Ico_left hl)
  unfold budget
  rw [← Ico_union_Ico_eq_Ico hl hr, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico h₁ h₂]
  ring


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
