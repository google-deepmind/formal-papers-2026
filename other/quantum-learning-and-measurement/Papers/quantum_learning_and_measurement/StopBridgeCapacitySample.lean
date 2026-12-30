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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacitySpan

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {W : Submodule ℝ (Θ → ℝ)}
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
/-- `Width` is given by `∀ i, M.events.good i → Nonempty (M.system i).X ∧ Fintype.card (M.system
i).X ≤ k + 1`. -/
def Width (M : Report (Entry D A)) (k : ℕ) :=
  ∀ i, M.events.good i → Nonempty (M.system i).X ∧ Fintype.card (M.system i).X ≤ k + 1

/-- `Allowed` is given by `Admissible M.effect`. -/
def Allowed (M : Report (Entry D A)) := Admissible M.effect

theorem integrable (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (hx : ∀ θ, (X θ).PosSemidef) (hm : M.Measurable Q)
    (h : ∀ i, M.events.good i → Plan f Ω ks (evaluated f X (M.map i)) (Q i))
    (y : Ω) (θ : Θ) : Integrable (fun i => Q i y θ) M.events.mass := by
  have hi := (pairMap (source (f θ) (X θ))).toContinuousLinearMap.integrable_comp M.integrable
  refine hi.mono' (hm y θ) ?_
  filter_upwards [M.events.full] with i hi
  change ‖Q i y θ‖ ≤ rp (source (f θ) (X θ)) ((M.map i).pull 1)
  rw [rp_comm,rp,← (M.map i).trace_push]
  exact ((h i hi).distribution hu (evaluated_psd _ hx)).dom y θ

theorem sample (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (hx : ∀ θ, (X θ).PosSemidef) (hm : M.Measurable Q)
    (ha : Allowed M) (hk : Width M k)
    (h : ∀ i, M.events.good i → Plan f Ω ks (evaluated f X (M.map i)) (Q i)) :
    Plan f Ω (k::ks) X (M.expected Q) := by
  have hi := integrable hu hx hm h
  have hf := family_fg f ks (stage_fg f (coordinates_fg X))
  have hs (i) (hi : M.events.good i) :=
    (h i hi).contains (stage_mem f (contains X) (M.map i))
  obtain ⟨I,hI,b,w,hb,hw,he,ht⟩ := sample_policy M.integrable M.events.full hi hf hs
  let T := fun i => rescale (w i) (M.map (b i))
  have hv : Valid T := by
    unfold Valid T
    simp only [rescale_pull (hw _).le,he]
    exact ha
  change Plan f Ω (k :: ks) X (Aggregate M.events.mass Q)
  rw [← ht]
  refine Plan.step_width hv (fun i => (hk _ (hb i)).2) (fun i => (hk _ (hb i)).1) ?_
  intro i
  have hh := (h _ (hb i)).scale (w i)
  convert hh using 1
  funext θ
  simp only [T,evaluated,rescale_push (hw i).le]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
