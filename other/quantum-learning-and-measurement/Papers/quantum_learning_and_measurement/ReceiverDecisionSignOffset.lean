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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignCentered

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Shifting a common background in opposite directions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Sensor E Bool} {N : Submodule ℝ E} {e : E} {g : ℝ}

/-- `imbalance` is given by `R.law (x+z-e) true - R.law (x+e) true`. -/
def imbalance (R : Sensor E Bool) (e z x : E) :=
  R.law (x+z-e) true - R.law (x+e) true

omit [NormedSpace ℝ E] in
theorem balanced_shift (R : Sensor E Bool) (e z x : E) :
    2*signs R x (e-z) - 2*signs R x e = imbalance R e z x - imbalance R e z (x-z) := by
  unfold signs imbalance
  rw [sub_add_cancel,show x+(e-z)=x-z+e by abel,show x-(e-z)=x+z-e by abel]
  ring

theorem uniform_shift (hc : centered R) (hg : ∀ x ∈ N, g ≤ signs R x e)
    {z : E} (hz : z ∈ N) : g ≤ rise ‖e-z‖ := by
  let S := imbalance R e z '' (N : Set E)
  have hn : S.Nonempty := N.nonempty.image _
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (sub_le_self _ ((R.normalized _).1 true)).trans ((R.normalized _).le_one true)
  have he : sSup S ≤ sSup S + 2*(rise ‖e-z‖ - g) := by
    apply csSup_le hn
    rintro _ ⟨x,hx,rfl⟩
    have hu : imbalance R e z (x-z) ≤ sSup S := le_csSup hb ⟨_,N.sub_mem hx hz,rfl⟩
    linarith only [hu,balanced_shift R e z x,hc x (e-z),hg x hx]
  linarith only [he]

theorem sign_upper (hc : centered R) (hg : ∀ x ∈ N, g ≤ signs R x e) :
    g ≤ Real.sin (separation e N)^2 := by
  have h : Continuous rise := by unfold rise clip; fun_prop
  let a := Metric.infDist e (N : Set E)
  change g ≤ rise a
  apply ge_of_tendsto (h.continuousWithinAt (s:=Ioi a) (x:=a))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨z,hz,hl⟩ := (Metric.infDist_lt_iff N.nonempty).mp (show a < r from hr)
  rw [dist_eq_norm] at hl
  exact (uniform_shift hc hg hz).trans (rise_le (norm_nonneg _) hl.le)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
