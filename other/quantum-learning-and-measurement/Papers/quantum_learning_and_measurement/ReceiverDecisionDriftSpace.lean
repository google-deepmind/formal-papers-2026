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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Each allowed drift is a single unknown waveform shared by the two hypotheses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- Abbreviation for `Fin xs.length`. -/
abbrev Times (xs : List Sample) := Fin xs.length

/-- `signal` is given by `WithLp.toLp 1 fun i => (k*(xs.get i).w) • coord (xs.get i).e`. -/
def signal (xs : List Sample) (k : ℝ) : Tape (Times xs) :=
  WithLp.toLp 1 fun i => (k*(xs.get i).w) • coord (xs.get i).e

/-- `field` is given by `WithLp.toLp 1 fun i => (k*(xs.get i).w) • eval (basis m (xs.get i)) z`.
-/
def field (m : Mask) (xs : List Sample) (k : ℝ) (z : Four ℂ) : Tape (Times xs) :=
  WithLp.toLp 1 fun i => (k*(xs.get i).w) • eval (basis m (xs.get i)) z

/-- `space` in each allowed drift is a single unknown waveform shared by the two hypotheses. -/
def space (m : Mask) (xs : List Sample) (k : ℝ) : Submodule ℝ (Tape (Times xs)) where
  carrier := Set.range (field m xs k)
  zero_mem' := by
    refine ⟨⟨0,0,0,0⟩,?_⟩
    apply PiLp.ext
    intro i
    simp [field,eval]
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨⟨x.c+y.c,x.l+y.l,x.q+y.q,x.f+y.f⟩,?_⟩
    apply PiLp.ext
    intro i
    simp only [field,PiLp.add_apply,WithLp.ofLp_toLp,← smul_add]
    congr 1
    unfold eval
    dsimp
    ring
  smul_mem' := by
    rintro r _ ⟨x,rfl⟩
    refine ⟨⟨r • x.c,r • x.l,r • x.q,r • x.f⟩,?_⟩
    apply PiLp.ext
    intro i
    simp only [field,PiLp.smul_apply,WithLp.ofLp_toLp]
    rw [smul_comm r]
    simp only [eval,mul_smul_comm,smul_add]

theorem residual_distance (m : Mask) (xs : List Sample) {k : ℝ} (hk : 0 ≤ k) (z : Four ℂ) :
    dist (signal xs k) (field m xs k z) = k*cost m xs z := by
  rw [dist_eq_norm_sub,PiLp.norm_eq_of_L1]
  simp only [PiLp.sub_apply,field,signal,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,Nat.abs_cast,mul_assoc,← Finset.mul_sum]
  congr 1
  change (∑ i : Fin xs.length, (xs.get i).w * ‖residual m (xs.get i) z‖) = _
  rw [← List.sum_ofFn]
  exact congrArg List.sum ((List.map_ofFn (f := xs.get)
    (g := fun a => (a.w:ℝ)*‖residual m a z‖)).symm.trans (by rw [List.ofFn_get]))

theorem init_norm (xs : List Sample) {k : ℝ} (hk : 0 ≤ k) :
    ‖signal xs k‖ = k * base xs := by
  have hf : field knownOnly xs k (image allZero) = 0 := by
    apply PiLp.ext
    intro i
    simp [field,eval,basis,knownOnly]
  have h := residual_distance knownOnly xs hk (image allZero)
  rw [hf,dist_zero_right,known_cost] at h
  exact h

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
