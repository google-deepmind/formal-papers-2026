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

public import Papers.quantum_learning_and_measurement.CombFactorPath

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite, rank-one sech schedule with a retained leakage flag

The flag starts at false. One direction in the true copy is the auxiliary
level throughout the schedule. Retaining that flag keeps the gate exactly
isometric, even at finite cutoffs.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace

variable {A B E : Type} [Fintype A] [Fintype B]

/-- `cleanEmbedding` in A finite, rank-one sech schedule with a retained leakage flag. -/
def cleanEmbedding (B : Type) [Fintype B] : Ket B →ₗᵢ[ℂ] Ket (B × Bool) where
  toFun v := WithLp.toLp 2 (fun b => if b.2 then 0 else v b.1)
  map_add' x y := by
    apply PiLp.ext
    rintro ⟨i,_|_⟩ <;> simp
  map_smul' c x := by
    apply PiLp.ext
    rintro ⟨i,_|_⟩ <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp

theorem cleanEmbedding_apply (v : Ket B) (b : B) (f : Bool) :
    cleanEmbedding B v (b,f) = if f then 0 else v b := rfl

variable [DecidableEq A] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
theorem leakage_orthogonal (b : B) (v : Ket B) :
    ⟪basisKet (b,true), cleanEmbedding B v⟫_ℂ = 0 := by
  rw [inner_basisKet, cleanEmbedding_apply]
  rfl

/-- Fields of `LiveGate` for A finite, rank-one sech schedule with a retained leakage flag:
`program`, `auxiliary`, `cutoff`, `nonnegative`. -/
structure LiveGate (A B : Type) [Fintype A] [Fintype B] where
  /-- `LiveGate.program` has type `PulseGate A B`. -/
  program : PulseGate A B
  /-- `LiveGate.auxiliary` has type `B`. -/
  auxiliary : B
  /-- `LiveGate.cutoff` has type `ℝ`. -/
  cutoff : ℝ
  /-- `LiveGate.nonnegative` has type `0 ≤ cutoff`. -/
  nonnegative : 0 ≤ cutoff

namespace LiveGate
open Pulse
variable (u : LiveGate A B)

/-- `duration` is given by `Pulse.duration u.cutoff u.program.pulses`. -/
def duration : ℝ := Pulse.duration u.cutoff u.program.pulses

/-- `experiment` is given by `Pulse.experiment (cleanEmbedding B) (basisKet (u.auxiliary,true))
(basisKet_norm _) u.nonnegative u.program.pulses`. -/
def experiment : Band.Dynamics (Ket (B × Bool)) :=
  Pulse.experiment (cleanEmbedding B) (basisKet (u.auxiliary,true))
    (basisKet_norm _) u.nonnegative u.program.pulses

/-- `input` is given by `cleanEmbedding B (u.program.free v)`. -/
def input (v : Ket A) : Ket (B × Bool) := cleanEmbedding B (u.program.free v)

/-- `omitted` is given by `Pulse.omitted (cleanEmbedding B) (basisKet (u.auxiliary,true)) u.cutoff
u.program.pulses (u.program.free v)`. -/
def omitted (v : Ket A) : ℝ → Ket (B × Bool) :=
  Pulse.omitted (cleanEmbedding B) (basisKet (u.auxiliary,true))
    u.cutoff u.program.pulses (u.program.free v)

/-- `energy` is given by `u.experiment.cost (u.omitted v)`. -/
def energy (v : Ket A) : ℝ := u.experiment.cost (u.omitted v)

omit [DecidableEq A] in
theorem energy_eq (v : Ket A) :
    u.energy v = finiteEnergy u.cutoff u.program.pulses (u.program.free v) :=
  experiment_cost _ _ (basisKet_norm _) (leakage_orthogonal _) u.nonnegative _ _

omit [DecidableEq A] in
theorem reference {v : Ket A} (hv : ‖v‖ = 1) :
    u.experiment.Reference (fun _ => u.input v) (u.omitted v) (u.input v) :=
  experiment_reference _ _ (basisKet_norm _) (leakage_orthogonal _) u.nonnegative _
    ((u.program.free.norm_map v).trans hv)

/-- `coefficient` is given by `generator u.experiment.K (basisKet (u.auxiliary,true)) z`. -/
def coefficient (z : ℂ) : ℝ → Ket (B × Bool) →L[ℂ] Ket (B × Bool) :=
  generator u.experiment.K (basisKet (u.auxiliary,true)) z

theorem basis_solution (i : A) :
    ∃ ψ : ℂ → ℝ → Ket (B × Bool),
      (∀ z, ψ z 0 = u.input (basisKet i)) ∧
      (∀ z, PathOn (u.coefficient z) 0 u.duration (ψ z)) ∧
      ∀ x : ℝ, ‖ψ (Band.edge x) u.duration - cleanEmbedding B (u.program.ideal x (basisKet i))‖ ≤
        error u.cutoff u.program.pulses :=
  schedule_path _ _ (basisKet_norm _) (leakage_orthogonal _) u.nonnegative _
    ((u.program.free.norm_map (basisKet i)).trans (basisKet_norm i))

/-- `basisPath` is given by `Classical.choose (u.basis_solution i)`. -/
def basisPath (i : A) : ℂ → ℝ → Ket (B × Bool) := Classical.choose (u.basis_solution i)

/-- `path` is given by `∑ i, v i • u.basisPath i z t`. -/
def path (v : Ket A) (z : ℂ) (t : ℝ) : Ket (B × Bool) :=
  ∑ i, v i • u.basisPath i z t

theorem path_start (v : Ket A) (z : ℂ) : u.path v z 0 = u.input v := by
  have h (i : A) : u.basisPath i z 0 = u.input (basisKet i) :=
    (Classical.choose_spec (u.basis_solution i)).1 z
  simp only [path, h, input, ← map_smul, ← map_sum, basisKet_sum]

theorem path_ode (v : Ket A) (z : ℂ) :
    PathOn (u.coefficient z) 0 u.duration (u.path v z) :=
  path_sum (f := fun i => u.basisPath i z)
    (fun i => (Classical.choose_spec (u.basis_solution i)).2.1 z) _ _

theorem solution {v : Ket A} (hv : ‖v‖ = 1) : u.experiment.Solution (u.path v) (u.input v) := by
  refine ⟨?_, fun z _ => u.path_start v z,
    fun z _ => (u.path_ode v z).ac (duration_nonneg u.nonnegative _), fun z _ => ?_⟩
  · rw [input, LinearIsometry.norm_map, LinearIsometry.norm_map, hv]
  · exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (u.path_ode v z).ode

/-- `transfer` is given by `columns (fun i => u.basisPath i (Band.edge x) u.duration)`. -/
def transfer (x : ℝ) : Matrix (B × Bool) A ℂ :=
  columns (fun i => u.basisPath i (Band.edge x) u.duration)

theorem transfer_eq (x : ℝ) (v : Ket A) :
    act (u.transfer x) v = u.path v (Band.edge x) u.duration := by
  rw [transfer, act_columns]
  rfl

theorem transfer_isometric (x : ℝ) : Isometric (u.transfer x) := by
  apply isometric_of_norm
  intro v
  have hsk : ∀ t y, (⟪y, u.coefficient (Band.edge x) t y⟫_ℂ).re = 0 :=
    generator_skew (schedule_skew _ _ _ _) _ _
  rw [transfer_eq, (u.path_ode v (Band.edge x)).norm_eq (duration_nonneg u.nonnegative _) hsk,
    path_start, input, LinearIsometry.norm_map, LinearIsometry.norm_map]

theorem transfer_error (x : ℝ) (i : A) (b : B) (f : Bool) :
    ‖u.transfer x (b,f) i - (if f then 0 else u.program.ideal x (basisKet i) b)‖ ≤
      error u.cutoff u.program.pulses := by
  have h := (Classical.choose_spec (u.basis_solution i)).2.2 x
  exact (PiLp.norm_apply_le _ (b,f)).trans h

end LiveGate
end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
