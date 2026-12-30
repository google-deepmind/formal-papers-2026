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

public import Papers.quantum_learning_and_measurement.StopBridgeProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Instruments at a boundary

Each classical result has its own finite Kraus expansion and its own
output space. Pulling back the optimizing measurements proves data
processing for the total information in all retained branches.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

/-- Fields of `Operation` for instruments at a boundary: `aux`, `finite`, `op`. -/
structure Operation (α β : Type) where
  /-- `Operation.aux` has type `Type`. -/
  aux : Type
  /-- `Operation.finite` has type `Fintype aux`. -/
  finite : Fintype aux
  /-- `Operation.op` has type `aux → Matrix β α ℂ`. -/
  op : aux → Matrix β α ℂ

attribute [instance] Operation.finite

namespace Operation

variable (C : Operation α β)

/-- `push` is given by `∑ j, C.op j * X * (C.op j)ᴴ`. -/
def push (X : Mat α) : Mat β := ∑ j, C.op j * X * (C.op j)ᴴ
/-- `pull` is given by `∑ j, (C.op j)ᴴ * H * C.op j`. -/
def pull (H : Mat β) : Mat α := ∑ j, (C.op j)ᴴ * H * C.op j

omit [Fintype β] in
theorem push_psd {X : Mat α} (hx : X.PosSemidef) : (C.push X).PosSemidef :=
  posSemidef_sum _ fun i _ => hx.mul_mul_conjTranspose_same (C.op i)

omit [Fintype α] in
theorem pull_psd {H : Mat β} (hh : H.PosSemidef) : (C.pull H).PosSemidef :=
  posSemidef_sum _ fun i _ => hh.conjTranspose_mul_mul_same (C.op i)

theorem pairing (H : Mat β) (X : Mat α) : (C.pull H * X).trace = (H * C.push X).trace := by
  rw [pull,push,Matrix.sum_mul,Matrix.mul_sum,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc H,← Matrix.mul_assoc H,trace_mul_cycle (H * C.op i) X]
  simp only [Matrix.mul_assoc]

omit [Fintype α] in
theorem pull_sum (H : ι → Mat β) : ∑ i, C.pull (H i) = C.pull (∑ i, H i) := by
  simp only [pull,Matrix.mul_sum,Matrix.sum_mul]
  rw [sum_comm]

omit [Fintype ι] in
theorem read_pull (H : ι → Mat β) (f : ℝ → Mat α) (i : ι) (x : ℝ) :
    read (fun j => C.pull (H j)) f i x = read H (C.push ∘ f) i x :=
  congrArg Complex.re (C.pairing (H i) (f x))

/-- `map` in instruments at a boundary. -/
def map : Mat α →ₗ[ℝ] Mat β where
  toFun := C.push
  map_add' X Y := by simp [push,Matrix.add_mul,Matrix.mul_add,sum_add_distrib]
  map_smul' c X := by simp [push,Matrix.smul_mul,Matrix.mul_smul,smul_sum]

omit [Fintype β] in
theorem regular {f : ℝ → Mat α} (hf : Regular f) : Regular (C.push ∘ f) :=
  ⟨fun x => C.push_psd (hf.psd x),
    (C.map.toContinuousLinearMap.differentiableAt.comp 0 hf.diff)⟩

theorem trace_push [DecidableEq β] (X : Mat α) : (C.push X).trace = (C.pull 1 * X).trace := by
  rw [pairing,one_mul]

end Operation

variable [DecidableEq α] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {f : ℝ → Mat α}

/-- `Complete` is given by `∑ i, (C i).pull 1 = 1`. -/
def Complete (C : ∀ i, Operation α (A i)) := ∑ i, (C i).pull 1 = 1

theorem Complete.mass_preserved (hc : Complete C) (f : ℝ → Mat α) (x : ℝ) :
    ∑ i, mass ((C i).push ∘ f) x = mass f x := by
  simp only [mass,Function.comp_apply,Operation.trace_push,← Complex.re_sum,← trace_sum,
    ← Matrix.sum_mul,show ∑ i, (C i).pull 1 = 1 from hc,one_mul]

omit [Fintype α] in
theorem Complete.measurement (hc : Complete C) (H : ∀ i, A i → Mat (A i))
    (hh : ∀ i, POVM (H i)) :
    POVM (fun y : Σ i, A i => (C y.1).pull (H y.1 y.2)) := by
  refine ⟨fun y => (C y.1).pull_psd ((hh y.1).positive y.2),?_⟩
  rw [Fintype.sum_sigma]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (show ∑ i, (C i).pull 1 = 1 from hc)
  rw [(C i).pull_sum (H i),(hh i).total]

theorem Complete.processing (hc : Complete C) (hf : Regular f) :
    ∑ i, qfi ((C i).push ∘ f) ≤ qfi f := by
  choose H hh he using fun i => ((C i).regular hf).measured
  refine le_trans (le_of_eq ?_) ((hc.measurement H hh).le_qfi hf)
  rw [StopFilter.information,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← he i,StopFilter.information]
  refine sum_congr rfl fun j _ => congrArg StopFilter.contribution ?_
  exact funext fun x => ((C i).read_pull (H i) f j x).symm


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
