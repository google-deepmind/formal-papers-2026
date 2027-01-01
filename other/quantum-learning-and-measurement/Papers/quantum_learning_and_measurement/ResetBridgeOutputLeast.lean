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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTarget

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable [DecidableEq ι]

/-- `Universal` has type `Prop` in the companion construction. -/
def Universal (a n : Type) [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (p m budget : ℕ) : Prop :=
  ∀ (b : Type) [Fintype b] [DecidableEq b] (f : (Fin p → ℝ) → Mat n) (A : Axis p → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b), Sensor f A → CPTP T →
    Joint m f T D → Sequential budget m f T D

theorem obstruction (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    ∃ (C : Mat n) (H : Fin (active n p) → Mat n),
      Suitable C H ∧ Sensor (sensor (indices n p) H) (axes (indices n p) H) ∧
      CPTP (specimen a C) ∧
      Joint m (sensor (indices n p) H) (specimen a C) (changes a m C (indices n p) H) ∧
      ∀ (ω : Type) [Fintype ω] (R : Paths n a (a × n × n) ω m) (budget : ℕ),
        Runs n (a × n × n) budget R →
        Local (sensor (indices n p) H) (specimen a C) (changes a m C (indices n p) H)
          (repeatOutput R) →
        Retains R H (levels a n p) ∧ levels a n p ≤ budget := by
  obtain ⟨C,H,hs,_,⟨ω,_,K,hk,he⟩,hw⟩ := witness a n p hm
  refine ⟨C,H,hs,axes_sensor _ hs.hermitian,specimen_channel a hs,?_,?_⟩
  · apply Sequential.joint (budget := Fintype.card (a × n × n))
    exact ⟨ω,inferInstance,K,hk,local_target hs _ he⟩
  exact fun _ _ R b hr hl => hw _ R b hr (local_matches hl)

theorem least (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    IsLeast {budget | Universal a n p m budget}
      (Fintype.card a * min (p + 1) (Fintype.card n ^ 2)) := by
  refine ⟨fun _ _ _ _ _ _ _ hf ht => (universal_levels hf (by omega) ht).mp,?_⟩
  intro budget hb
  change Universal a n p m budget at hb
  obtain ⟨_,_,_,hf,ht,hj,hw⟩ := obstruction a n p hm
  obtain ⟨ω,_,R,hr,hl⟩ := hb _ _ _ _ _ hf ht hj
  exact (hw ω R budget hr hl).2

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
