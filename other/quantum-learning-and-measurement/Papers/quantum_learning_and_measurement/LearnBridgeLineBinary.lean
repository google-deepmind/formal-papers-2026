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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineKet
public import Papers.quantum_learning_and_measurement.LearnBridgeWickDetectors
public import Papers.quantum_learning_and_measurement.LearnBridgeLineMenus
public import Papers.quantum_learning_and_measurement.LearnBridgeTwoEffects

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completing the coherent event effect and reading its binary line law
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

open Wick.Receiver (stock)
variable [Fintype ι] (R : Receiver ι H G)
variable {M : ℝ} {z : Line}
open QuantumLearning.Control.Readout (effect state state_one state_effect sqrt_effect)
open ProductTest
open Wick.During
open Wick.Readout (Budget)
variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {X J : Type} [Fintype J] {D : X → Spectrum ι M} {μ : X → Measure Bool}

/-- `binary` has type `Lines.Readout H H Bool` in completing the coherent event effect and reading
its binary line law. -/
def binary (W : H →L[ℂ] L) (hw : ‖W‖ ≤ 1) : Lines.Readout H H Bool where
  test y := if y then CFC.sqrt (effect W) else CFC.sqrt (1-effect W)
  total v := by
    have hp : 0 ≤ effect W := W.isPositive_adjoint_comp_self.nonneg
    have hq : 0 ≤ 1 - effect W := sub_nonneg.mpr
      ((ContinuousLinearMap.norm_map_le_norm_iff_le W).mp
        (fun x => (W.le_of_opNorm_le hw x).trans_eq (one_mul _)))
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true,↓reduceIte,← state_effect,sqrt_effect hp,sqrt_effect hq,
      map_sub,state_one]
    ring

theorem binary_yes (W : H →L[ℂ] L) (hw : ‖W‖ ≤ 1) (v : H) :
    ‖(binary W hw).test true v‖^2 = ‖W v‖^2 := by
  change ‖CFC.sqrt (effect W) v‖^2 = _
  rw [← state_effect,sqrt_effect (P := effect W) W.isPositive_adjoint_comp_self.nonneg,state_effect]

omit [CompleteSpace H] in
theorem read_witness (W : Witness ι H) (A : Budget ι G) (i : ι) {u : H} (hu : ‖u‖ = 1) :
    ∃ S : Setting W.R G, ∀ (v : Line) (h : admissible M s v),
      (records S (binary W.accept W.small) v).p true =
        W.run A (spike i h) 0 1 (Hold.start u) := by
  have hv := (W.embed.norm_map u).trans hu
  let V := W.system.receiver A hv W.accept W.small
  refine ⟨setting V i hv,fun v h => ?_⟩
  refine Eq.trans ?_ (W.system.event_eq A (spike i h) hv W.accept W.small).symm
  rw [output_effect V i hv h W.accept rfl]
  exact integral_congr_ae (Eventually.of_forall (fun _ => binary_yes _ _ _))

omit [Fintype J] in
theorem read_reduction [Finite J] (h : Recorded G D μ) (i : ι) (x : J → X)
    (v : J → {z // admissible M s z}) (hv : ∀ j, D (x j) = spike i (v j).property) :
    ∃ (P : Line → Law Bool), Physical G none Bool P ∧
      (∀ B : BinaryDevice, Physical G (some B) Bool (fun z => B.noisy (P z))) ∧
      ∀ j, (P (v j).val).p true = (μ (x j)).real {true} := by
  let _ := Fintype.ofFinite J
  obtain ⟨-,H,nH,iH,cH,fH,A,u,hu,ht⟩ := h
  obtain ⟨W,hW⟩ := ht.realized.reduce x (measurableSet_singleton true)
  obtain ⟨S,hS⟩ := read_witness (M := M) (s := s) W A i hu
  refine ⟨_,.ideal S (binary W.accept W.small),fun B => .read S _ B,fun j => ?_⟩
  rw [hS _ (v j).property,← hv,hW]


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
