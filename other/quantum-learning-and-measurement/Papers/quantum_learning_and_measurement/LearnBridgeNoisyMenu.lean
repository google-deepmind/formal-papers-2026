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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineBinary
public import Papers.quantum_learning_and_measurement.LearnBridgeSimulatePolicy
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkHardware

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A recorded experiment, one retained noisy output and private randomization
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}

open scoped Classical in
/-- Noisy in A recorded experiment, one retained noisy output and private randomization. -/
inductive Noisy (G : ℝ) (D : X → Spectrum ι M) (B : BinaryDevice) :
    ∀ (U : Type) [Fintype U], (X → Law U) → Prop
  | draw {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (R : Y → X → Law Bool)
      (physical : ∀ y, During.Recorded G D (fun x => record (R y x)))
      (L : X → Law Bool)
      (hi : ∀ x a, Integrable (fun y => (B.noisy (R y x)).p a) ν)
      (he : ∀ x a, (L x).p a = ∫ y, (B.noisy (R y x)).p a ∂ν) : Noisy G D B Bool L

open scoped Classical in
theorem recover (L : Law Bool) (a : Bool) :
    L.avg (({a} : Set Bool).indicator 1) = L.p a := by
  cases a <;> simp [Law.avg]

open scoped Classical in
theorem real_record (L : Law Bool) (a : Bool) : (record L).real {a} = L.p a := by
  rw [Measure.real,record_apply _ (measurableSet_singleton _),recover,ENNReal.toReal_ofReal (L.pos
      a)]

open scoped Classical in
theorem Noisy.privateChoice (w : Law U) (R : U → X → Law Bool)
    (h : ∀ u, During.Recorded G D (fun x => record (R u x))) (L : X → Law Bool)
    (he : ∀ x f, (L x).avg f = w.avg fun u => (B.noisy (R u x)).avg f) :
    Noisy G D B Bool L := by
  let e := (Fintype.equivFin U).symm
  let W : Law (Fin (Fintype.card U)) := ⟨fun u => w.p (e u),fun u => w.pos _,
    (e.sum_comp w.p).trans w.total⟩
  refine .draw (drawn W) (fun v => R (e v)) (fun v => h _) L
    (fun _ _ => integrable_finsetSum_measure.mpr fun i _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) (fun x a => ?_)
  rw [drawn_int,← recover (L x) a,he]
  simp_rw [recover]
  exact (e.sum_comp (fun u => w.p u * (B.noisy (R u x)).p a)).symm

open scoped Classical in
theorem Noisy.hardware (D : X → Spectrum ι M) {L : Spectrum ι M → Law U}
    (h : Dark.Hardware ι M G B U L) : Noisy G D B U (fun x => L (D x)) := by
  cases h with
  | mixed _ Q test _ L he =>
    exact privateChoice Q (fun i x => coin ⟨(test i).probability (D x),
      (test i).nonneg_probability (D x),(test i).probability_le (D x)⟩)
      (fun i => (test i).recorded D) _ (fun x => he (D x))


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
