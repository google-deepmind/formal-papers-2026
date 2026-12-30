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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyMenu

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact simulation of the full within-exposure feedback law on finite alternatives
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

open Lines
variable {v : J → {z // admissible M s z}} {x : J → X}

open scoped Classical in
theorem bool_mass (P Q : Law Bool) (h : P.p true = Q.p true) (a : Bool) :
    P.p a = Q.p a := by
  cases a
  · have hp := P.total
    have hq := Q.total
    rw [Fintype.sum_bool] at hp hq
    linarith
  exact h

open scoped Classical in
omit [Fintype J] in
theorem Noisy.simulate [Finite J] (G : ℝ) (B : BinaryDevice)
    (hv : ∀ j, D (x j) = spike i (v j).property) :
    Simulates (Noisy G D B) (Physical G (some B)) x (fun j => (v j).val) := by
  let _ := Fintype.ofFinite J
  intro U fU L h
  cases h with
  | @draw Y _ ν _ R physical L hi he =>
    let q (y : Y) (j : J × Bool) := (B.noisy (R y (x j.1))).p j.2
    obtain ⟨m,b,w,hw,hs,hq⟩ := Block.Cubature.simultaneous
      (integrable_const (μ := ν) (1:ℝ)) (q := q) (fun j => hi _ _)
    have ht : ∑ i, w i = 1 := by simpa [smul_eq_mul] using hs
    let W : Law (Fin m) := ⟨w,hw,ht⟩
    choose P _ hP hg using fun u => Expansion.read_reduction (physical (b u)) i x v hv
    refine ⟨Fin m,inferInstance,W,fun u z => B.noisy (P u z),fun u => hP u B,fun j a => ?_⟩
    rw [he]
    refine (hq (j,a)).symm.trans (sum_congr rfl fun u _ => ?_)
    have hm := (hg u j).trans (real_record (R (b u) (x j)) true)
    change w u * (B.background a + B.κ * (R (b u) (x j)).p a) =
      w u * (B.background a + B.κ * (P u (v j).val).p a)
    rw [bool_mass _ _ hm a]


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
