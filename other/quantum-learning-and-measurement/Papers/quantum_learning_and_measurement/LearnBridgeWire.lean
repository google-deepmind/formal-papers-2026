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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorNoise
public import Papers.quantum_learning_and_measurement.LearnBridgeRecordMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normal form for an arbitrary binary stochastic channel
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Wire
open Calibration ProductTest
variable {X Y U I O : Type} [Fintype U] {S : Rule.{0, 0} X}
    {Q : Bool → Law Bool} {e d : Equiv.Perm Bool} {B : BinaryDevice} {r N : ℕ}

/-- `run` in normal form for an arbitrary binary stochastic channel. -/
def run (Q : Bool → Law Bool) (e d : Equiv.Perm Bool) (P : Law Bool) : Law Bool where
  p b := P.avg fun a => (Q (e a)).p (d b)
  pos _ := P.nonneg fun _ => Law.pos _ _
  total := by
    rw [← P.sum_avg]
    simp_rw [fun a => Equiv.sum_comp d (Q (e a)).p,Law.total,Law.const]

theorem both (P : Law Bool) : P.p true + P.p false = 1 := by
  simpa only [Fintype.sum_bool] using P.total

theorem determined {P R : Law Bool} (h : P.p true = R.p true) : P = R := by
  have hp : P.p = R.p := by
    funext b
    cases b
    · linarith [both P,both R]
    exact h
  cases P; cases R; cases hp; rfl

theorem oblivious (h : Q false = Q true) (e d : Equiv.Perm Bool) (P R : Law Bool) :
    run Q e d P = run Q e d R := by
  have he (a : Bool) : Q (e a) = Q true := by
    cases e a
    · exact h
    · rfl
  apply determined
  simp only [run,he,Law.const]

/-- `flip` is given by `⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩`. -/
def flip : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

/-- `Normal` is given by `(Q (e false)).p (d true) = B.b ∧ (Q (e true)).p (d true) = B.b+B.κ`. -/
def Normal (Q : Bool → Law Bool) (e d : Equiv.Perm Bool) (B : BinaryDevice) :=
  (Q (e false)).p (d true) = B.b ∧ (Q (e true)).p (d true) = B.b+B.κ

theorem Normal.run_eq (h : Normal Q e d B) (P : Law Bool) : run Q e d P = B.noisy P := by
  apply determined
  simp only [run,Law.avg,Fintype.sum_bool,h.1,h.2,BinaryDevice.noisy,
    BinaryDevice.background,↓reduceIte]
  linear_combination B.b * both P

theorem ordered (Q : Bool → Law Bool) (e : Equiv.Perm Bool)
    (he : (Q (e false)).p true < (Q (e true)).p true) :
    ∃ e d : Equiv.Perm Bool, ∃ B : BinaryDevice, Normal Q e d B := by
  let a := (Q (e false)).p true
  let b := (Q (e true)).p true
  have ha : 0 ≤ a := Law.pos _ _
  have hb : b ≤ 1 := by
    unfold b
    linarith [both (Q (e true)),(Q (e true)).pos false]
  have hp : 0 < b-a := sub_pos.mpr he
  have hq : b-a ≤ 1 := by linarith
  by_cases h : a+b ≤ 1
  · exact ⟨e,Equiv.refl _,⟨b-a,a,hp,hq,ha,by linarith⟩,rfl,
      show b = a+(b-a) by ring⟩
  refine ⟨flip.trans e,flip,⟨b-a,1-b,hp,hq,by linarith,by linarith⟩,?_,?_⟩
  · change (Q (e true)).p false = 1-b
    unfold b
    linarith [both (Q (e true))]
  change (Q (e false)).p false = 1-b+(b-a)
  unfold a b
  linarith [both (Q (e false))]

theorem normalize (h : Q false ≠ Q true) :
    ∃ e d : Equiv.Perm Bool, ∃ B : BinaryDevice, Normal Q e d B := by
  rcases lt_or_gt_of_ne (mt determined h) with h | h
  · exact ordered Q (Equiv.refl _) h
  exact ordered Q flip h


end Wire
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
