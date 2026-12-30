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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickLipschitz

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Telescoping all Wick pairs through the changed covariance
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual

/-- `Local` is given by `∀ l : List (Stamp ι), ‖R.advance P R.word l - R.advance Q R.word l‖ ≤
((l.length:ℝ)+2)^2 * d`. -/
def Local (P Q : Spectrum ι M) (d : ℝ) :=
  ∀ l : List (Stamp ι), ‖R.advance P R.word l - R.advance Q R.word l‖ ≤
    ((l.length:ℝ)+2)^2 * d

theorem local_dual (h : P.Close Q p d) (hp : 1 ≤ p) (hd : 0 ≤ d) :
    R.Local P Q ((2*G)^2 * constant p * d) := by
  intro l
  unfold advance
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hc := constant_pos hp
  exact (R.charge_sum (C := ((l.length:ℝ)+2)^2 * (constant p * d)) (by positivity)
    (fun v => insertPair P v.1 v.2 R.word l - insertPair Q v.1 v.2 R.word l)
    (fun _ => R.insert_dual h hp hd _ _ _)).trans_eq (by ring)

theorem one_change (h : R.Local P Q d) (hd : 0 ≤ d) (n : ℕ) (l : List (Stamp ι)) :
    ‖R.advance P (R.raw Q n) l - R.advance Q (R.raw Q n) l‖ ≤
      growth M G ^ n * ((((l.length:ℝ) + 2*(n+1))^2) * d) := by
  rw [R.raw_commute P Q,R.raw_commute Q Q]
  refine R.iterate_same Q (R.advance_test P R.word_tested)
    (R.advance_test Q R.word_tested) l (by positivity) n ?_
  intro r hr
  refine (h r).trans_eq ?_
  rw [hr]
  push_cast
  ring

theorem telescope (h : R.Local P Q d) (hd : 0 ≤ d) (n : ℕ) (l : List (Stamp ι)) :
    ‖R.raw P (n+1) l - R.raw Q (n+1) l‖ ≤
      (n+1:ℝ) * growth M G ^ n * (((l.length:ℝ) + 2*(n+1))^2 * d) := by
  induction n generalizing l with
  | zero =>
    rw [R.raw_succ P 0,R.raw_succ Q 0,R.raw_zero,R.raw_zero]
    simpa only [Nat.cast_zero,zero_add,pow_zero,one_mul,mul_one] using h l
  | succ n ih =>
    rw [R.raw_succ P (n+1),R.raw_succ Q (n+1)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R.advance P (R.raw Q (n+1)) l) _).trans ?_
    have hg := growth_nonneg P G
    have h₁ : ‖R.advance P (R.raw P (n+1)) l - R.advance P (R.raw Q (n+1)) l‖ ≤
        growth M G * ((n+1:ℝ) * growth M G ^ n * (((l.length:ℝ) + 2*(n+2))^2 * d)) := by
      refine R.advance_same P (R.raw_test P _) (R.raw_test Q _) l (by positivity) ?_
      intro r hr
      refine (ih r).trans_eq ?_
      rw [hr]
      push_cast
      ring
    refine (add_le_add h₁ (R.one_change h hd (n+1) l)).trans_eq ?_
    push_cast
    ring


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
