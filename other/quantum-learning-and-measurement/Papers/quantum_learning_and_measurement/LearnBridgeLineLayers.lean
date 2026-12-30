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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineInsertExchange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetrized classical coefficients on a variable time interval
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

/-- `layer` in symmetrized classical coefficients on a variable time interval. -/
def layer (i : ι) (c : ℝ → ℝ) (q : ℝ) (f : List (Stamp ι) → ℂ) :
    ℕ → List (Stamp ι) → ℂ
  | 0 => f
  | k+1 => push i c q (layer i c q f k)

theorem layer_regular (i : ι) (hc : Envelope c a) (hf : Regular f) (k : ℕ) :
    ∀ {Y : Type} [MeasurableSpace Y] {u : Y → ℝ}, Measurable u →
      RegularOn (fun y => layer i c (u y) f k) := by
  induction k with
  | zero => exact fun _ => hf
  | succ k ih =>
    intro Y _ u hu
    exact push_regular i hc hu (ih (hu.comp measurable_fst))

theorem layer_test (i : ι) (hc : Envelope c a) (hf : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Tested (layer i c q f k) ((2*a)^k*B) := by
  induction k with
  | zero => simpa only [layer,pow_zero,one_mul] using hf
  | succ k ih =>
    rw [layer,pow_succ',mul_assoc]
    exact push_test i hc ih hq

theorem layer_flip (i : ι) (c : ℝ → ℝ) (q : ℝ) (f : List (Stamp ι) → ℂ) (k : ℕ) :
    layer i c q f (k+1) = layer i c q (push i c q f) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (push i c q) ih

theorem layer_swap (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    layer i c q (push i d q f) k = push i d q (layer i c q f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [layer,layer,ih]
    exact push_swap i hc hd (layer_test i hc h hq _) q

theorem layer_linear (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (x y : ℝ) (he : Envelope (fun t => x * c t + y * d t) C)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    let p := fun t => x*c t + y*d t
    layer i p q f (k+1) = fun l =>
      (x:ℂ) * layer i p q (push i c q f) k l + (y:ℂ) * layer i p q (push i d q f) k l := by
  dsimp only
  rw [layer,layer_swap i he hc h hq,layer_swap i he hd h hq]
  exact push_linear i hc hd (layer_test i he h hq _) x y q

theorem layer_add (i : ι) (hc : Envelope c a) (hf : Tested f B) (hg : Tested g C)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (x y : ℂ) :
    layer i c q (fun l => x*f l + y*g l) k = fun l =>
      x*layer i c q f k l + y*layer i c q g k l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [layer,ih]
    funext l
    simp only [layer,push]
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((act_int i hc (layer_test i hc hf hq k) _ _).const_mul _)
        ((act_int i hc (layer_test i hc hg hq k) _ _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [act]
    ring


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
