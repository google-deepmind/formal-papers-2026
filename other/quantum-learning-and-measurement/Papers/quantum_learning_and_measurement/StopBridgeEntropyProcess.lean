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

public import Papers.quantum_learning_and_measurement.StopBridgeEntropyChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

/-- `pushLaw` is given by `∑ x, P x * W x y`. -/
def pushLaw (P : X → ℝ) (W : X → Y → ℝ) (y : Y) := ∑ x, P x * W x y

/-- `coin` is given by `if b then p else 1 - p`. -/
def coin (p : ℝ) (b : Bool) := if b then p else 1 - p

/-- `accept` is given by `∑ x, P x * T x`. -/
def accept (P T : X → ℝ) := ∑ x, P x * T x

theorem Law.push {W : X → Y → ℝ} (hp : Law P) (hw : ∀ x, Law (W x)) :
    Law (pushLaw P W) := by
  refine ⟨fun y => sum_nonneg (fun x _ => mul_nonneg (hp.pos x) ((hw x).pos y)),?_⟩
  unfold pushLaw
  rw [sum_comm]
  simp only [← Finset.mul_sum,fun x => (hw x).total,mul_one,hp.total]

theorem process {W : X → Y → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hw : ∀ x, Law (W x)) :
    divergence (pushLaw P W) (pushLaw Q W) ≤ divergence P Q := by
  refine (sum_le_sum (s:=univ) fun y _ =>
    log_sum (P:=fun x => P x * W x y) (Q:=fun x => Q x * W x y)
      (fun x => mul_nonneg (hp x) ((hw x).pos y))
      (fun x => mul_nonneg (hq x) ((hw x).pos y))).trans_eq ?_
  unfold divergence
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hh := (hw x).scaled (hw x) (hp x) (hq x)
  rw [divergence_same,mul_zero,add_zero] at hh
  exact hh

theorem coin_law (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law (coin p) := by
  constructor
  · rintro (_|_)
    · exact sub_nonneg.mpr hp.2
    exact hp.1
  rw [Fintype.sum_bool]
  simp [coin]

theorem Law.coin_push (hp : Law P) (T : X → ℝ) :
    pushLaw P (fun x => coin (T x)) = coin (accept P T) := by
  funext b
  cases b
  · simp only [pushLaw,coin,Bool.false_eq_true,ite_false,mul_sub,mul_one,sum_sub_distrib,
      hp.total,accept]
  rfl

theorem Law.accept_mem (hp : Law P) {T : X → ℝ} (hT : ∀ x, T x ∈ Set.Icc (0 : ℝ) 1) :
    accept P T ∈ Set.Icc (0:ℝ) 1 := by
  have hh := hp.push (fun x => coin_law (hT x))
  rw [hp.coin_push] at hh
  exact ⟨hh.pos true,hh.le_one true⟩

theorem decision (hp : Law P) (hq : Law Q) {T : X → ℝ} (hT : ∀ x, T x ∈ Set.Icc (0 : ℝ) 1) :
    divergence (coin (accept P T)) (coin (accept Q T)) ≤ divergence P Q := by
  rw [← hp.coin_push,← hq.coin_push]
  exact process hp.pos hq.pos (fun x => coin_law (hT x))

end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
