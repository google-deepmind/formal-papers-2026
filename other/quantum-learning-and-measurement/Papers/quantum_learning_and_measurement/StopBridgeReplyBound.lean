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

public import Papers.quantum_learning_and_measurement.StopBridgeOperation

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}


namespace Finitary

omit [DecidableEq B] in
theorem mass_pos (h : P.PosSemidef) : 0 ≤ P.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem bound (h : Finitary D cap S fresh s R₁) (hp : P.PosSemidef)
    (hk : ∀ i, Channel (K i)) : ‖R₁ P K‖ ≤ (n+1:ℝ) * P.trace.re := by
  induction h with
  | @finish B _ _ _ _ p n _ ht =>
    have hx : ‖(p,(0:ℝ))‖ ≤ 1 := by
      rw [Prod.norm_def]
      simp [Real.norm_of_nonneg ht.1,ht.2]
    rw [Reply.finish,norm_smul,Real.norm_of_nonneg (mass_pos hp),mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.trans (by simp)) (mass_pos hp)
  | @reset B C _ _ _ _ _ _ n a _ _ ha _ ih =>
    have ht := ih (Finite.outer_pos a) hk
    rw [Finite.outer_trace,ha,Complex.ofReal_re,mul_one] at ht
    rw [Reply.reset,norm_smul,Real.norm_of_nonneg (mass_pos hp),mul_comm]
    exact mul_le_mul_of_nonneg_right ht (mass_pos hp)
  | @split B I _ _ _ L _ _ _ _ n V G _ hv _ ih =>
    have he : ∑ i, (push (V i) P).trace.re = P.trace.re := by
      rw [← Complex.re_sum,hv.trace]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (n+1:ℝ) * (push (V i) P).trace.re :=
        sum_le_sum fun i _ => ih i (push_psd _ hp) hk
      _ = _ := by rw [← Finset.mul_sum,he]
  | @call B E _ _ _ _ _ _ n W G _ _ _ hw _ ih =>
    have ht := ih (send_psd (hk 0).1 (push_psd W hp)) (fun i => hk i.succ)
    rw [send_trace (hk 0),push_trace hw] at ht
    rw [Reply.next]
    refine (norm_add_le _ _).trans ((add_le_add_left ht _).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (mass_pos hp)]
    simp [Prod.norm_def]
    linarith

end Finitary
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
