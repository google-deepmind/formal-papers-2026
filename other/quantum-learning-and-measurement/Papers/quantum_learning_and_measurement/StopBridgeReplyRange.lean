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

public import Papers.quantum_learning_and_measurement.StopBridgeMixedInput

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}


/-- `InRange` is given by `v.1 ∈ Set.Icc (0:ℝ) a ∧ v.2 ∈ Set.Icc (0:ℝ) (n*a)`. -/
def InRange (n : ℕ) (a : ℝ) (v : ℝ × ℝ) :=
  v.1 ∈ Set.Icc (0:ℝ) a ∧ v.2 ∈ Set.Icc (0:ℝ) (n*a)

theorem Finitary.in_range (h : Finitary D cap S fresh s R₁) (hp : P.PosSemidef)
    (hk : ∀ i, Channel (K i)) : InRange n P.trace.re (R₁ P K) := by
  induction h with
  | @finish B _ _ _ _ p n _ ht =>
    have h0 := mass_pos hp
    change (P.trace.re * p ∈ Set.Icc (0:ℝ) _) ∧ (P.trace.re * 0 ∈ Set.Icc (0:ℝ) _)
    exact ⟨⟨mul_nonneg h0 ht.1,mul_le_of_le_one_right h0 ht.2⟩,by simp [mul_nonneg,
      h0]⟩
  | @reset B C _ _ _ _ _ _ n a _ _ ha _ ih =>
    have h0 := mass_pos hp
    have ht := ih (Finite.outer_pos a) hk
    rw [Finite.outer_trace,ha,Complex.ofReal_re] at ht
    refine ⟨⟨mul_nonneg h0 ht.1.1,mul_le_of_le_one_right h0 ht.1.2⟩,⟨mul_nonneg h0 ht.2.1,?_⟩⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using ht.2.2) h0
  | @split B I _ _ _ L _ _ _ _ n V G _ hv _ ih =>
    have he : ∑ i, (push (V i) P).trace.re = P.trace.re := by
      rw [← Complex.re_sum,hv.trace]
    have h i := ih i (push_psd (V i) hp) hk
    simp only [Reply.split,InRange,Prod.fst_sum,Prod.snd_sum,Set.mem_Icc]
    rw [← he,Finset.mul_sum]
    exact ⟨⟨sum_nonneg fun i _ => (h i).1.1,sum_le_sum fun i _ => (h i).1.2⟩,
      ⟨sum_nonneg fun i _ => (h i).2.1,sum_le_sum fun i _ => (h i).2.2⟩⟩
  | @call B E _ _ _ _ _ _ n W G _ _ _ hw _ ih =>
    have ht := ih (send_psd (hk 0).1 (push_psd W hp)) (fun i => hk i.succ)
    rw [send_trace (hk 0),push_trace hw] at ht
    simp only [Reply.next,InRange,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_zero,add_zero,mul_one,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨ht.1,add_nonneg ht.2.1 (mass_pos hp),add_le_add_left ht.2.2 _⟩

theorem Reduced.in_range (h : Reduced cap S fresh s R₁) (hp : P.PosSemidef)
    (hk : ∀ i, Channel (K i)) : InRange n P.trace.re (R₁ P K) := by
  obtain ⟨U,hu,he⟩ := h
  rw [he _ hp _ hk]
  exact hu.in_range hp hk

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
