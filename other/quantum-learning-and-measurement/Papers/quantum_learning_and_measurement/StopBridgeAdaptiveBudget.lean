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

public import Papers.quantum_learning_and_measurement.StopBridgeAdaptivePrice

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
variable {A' : Mat (D × D) → Prop} {p : ℝ}
namespace Adaptive
variable (h : Adaptive D cap S L)
include h

theorem perfect (hs : Standard A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : accept L.target T = 1)
    (hc : Responds L T A' η) :
    Resources.cost (dim D) S ε * log (1/η) ≤ Resources.constant * L.cost := by
  have hh := h.price hs ht hr (by rw [ha];exact hr.2.le) hc
  rwa [ha,binary_perfect] at hh

theorem budget (hs : Standard A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : accept L.target T = 1)
    (hc : Responds L T A' η) (hn : ∀ y, L.length y ≤ n) :
    log (1/η) ≤ Resources.constant *
      Resources.score (dim D) (min S (((n-1:ℕ):ℝ)*cap)) ε n := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hs.size)
  have hp := (h.trim hn).perfect hs ht hr ha hc
  have h0 : 0 ≤ log (1/η) := log_nonneg ((one_le_div hr.1).mpr hr.2.le)
  exact Resources.dual dim_pos hs.range (h.trim hn).nonneg h0 (hp.trans
    (mul_le_mul_of_nonneg_left (h.valid.cost_le hn) Resources.constant_pos.le))

theorem finite_path (hi : IncludesLines A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (ha : accept L.target T = p) (hc : Responds L T A' η) (htot : L.cost ≤ c) :
    FinitePath D ε η p c := by
  refine ⟨Y,inferInstance,L.amplitude,L.length,T,h.test ht,?_,?_,?_⟩
  · rwa [Run.target,h.valid.pure] at ha
  · rwa [h.valid.cost_eq] at htot
  · intro V hv
    have hh := hc.lines hi V hv
    rwa [h.valid.pure] at hh

theorem unitary_special (hi : IncludesLines A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε ≤ 1)
    (hr : Arc.errors (accept L.target T) η) (hc : Responds L T A' η) :
    Arc.cost ε η ≤ 363 * L.cost := by
  have hh := h.finite_path hi ht rfl hc le_rfl
  obtain ⟨Y',hY',F,N,T',hf,ha,hc',hq⟩ := hh
  let _ := hY'
  refine Arc.amount hr he he' (by rw [← ha];exact (hf.endpoint hd he' hq).trans hc') ?_
  intro h'
  have hs := hr.reliable
  have hp : η ≤ pathAcceptance F T' 1 := by
    rw [ha]
    rcases hs with ⟨hp,_,h1⟩ | ⟨hp,_,h1⟩ <;> linarith
  have hu := Arc.price hf hd (by linarith) h' hs.interior hp hq
  rw [ha] at hu
  have hv := (hs.log_loss (h.accepted ht)).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have h0 := Arc.floor he h'
  exact hv.trans (by
    rw [← mul_assoc]
    exact mul_le_mul (by linarith [Arc.scale_bound he h']) hc' (calls_nonneg _ _) (by linarith))

end Adaptive
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
