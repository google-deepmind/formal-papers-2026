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

public import Papers.quantum_learning_and_measurement.StopBridgeFaults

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

theorem accepted (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    accept L.target T ∈ Set.Icc (0:ℝ) 1 :=
  h.valid.target.accept_mem ht

theorem linear (hs : Standard A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ accept L.target T)
    (hc : Responds L T A' η) :
    Resources.linear (dim D) ε * binary (accept L.target T) η ≤ 12*π * L.cost := by
  have he : accept L.target T = pathAcceptance L.amplitude T 1 := by
    rw [Run.target,h.valid.pure]
    rfl
  rw [he] at ha ⊢
  rw [h.valid.cost_eq,Resources.linear,dim]
  rcases hs.full with ho | hall
  · have hh : ∀ V, qualifies ε V → pathAcceptance L.amplitude T V ≤ η := by
      intro V hv
      have hm := hc.lines hs.unitary V hv
      rwa [h.valid.pure] at hm
    have hp := (h.test ht).price ho hr ha hh
    have h0 := hs.range
    field_simp at hp ⊢
    linarith
  · exact Noise.process_price (h.process ht) (hc.channels hall) hs.size hs.range hs.upper hr ha

theorem price (hs : Standard A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hr : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ accept L.target T)
    (hc : Responds L T A' η) :
    Resources.cost (dim D) S ε * binary (accept L.target T) η ≤
      Resources.constant * L.cost := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hs.size)
  exact Resources.combine D h.nonneg hs.range (binary_nonneg (h.accepted ht) hr)
    h.valid.cost_nonneg (h.linear hs ht hr ha hc)
    (fun he => h.decision hs.size hs.range he ht hr ha (hc.lines hs.unitary))

theorem confidence (hs : Standard A' ε) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1)
    (hr : reliable (accept L.target T) η) (hc : Responds L T A' η) :
    Resources.cost (dim D) S ε * log (1/η) ≤ 6 * Resources.constant * L.cost := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hs.size)
  have ha : η ≤ accept L.target T := by
    rcases hr with ⟨hp,_,hη⟩ | ⟨hp,_,hη⟩ <;> linarith
  have hh := h.price hs ht hr.interior ha hc
  have hc' := mul_le_mul_of_nonneg_left (hr.log_loss (h.accepted ht))
    (Resources.cost_pos _ (dim_pos (n:=D)) hs.range S).le
  linarith only [hh,hc']

end Adaptive
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
