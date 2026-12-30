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

public import Papers.quantum_learning_and_measurement.StopBridgeArcSpecial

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

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace ErrorRate
variable {L : ℝ} {M : Set ℝ}

theorem exponential (hl : 0 ≤ L) (hc : ∀ x : ℝ, η ≤ x → 0 < x → x < 1 →
    log (1/x) ≤ L) : exp (-L) ≤ η := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h (exp_pos _))
  have hx0 : 0 < x := (le_max_right η 0).trans_lt hx
  have hx1 := hx'.trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr hl))
  have h1 := hc x ((le_max_left _ _).trans hx.le) hx0 hx1
  have h2 := log_lt_log hx0 hx'
  rw [log_exp] at h2
  rw [one_div,log_inv] at h1
  linarith

theorem risk (hm : M.Nonempty) (hl : 0 ≤ L)
    (hc : ∀ η ∈ M, ∀ x : ℝ, η ≤ x → 0 < x → x < 1 → log (1/x) ≤ L) :
    exp (-L) ≤ sInf M ∧ -log (sInf M) ≤ L := by
  have hh : exp (-L) ≤ sInf M := le_csInf hm fun η h => exponential hl (hc η h)
  have h := log_le_log (exp_pos _) hh
  rw [log_exp] at h
  exact ⟨hh,by linarith⟩

theorem cap (hm : M.Nonempty) (hl : 0 ≤ L)
    (hc : ∀ η ∈ M, ∀ x : ℝ, η ≤ x → 0 < x → x < 1 → log (1/x) ≤ L) :
    0 < sInf M ∧ -log (sInf M) ≤ L := by
  obtain ⟨h1,h2⟩ := risk hm hl hc
  exact ⟨(exp_pos _).trans_le h1,h2⟩

theorem cap_or_empty (hl : 0 ≤ L)
    (hc : ∀ η ∈ M, ∀ x : ℝ, η ≤ x → 0 < x → x < 1 → log (1/x) ≤ L) :
    M = ∅ ∨ 0 < sInf M ∧ -log (sInf M) ≤ L := by
  rcases M.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr (cap h hl hc)

end ErrorRate
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
