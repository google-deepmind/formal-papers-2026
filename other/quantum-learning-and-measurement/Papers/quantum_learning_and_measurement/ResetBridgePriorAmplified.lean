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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

open Finset
variable {γ : ℝ} {C : Criterion D} {Y : Ω → Mat D}

/-- `Confident` is given by `∀ H, Admissible H → ∃ S : Finset Ω, 1/2 + γ ≤ ∑ y ∈ S, p H y ∧ ∀ y ∈
S, C.gap (s.base H) (Y y) ≤ ε`. -/
def Confident (C : Criterion D) (s : Split D d) (p : Mat d → Ω → ℝ)
    (Y : Ω → Mat D) (ε γ : ℝ) : Prop :=
  ∀ H, Admissible H → ∃ S : Finset Ω, 1/2 + γ ≤ ∑ y ∈ S, p H y ∧
    ∀ y ∈ S, C.gap (s.base H) (Y y) ≤ ε

theorem loss_average {I : Type} [Fintype I] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p₀ : I → ℝ) (hp : ∀ z, 0 ≤ p₀ z) (ht : ∑ z, p₀ z = 1)
    (M : Finset I) (hm : (∑ z ∈ M, p₀ z) ≤ 1 / 1024) (l : I → ℝ)
    (hg : ∀ z ∉ M, l z ≤ a) (hf : ∀ z, l z ≤ b) :
    ∑ z, p₀ z * l z ≤ a + b/1024 := by
  classical
  calc
    _ ≤ ∑ z, (p₀ z * a + if z ∈ M then p₀ z * b else 0) := by
      refine sum_le_sum fun z _ => ?_
      split
      · exact (mul_le_mul_of_nonneg_left (hf z) (hp z)).trans
          (le_add_of_nonneg_left (mul_nonneg (hp z) ha))
      · next hz => simpa using mul_le_mul_of_nonneg_left (hg z hz) (hp z)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,ht,one_mul,← sum_filter]
      have he : univ.filter (fun z => z ∈ M) = M := by ext; simp
      rw [he,← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hm hb]

variable [Nonempty D]

theorem estimate_average (hs : s.DoublesTrace) (hp : Regular q p L)
    (hd : Fintype.card D ≤ 3 * Fintype.card d)
    (he : 0 < ε) (he' : 48 * gain * ε ≤ 1) (hγ : 0 < γ)
    (hc : Confident C s p Y ε γ)
    (hx : x ∈ region s q (width (Fintype.card D) ε)) :
    risk q (trial p (copies γ))
      (C.projected s q (width_pos (Fintype.card_pos (α := D)) he) Y ε) x ≤
      3 * Fintype.card κ * width (Fintype.card D) ε ^ 2 / 256 := by
  have hh := width_pos (Fintype.card_pos (α := D)) he
  have ha := region_physical hs hh (width_admissible (Fintype.card_pos (α := D)) he') hx
  obtain ⟨e,he₀,_⟩ := hp.local_info _ ha
  have ht : ∑ y, p (coord q x) y = 1 := by rw [← he₀.base,e.total]
  have hn (y : Ω) : 0 ≤ p (coord q x) y := by rw [← he₀.base]; exact e.nonneg _
  obtain ⟨S,hS,hgood⟩ := hc _ ha
  let r := Fintype.card κ * width (Fintype.card D) ε ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  refine le_trans (loss_average (a := r/128) (b := 4*r) (by positivity) (by positivity)
    (weight (p (coord q x))) (weight_pos hn) (weight_one ht (copies γ)) _
    (minority_bound hn ht S hS hγ)
    (fun w => loss (C.projected s q hh Y ε w) x) ?_ ?_) ?_
  · intro w hw
    have hw' : copies γ < 2 * (votes S w).card := by simpa [minority] using hw
    have hw'' := C.projected_trace s q hh (Y := Y) hx hgood hw'
    exact (loss_success hh hs (C.nearest_mem s q hh _) hx hw'').trans
      (success_small (Fintype.card_pos (α := D)) (dimension q hd) ε)
  · intro w
    exact (loss_failure (C.nearest_mem s q hh _) hx).trans_eq (by unfold r; ring)
  · unfold r
    exact le_of_eq (by ring)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
