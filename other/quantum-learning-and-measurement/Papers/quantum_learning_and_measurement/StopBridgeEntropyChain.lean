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

public import Papers.quantum_learning_and_measurement.StopBridgeEntropyScale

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

/-- `path` is given by `P u.1 * r u.1 u.2`. -/
def path {Z : X → Type} (P : X → ℝ) (r : (x : X) → Z x → ℝ) (u : Σ x, Z x) :=
  P u.1 * r u.1 u.2

theorem Law.compose {Z : X → Type} [∀ x, Fintype (Z x)] {r : (x : X) → Z x → ℝ}
    (hp : Law P) (hr : ∀ x, Law (r x)) : Law (path P r) := by
  refine ⟨fun u => mul_nonneg (hp.pos u.1) ((hr u.1).pos u.2),?_⟩
  rw [Fintype.sum_sigma]
  simp only [path,← Finset.mul_sum,fun x => (hr x).total,mul_one,hp.total]

theorem chain {Z : X → Type} [∀ x, Fintype (Z x)] {r s : (x : X) → Z x → ℝ}
    (hp : Law P) (hq : Law Q) (hr : ∀ x, Law (r x)) (hs : ∀ x, Law (s x)) :
    divergence (path P r) (path Q s) =
      divergence P Q + ∑ x, ENNReal.ofReal (P x) * divergence (r x) (s x) := by
  rw [divergence,Fintype.sum_sigma,divergence,← sum_add_distrib]
  exact sum_congr rfl fun x _ => (hr x).scaled (hs x) (hp.pos x) (hq.pos x)

theorem law_normalize (hp : ∀ x, 0 ≤ P x) (ht : 0 < ∑ x, P x) :
    Law (fun x => P x / ∑ i, P i) := by
  refine ⟨fun x => div_nonneg (hp x) ht.le,?_⟩
  rw [← sum_div,div_self ht.ne']

theorem log_sum (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) :
    klTerm (∑ x, P x) (∑ x, Q x) ≤ divergence P Q := by
  have hp' := sum_nonneg (s:=univ) fun x _ => hp x
  have hq' := sum_nonneg (s:=univ) fun x _ => hq x
  rcases hp'.eq_or_lt with ht | ht
  · have he : ∀ x, P x = 0 := fun x => le_antisymm
      ((single_le_sum (fun i _ => hp i) (mem_univ x)).trans ht.ge) (hp x)
    rw [← ht,klTerm_zero,divergence,ENNReal.ofReal_sum_of_nonneg (fun x _ => hq x)]
    exact sum_le_sum fun x _ => by rw [he x,klTerm_zero]
  rcases hq'.eq_or_lt with hs | hs
  · obtain ⟨x,hx⟩ : ∃ x, 0 < P x := by
      by_contra! h
      exact ht.not_ge (sum_nonpos fun x _ => h x)
    have hx' := (single_le_sum (fun i _ => hq i) (mem_univ x)).trans hs.ge
    rw [divergence_top hx (le_antisymm hx' (hq x))]
    exact le_top
  have hh := (law_normalize hp ht).scaled (law_normalize hq hs) ht.le hs.le
  simp only [mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ hs.ne'] at hh
  rw [hh]
  exact le_add_right le_rfl

end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
