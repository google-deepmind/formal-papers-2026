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

public import Papers.quantum_learning_and_measurement.FisherReceiver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One qubit suffices for a thirtieth of joint Fisher information
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

open QuantumLearning.CombFactor Filter Topology

variable {P : List Port} {M : ℕ} {t l r : ℝ} {c : ℝ → Circuit P} {z : ℝ → ℂ}

/-- Probability of one ordered record of fresh independent uses,
computed directly from the causal tester output states. -/
def recordLaw (T : Tester P (history P)) (E : history P → Sq P ℂ)
    (c : ℝ → Circuit P) (z : ℝ → ℂ) (y : Fin M → history P) (x : ℝ) :=
  ∏ i, observed T (E (y i)) (c x) (z x)

/-- `repeatedInformation` is given by `∑ y : Fin M → history P, if 0 < recordLaw T E c z y t then
deriv (recordLaw T E c z y) t ^ 2 / recordLaw T E c z y t else 0`. -/
def repeatedInformation (M : ℕ) (T : Tester P (history P)) (E : history P → Sq P ℂ)
    (c : ℝ → Circuit P) (z : ℝ → ℂ) (t : ℝ) :=
  ∑ y : Fin M → history P, if 0 < recordLaw T E c z y t then
    deriv (recordLaw T E c z y) t ^ 2 / recordLaw T E c z y t else 0

theorem repeated_eq (T : Tester P (history P)) (E G : history P → Sq P ℂ)
    (hg : ∀ j, (G j).PosSemidef) (he : ∀ j C w, observed T (E j) C w = rp (G j) (C.scaled w))
    (ht : t ∈ Set.Ioo l r) (hc : ∀ x ∈ Set.Ioo l r, (c x).ValidAt (z x)) (M : ℕ) :
    repeatedInformation M T E c z t =
      lawInformation (independent M G) (fun x => (c x).scaled (z x)) t := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have hh : recordLaw T E c z y =ᶠ[𝓝 t]
      outcomeLaw (independent M G) (fun x => (c x).scaled (z x)) y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hp := ((c x).physical _ (hc x hx)).1
    simp only [recordLaw,he,outcomeLaw,independent_weight hp hg,recordWeight]
  rw [hh.eq_of_nhds,hh.deriv_eq]

/-- No derivative of the hidden implementation or choice of purification
is required. The observable laws in this statement come from ordinary
tester isometries, a POVM, and the sequential or parallel parity bit. -/
theorem physical_thirty {D : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (ht : t ∈ Set.Ioo l r)
    (hc : ∀ x ∈ Set.Ioo l r, (c x).ValidAt (z x))
    (hf : HasDerivAt (fun x => (c x).scaled (z x)) D t) (hm : 1 ≤ M) :
    let X := (c t).scaled (z t)
    let V := portSpace P
    ∃ (T : Tester P (history P)) (E : history P → Sq P ℂ)
      (a d : Arm P) (u : ℂ) (j : ℝ),
      (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) = 1 ∧ u * conj u = 1 ∧
      (∀ i, axes hm u i * conj (axes hm u i) = 1) ∧
      repeatedInformation M T E c z t = M * jStar V X D ∧
      bitInformation (fun x => circuitAccept a d u M (c x) (z x)) t = j ∧
      bitInformation (fun x => parallelAccept a d u hm (c x) (z x)) t = j ∧
      R V M X D ^ 2 ≤ j ∧ j ≤ jAll V M X D ∧
      jAll V M X D ≤ 30 * (if R V M X D ^ 2 ≤ M*jStar V X D
        then repeatedInformation M T E c z t else j) := by
  let _ := history_nonempty P ha ho
  let f := fun x => (c x).scaled (z x)
  have hp (x : ℝ) (hx : x ∈ Set.Ioo l r) : proc (portSpace P) (f x) :=
    (c x).physical _ (hc x hx)
  have hv := portSpace_traceless P
  obtain ⟨G,_,_,hg,htest,hfloor,_,_,_,he,_⟩ := attained_curve_designs hv ht hp hf hm
  obtain ⟨T,E,heff,h1,hw⟩ := regular_receiver ha ho hg htest hfloor
  obtain ⟨a,d,u,j,hu,haxes,hlo,hhi,hc₁,hc₂⟩ := R_physical_curve ha ho ht hc hf hm
  have hi := (repeated_eq T E G hg hw ht hc M).trans he
  refine ⟨T,E,a,d,u,j,heff,h1,hu,haxes,hi,hc₁,hc₂,hlo,hhi,?_⟩
  have h := (two_programs hv ht hp hf hm).2
  rw [lawValues_eq _ M (hp t ht).1 hf] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  next hs => rw [hi,max_eq_left hs]
  next hs => rw [max_eq_right (le_of_not_ge hs)]; exact hlo

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
