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

public import Papers.quantum_learning_and_measurement.PhaseFisherDesigns
public import Papers.quantum_learning_and_measurement.FisherLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information in the physical outcome probabilities on a process curve

Only the process matrix curve is differentiated. The same pair of
controlled testers works for any choice of circuit representatives along
the curve. Zero-probability outcomes are explicitly omitted.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

open Metrology Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {D : Mat n} {m : ℕ} {t l r : ℝ} {f : ℝ → Mat n}

/-- The binary information written directly in terms of the acceptance law. -/
def bitInformation (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (if 0 < p t then deriv p t ^ 2 / p t else 0) +
  (if 0 < 1-p t then deriv (fun x => 1-p x) t ^ 2 / (1-p t) else 0)

omit [DecidableEq n] in
theorem bitInformation_eq {p : ℝ → ℝ} {H K : Mat (Fin m → n)}
    (hp : p =ᶠ[𝓝 t] fun x => rp H (copies m (f x)))
    (hq : (fun x => 1 - p x) =ᶠ[𝓝 t] fun x => rp K (copies m (f x))) :
    bitInformation p t = lawInformation (bitEffects H K) f t := by
  have h₁ : p =ᶠ[𝓝 t] outcomeLaw (bitEffects H K) f true := hp
  have h₀ : (fun x => 1-p x) =ᶠ[𝓝 t] outcomeLaw (bitEffects H K) f false := hq
  have hq' : 1-p t = outcomeLaw (bitEffects H K) f false t := h₀.eq_of_nhds
  rw [bitInformation, lawInformation, Fintype.sum_bool,
    h₀.deriv_eq, h₁.deriv_eq, hq', h₁.eq_of_nhds]

variable [Nonempty n]

/-- The comparison follows from an ordinary derivative at an interior
point. The right hand side ranges over actual finite outcome laws. -/
theorem metrology_curve_lower (hv : traceless V) (ht : t ∈ Set.Ioo l r)
    (hp : ∀ x ∈ Set.Ioo l r, proc V (f x)) (hf : HasDerivAt f D t) (hm : 1 ≤ m) :
    max (m * jOne V (f t) D) ((R V m (f t) D)^2) ≤
      sSup {j | ∃ (q : ℕ) (H : Fin q → Mat (Fin m → n)), (∀ i, (H i).PosSemidef) ∧
        normalized V (∑ i, H i) ∧ j = lawInformation H f t} := by
  have hx := hp t ht
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨_,_,_,_,_,had⟩ := curve_data ht hp hf hU
  rw [lawValues_eq V m hx.1 hf]
  exact metrology_lower hv hx hU had hm

/-- The two optimized finite experiments evaluated by differentiating
their physical outcome probabilities. -/
theorem attained_curve_designs (hv : traceless V) (ht : t ∈ Set.Ioo l r)
    (hp : ∀ x ∈ Set.Ioo l r, proc V (f x)) (hf : HasDerivAt f D t) (hm : 1 ≤ m) :
    ∃ (G : n → Mat n) (H K : Mat (Fin m → n)),
      (∀ i, (G i).PosSemidef) ∧ tester V (∑ i, G i) ∧ testerFloor n ≤ ∑ i, G i ∧
      (∀ y, (independent m G y).PosSemidef) ∧ normalized V (∑ y, independent m G y) ∧
      joint V H K ∧ lawInformation (independent m G) f t = m * jStar V (f t) D ∧
      499/500 * (m * jOne V (f t) D) ≤ lawInformation (independent m G) f t ∧
      (R V m (f t) D)^2 ≤ lawInformation (bitEffects H K) f t ∧
      499/500 * max (m * jOne V (f t) D) ((R V m (f t) D)^2) ≤
        max (lawInformation (independent m G) f t) (lawInformation (bitEffects H K) f t) ∧
      max (lawInformation (independent m G) f t) (lawInformation (bitEffects H K) f t) ≤
        jAll V m (f t) D := by
  have hx := hp t ht
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨_,_,_,_,hz,had⟩ := curve_data ht hp hf hU
  obtain ⟨G,_,_,_,_,H,K,hg,htest,hfloor,_,hi,hn,he,hlo,_,_,_,_,hj,_,hfi,hb,hup⟩ :=
    attained_fisher_designs hv hx hU had hz hm
  refine ⟨G,H,K,hg,htest,hfloor,hi,hn,hj,?_⟩
  rw [lawInformation_eq hx.1 hf hi, lawInformation_eq hx.1 hf hj.bit_test.1]
  exact ⟨he,hlo,hfi,hb,hup⟩

open QuantumLearning.CombFactor

/-- The qubit and the local GHZ parity bit have exactly the same
information, computed from the ordinary derivatives of their observed
acceptance probabilities. The circuit representatives may vary freely. -/
theorem R_physical_curve {P : List Port} {D : Sq P ℂ} {c : ℝ → Circuit P} {z : ℝ → ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (ht : t ∈ Set.Ioo l r)
    (hc : ∀ x ∈ Set.Ioo l r, (c x).ValidAt (z x))
    (hf : HasDerivAt (fun x => (c x).scaled (z x)) D t) (hm : 1 ≤ m) :
    ∃ (a d : Arm P) (u : ℂ) (j : ℝ), u * conj u = 1 ∧
      (∀ i, axes hm u i * conj (axes hm u i) = 1) ∧
      R (portSpace P) m ((c t).scaled (z t)) D ^ 2 ≤ j ∧
      j ≤ jAll (portSpace P) m ((c t).scaled (z t)) D ∧
      bitInformation (fun x => circuitAccept a d u m (c x) (z x)) t = j ∧
      bitInformation (fun x => parallelAccept a d u hm (c x) (z x)) t = j := by
  let f := fun x => (c x).scaled (z x)
  have hp (x : ℝ) (hx : x ∈ Set.Ioo l r) : proc (portSpace P) (f x) :=
    (c x).physical (z x) (hc x hx)
  obtain ⟨U,hU⟩ := constant_square (hp t ht).1
  obtain ⟨_,hx,_,_,_,had⟩ := curve_data ht hp hf hU.symm
  obtain ⟨_,a,d,u,H,K,_,_,_,_,hu,haxes,hj,hl,hr,hprob⟩ :=
    R_physical_fisher ha ho hx hU.symm had hm
  have hbit := lawInformation_eq hx.1 hf hj.bit_test.1
  refine ⟨a,d,u,_,hu,haxes,hl,hr,?_,?_⟩
  · refine Eq.trans (bitInformation_eq ?_ ?_) hbit
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hxt
      exact (hprob _ _ (hc x hxt)).1
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hxt
      exact (congrArg (fun w => 1-w) (protocols_equal a d u hm (hc x hxt)).symm).trans
        (hprob _ _ (hc x hxt)).2.2
  · refine Eq.trans (bitInformation_eq ?_ ?_) hbit
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hxt
      exact (hprob _ _ (hc x hxt)).2.1
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hxt
      exact (hprob _ _ (hc x hxt)).2.2


end Phase
end

end Papers.quantum_learning_and_measurement
