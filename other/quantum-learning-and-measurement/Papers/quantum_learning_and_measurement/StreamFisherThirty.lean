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

public import Papers.quantum_learning_and_measurement.StreamFisherUpper
public import Papers.quantum_learning_and_measurement.StreamFisherParity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-program Fisher theorem for arbitrary finite lists

All joint measurements are normalized on products. The left bound uses
unregularized one-site suprema, the right bound uses finite local designs.
The comparison of designs is evaluated by differentiating actual outcome laws.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Metrology (jOne jStar testerFloor oneFisher)

variable {ι : Type} [Fintype ι]
variable [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] {V : Spaces n} {X D U W : ∀ i, Mat (n i)}

theorem metrology_lower (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    max (∑ i, jOne (V i) (X i) (D i)) (rSigma V X D ^ 2) ≤ jAll V X D :=
  max_le (independent_lower hv hx hX hD hr) (phase_lower hv hx hX hD hr)

variable {f : ℝ → ∀ i, Mat (n i)} {l t u : ℝ}

/-- The two inequalities for the actual finite-outcome law supremum.
The path need only be differentiable at the reference point, site by site. -/
theorem two_programs (hv : ∀ i, traceless (V i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    let J := sSup {j | ∃ (m : ℕ) (H : Fin m → Mat (∀ i, n i)),
      (∀ y, (H y).PosSemidef) ∧ normalized V (∑ y, H y) ∧ j = lawInformation H f t}
    max (∑ i, jOne (V i) (f t i) (D i)) (rSigma V (f t) D ^ 2) ≤ J ∧
      J ≤ 30 * max (∑ i, jStar (V i) (f t i) (D i)) (rSigma V (f t) D ^ 2) := by
  obtain ⟨U,W,hX,hD,hr⟩ := curve_data ht hp hf
  dsimp only
  rw [law_jAll V (fun i => (hp t ht i).1) hf]
  exact ⟨metrology_lower hv (hp t ht) hX hD hr,upper_thirty hv (hp t ht) hX hD hr⟩

/-- Both designs exist simultaneously. Choose from their known certificates,
without differentiating through the choice or the design. -/
theorem attained_thirty (hv : ∀ i, traceless (V i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    ∃ (G : ∀ i, n i → Mat (n i)) (F Z : ∀ i, Mat (n i)) (H K : Mat (∀ i, n i)),
      (∀ i y, (G i y).PosSemidef) ∧
      (∀ i, tester (V i) (∑ y, G i y)) ∧ (∀ i, testerFloor (n i) ≤ ∑ y, G i y) ∧
      (∀ i, oneFisher (G i) (f t i) (D i) = jStar (V i) (f t i) (D i)) ∧
      (∀ y, (independent G y).PosSemidef) ∧ normalized V (∑ y, independent G y) ∧
      Parity V (f t) D F Z H K ∧ phaseScore (f t) D Z = rSigma V (f t) D ∧
      lawInformation (independent G) f t = ∑ i, jStar (V i) (f t i) (D i) ∧
      (499/500 : ℝ) * (∑ i, jOne (V i) (f t i) (D i)) ≤ lawInformation (independent G) f t ∧
      rSigma V (f t) D ^ 2 ≤ lawInformation (bitEffects H K) f t ∧
      max (lawInformation (independent G) f t) (lawInformation (bitEffects H K) f t) ≤
        jAll V (f t) D ∧
      jAll V (f t) D ≤ 30 *
        (if rSigma V (f t) D ^ 2 ≤ ∑ i, jStar (V i) (f t i) (D i)
          then lawInformation (independent G) f t else lawInformation (bitEffects H K) f t) := by
  have hx := hp t ht
  obtain ⟨U,W,hX,hD,hr⟩ := curve_data ht hp hf
  obtain ⟨G,hg,htest,hfloor,hsite,hi,hn,he,hlo⟩ := independent_design hv ht hp hf
  obtain ⟨Z,_,_,F,H,K,_,_,_,hs,hp',hfi⟩ := attained_phase hv hx (tangent_hermitian hD) hr
  have hlaw := lawInformation_eq (fun i => (hx i).1) hf hp'.test.bit_test.1
  have hpar := hfi.trans_eq hlaw.symm
  refine ⟨G,F,Z,H,K,hg,htest,hfloor,hsite,hi,hn,hp',hs,he,hlo,hpar,?_,?_⟩
  · rw [lawInformation_eq (fun i => (hx i).1) hf hi,hlaw]
    exact max_le (fisher_le_jAll hv hx hX hD hr hi hn)
      (fisher_le_jAll hv hx hX hD hr hp'.test.bit_test.1 hp'.test.bit_test.2)
  refine (upper_thirty hv hx hX hD hr).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  next h => rw [max_eq_left h,he]
  next h => rw [max_eq_right (le_of_not_ge h)]; exact hpar


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
