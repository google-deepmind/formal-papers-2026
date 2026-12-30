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

public import Papers.quantum_learning_and_measurement.StreamFisherSplit
public import Papers.quantum_learning_and_measurement.StreamFisherLocal
public import Papers.quantum_learning_and_measurement.StreamFisherProgram
public import Papers.quantum_learning_and_measurement.StreamFisherSum
public import Papers.quantum_learning_and_measurement.FisherQuotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The heterogeneous Fisher upper bound
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Metrology (optimal_amplitude jOne jStar cq cq_ge jOne_nonneg design_slack regular_fraction)
open ListFI

variable {ι : Type} [Fintype ι]
variable [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] {V : Spaces n} {X D U W : ∀ i, Mat (n i)}

/-- The envelope retains the same unrounded comparison as the equal-site problem. -/
theorem upper_exact (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    jAll V X D ≤ (547/100)^2 *
      max (∑ i, jOne (V i) (X i) (D i)) (rSigma V X D ^ 2) := by
  choose T s ht hs ha hj using fun i => optimal_amplitude (hv i) (hX i) ⟨W i,hD i⟩
  obtain ⟨q,hq,b,hb,hw⟩ := separate hv hx hX ht hr
  have hc : 0 < cq (lengthQ q) := lt_of_lt_of_le zero_lt_one (cq_ge _)
  choose F S hf hS hw' using hw
  choose Z hz hi hy hv' using fun i =>
    site (hx i) (hX i) (ht i) (hs i) (ha i)
      (div_nonneg (hq.1 i) hc.le) (hf i) (hS i) (hw' i)
  obtain ⟨hy₁,hy₂⟩ := sum_loss hq (w := fun i => 1-rp (X i) (Z i)) hy
  have hR := score_le_sigma hv hx D (Z := Z) ⟨hz,hi,hy₂⟩
  have hR' := rSigma_nonneg hv hx (tangent_hermitian hD)
  have hup := assemble hq (jAll_nonneg hv hx hX hD hr) hb
    (s := s) (v := fun i => (D i * Z i).trace.im) hv' hy₁ hR' hR
  simpa only [hj] using hup

/-- Rounding after the regularization cost gives the factor 30. -/
theorem upper_thirty (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    jAll V X D ≤ 30 *
      max (∑ i, jStar (V i) (X i) (D i)) (rSigma V X D ^ 2) := by
  refine design_slack (Finset.sum_nonneg fun i _ => jOne_nonneg (hv i) (hX i) (hD i))
    (sq_nonneg _) ?_ (upper_exact hv hx hX hD hr)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => regular_fraction (hv i) (hX i) ⟨W i,hD i⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
