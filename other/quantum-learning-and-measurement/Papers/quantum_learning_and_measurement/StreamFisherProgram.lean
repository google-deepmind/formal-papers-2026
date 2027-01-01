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

public import Papers.quantum_learning_and_measurement.StreamBase
public import Papers.quantum_learning_and_measurement.PhaseCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The list phase score

The real-overlap requirement is imposed separately at every site.
Each local loss is nonnegative by the unit disk estimate for a cross block.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)]
variable {X D Z : ∀ i, Mat (n i)}

/-- `listLoss` is given by `∑ i, (1-rp (X i) (Z i))`. -/
def listLoss (X Z : ∀ i, Mat (n i)) : ℝ := ∑ i, (1-rp (X i) (Z i))

/-- `listSlope` is given by `∑ i, (D i * Z i).trace.im`. -/
def listSlope (D Z : ∀ i, Mat (n i)) : ℝ := ∑ i, (D i * Z i).trace.im

/-- `phaseScore` is given by `(1-listLoss X Z/3)^3 * listSlope D Z`. -/
def phaseScore (X D Z : ∀ i, Mat (n i)) : ℝ :=
  (1-listLoss X Z/3)^3 * listSlope D Z

variable [∀ i, DecidableEq (n i)] {V : Spaces n}

/-- `phaseSet` is given by `{Z | (∀ i, cross (V i) (Z i)) ∧ (∀ i, (X i * Z i).trace.im = 0) ∧
listLoss X Z ≤ 1/2}`. -/
def phaseSet (V : Spaces n) (X : ∀ i, Mat (n i)) : Set (∀ i, Mat (n i)) :=
  {Z | (∀ i, cross (V i) (Z i)) ∧
       (∀ i, (X i * Z i).trace.im = 0) ∧ listLoss X Z ≤ 1/2}

/-- `rSigma` is given by `sSup (phaseScore X D '' phaseSet V X)`. -/
def rSigma (V : Spaces n) (X D : ∀ i, Mat (n i)) : ℝ :=
  sSup (phaseScore X D '' phaseSet V X)

lemma listLoss_nonneg (hx : ∀ i, proc (V i) (X i)) (hz : ∀ i, cross (V i) (Z i)) :
    0 ≤ listLoss X Z :=
  Finset.sum_nonneg fun i _ => (hz i).loss_nonneg (hx i)

lemma diagonal_mem (hx : ∀ i, proc (V i) (X i)) (hf : ∀ i, tester (V i) (Z i)) :
    Z ∈ phaseSet V X := by
  refine ⟨fun i => (hf i).cross_self,fun i => by rw [(hf i).2 _ (hx i),Complex.one_im],?_⟩
  simp only [listLoss,fun i => (hf i).rp_eq (hx i),sub_self,Finset.sum_const_zero]
  norm_num

omit [Fintype ι] [∀ i, DecidableEq (n i)] in
lemma tangent_hermitian {U W : ∀ i, Mat (n i)}
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ) (i : ι) : (D i).IsHermitian := by
  simp [Matrix.IsHermitian,hD i,add_comm]

variable [∀ i, Nonempty (n i)]

lemma phaseSet_compact (V : Spaces n) (X : ∀ i, Mat (n i)) :
    IsCompact (phaseSet V X) := by
  have hc : IsCompact {Z : ∀ i, Mat (n i) | ∀ i, cross (V i) (Z i)} :=
    isCompact_pi_infinite (s := fun i => {Y | cross (V i) Y}) fun i => cross_compact (V i)
  have h₁ : IsClosed {Z : ∀ i, Mat (n i) | ∀ i, (X i * Z i).trace.im = 0} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have h₂ : IsClosed {Z | listLoss X Z ≤ 1/2} :=
    isClosed_le (by unfold listLoss rp; fun_prop) continuous_const
  exact hc.inter_right (h₁.inter h₂)

/-- The phase score is an attained maximum on the product of the local cross sets. -/
theorem rSigma_greatest (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (D : ∀ i, Mat (n i)) :
    IsGreatest (phaseScore X D '' phaseSet V X) (rSigma V X D) := by
  have hn : (phaseSet V X).Nonempty := ⟨_,diagonal_mem hx (fun i => uniform_tester (hv i))⟩
  have hc : Continuous (phaseScore X D) := by unfold phaseScore listLoss listSlope rp; fun_prop
  obtain ⟨Z,hz,hm⟩ := (phaseSet_compact V X).exists_isMaxOn hn hc.continuousOn
  have h : IsGreatest (phaseScore X D '' phaseSet V X) (phaseScore X D Z) := by
    refine ⟨⟨Z,hz,rfl⟩,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    exact isMaxOn_iff.mp hm _ hy
  rw [rSigma,h.csSup_eq]
  exact h

lemma score_le_sigma (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (D : ∀ i, Mat (n i)) (hz : Z ∈ phaseSet V X) : phaseScore X D Z ≤ rSigma V X D :=
  (rSigma_greatest hv hx D).2 ⟨Z,hz,rfl⟩

lemma rSigma_nonneg (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hd : ∀ i, (D i).IsHermitian) : 0 ≤ rSigma V X D := by
  have h := score_le_sigma hv hx D (diagonal_mem hx fun i => uniform_tester (hv i))
  rwa [phaseScore,listSlope,Finset.sum_eq_zero
    (fun i _ => trace_im_zero (hd i) (uniform_tester (hv i)).1.isHermitian),mul_zero] at h


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
