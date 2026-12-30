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

public import Papers.quantum_learning_and_measurement.StreamValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint probabilities on a family of nonidentical devices

The product rule identifies the derivative of each probability with the
single-slot insertion sum. An interior null outcome has zero derivative.
The information uses the probabilities and their ordinary derivatives.
-/

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Topology

noncomputable section
namespace Phase.Stream

open Phase.Metrology (derivative_entry hasDerivAt_rp rp_sum)

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {D : ∀ i, Mat (n i)} {f : ℝ → ∀ i, Mat (n i)}
  {t l u : ℝ} {H : Ω → Mat (∀ i, n i)}

omit [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)] in
lemma tensor_entry_derivative [∀ i, Finite (n i)] (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (x y : ∀ i, n i) :
    HasDerivAt (fun v => tensor (f v) x y) (tangent (f t) D x y) t := by
  classical
  let _ : ∀ i, Fintype (n i) := fun i => Fintype.ofFinite (n i)
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i v => f v i (x i) (y i))
    (f' := fun i => D i (x i) (y i)) (fun i _ => derivative_entry (hf i) _ _)
  rw [tangent, Matrix.sum_apply]
  simp only [slot_apply, mul_comm (D _ _ _), tensor_apply]
  exact h

omit [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)] in
theorem tensor_derivative [∀ i, Finite (n i)] (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    HasDerivAt (fun v => tensor (f v)) (tangent (f t) D) t := by
  classical
  let _ : ∀ i, Fintype (n i) := fun i => Fintype.ofFinite (n i)
  have h : HasDerivAt (fun v => fun x y => tensor (f v) x y)
      (fun x y => tangent (f t) D x y) t :=
    hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => tensor_entry_derivative hf x y
  exact h

/-- Probability of the actual observed label with the experiment held fixed. -/
def outcomeLaw (H : Ω → Mat (∀ i, n i)) (f : ℝ → ∀ i, Mat (n i)) (y : Ω) (v : ℝ) : ℝ :=
  rp (H y) (tensor (f v))

omit [∀ i, DecidableEq (n i)] in
theorem law_derivative (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (H : Ω → Mat (∀ i, n i)) (y : Ω) :
    HasDerivAt (outcomeLaw H f y) (rp (H y) (tangent (f t) D)) t := by
  classical
  exact hasDerivAt_rp (tensor_derivative hf) _

theorem null_law_derivative (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (hH : ∀ y, (H y).PosSemidef) {y : Ω} (hz : outcomeLaw H f y t = 0) :
    deriv (outcomeLaw H f y) t = 0 := by
  have h : IsLocalMin (outcomeLaw H f y) t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [hz]
    exact rp_nonneg (hH y) (tensor_psd fun i => (hp x hx i).1)
  rw [(law_derivative hf _ _).deriv]
  exact h.hasDerivAt_eq_zero (law_derivative hf _ _)

theorem law_normalized [Fintype Ω] (ht : normalized V (∑ y, H y))
    (hx : ∀ i, proc (V i) (f t i)) : ∑ y, outcomeLaw H f y t = 1 := by
  have h : rp (∑ y, H y) (tensor (f t)) = 1 := by
    rw [rp, ht (f t) hx, Complex.one_re]
  rw [rp_comm, rp_sum] at h
  exact (Finset.sum_congr rfl fun _ _ => rp_comm _ _).trans h

/-- Classical Fisher information at an interior point, omitting null records. -/
def lawInformation [Fintype Ω] (H : Ω → Mat (∀ i, n i)) (f : ℝ → ∀ i, Mat (n i))
    (t : ℝ) : ℝ :=
  ∑ y, if 0 < outcomeLaw H f y t then
    deriv (outcomeLaw H f y) t ^ 2 / outcomeLaw H f y t else 0

omit [∀ i, DecidableEq (n i)] in
theorem lawInformation_eq [Fintype Ω] (hx : ∀ i, (f t i).PosSemidef)
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (hH : ∀ y, (H y).PosSemidef) :
    lawInformation H f t = fisher H (f t) D := by
  classical
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(law_derivative hf H y).deriv]
  have hp : 0 ≤ outcomeLaw H f y t := rp_nonneg (hH y) (tensor_psd hx)
  rcases hp.eq_or_lt with hz | hp
  · rw [← hz, ite_eq_right (lt_irrefl _)]
    change 0 = _ / outcomeLaw H f y t
    rw [← hz, div_zero]
  · rw [ite_eq_left hp]
    rfl

theorem lawValues_eq (V : Spaces n) (hx : ∀ i, (f t i).PosSemidef)
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    {j | ∃ (m : ℕ) (G : Fin m → Mat (∀ i, n i)), (∀ y, (G y).PosSemidef) ∧
      normalized V (∑ y, G y) ∧ j = lawInformation G f t} = jointValues V (f t) D := by
  ext j
  constructor
  · rintro ⟨m,G,hG,ht,rfl⟩
    exact ⟨m,G,hG,ht,lawInformation_eq hx hf hG⟩
  · rintro ⟨m,G,hG,ht,rfl⟩
    exact ⟨m,G,hG,ht,(lawInformation_eq hx hf hG).symm⟩

/-- The supremum over differentiated outcome laws is exactly the matrix supremum. -/
theorem law_jAll (V : Spaces n) (hx : ∀ i, (f t i).PosSemidef)
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    sSup {j | ∃ (m : ℕ) (G : Fin m → Mat (∀ i, n i)), (∀ y, (G y).PosSemidef) ∧
      normalized V (∑ y, G y) ∧ j = lawInformation G f t} = jAll V (f t) D :=
  congrArg sSup (lawValues_eq V hx hf)

omit [Fintype ι] [DecidableEq ι] in
/-- Each site has a pointwise square lift, including at rank changes. -/
theorem curve_data (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    ∃ U W : ∀ i, Mat (n i), (∀ i, f t i = U i * (U i)ᴴ) ∧
      (∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ) ∧
      (∀ i F, tester (V i) F → rp F (D i) = 0) := by
  choose U hU using fun i => CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hp t ht i).1.nonneg
  have hX : ∀ i, f t i = U i * (U i)ᴴ := fun i => by
    simpa only [star_eq_conjTranspose] using hU i
  have hc (i : ι) := Metrology.curve_data ht (fun x hx => hp x hx i) (hf i) (hX i)
  choose W hW using fun i => (hc i).2.2.2.2.2
  exact ⟨U,W,hX,hW,fun i => (hc i).2.2.2.2.1⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
