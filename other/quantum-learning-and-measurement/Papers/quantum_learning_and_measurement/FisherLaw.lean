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

public import Papers.quantum_learning_and_measurement.FisherCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Differentiating the actual tensor law

The product rule gives exactly the insertion matrix used in the finite
information statements. The matrix curve and every observed probability
are differentiated at the same point. The classical Fisher formula below
explicitly omits zero-probability records.
-/

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Topology

noncomputable section
namespace Phase.Metrology

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {M : ℕ}
  {V : Submodule ℝ (Mat n)} {D : Mat n} {f : ℝ → Mat n} {t a b : ℝ}

omit [DecidableEq n] [Fintype n] in
/-- Differentiation in the matrix topology gives entrywise derivatives. -/
lemma derivative_entry [Finite n] (hf : HasDerivAt f D t) (i j : n) :
    HasDerivAt (fun u => f u i j) (D i j) t :=
  by
    classical
    let _ := Fintype.ofFinite n
    exact (LinearMap.toContinuousLinearMap
      (entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt t hf

omit [DecidableEq n] [Fintype n] in
theorem copies_entry_derivative [Finite n] (hf : HasDerivAt f D t) (x y : Fin M → n) :
    HasDerivAt (fun u => copies M (f u) x y) (tangent M (f t) D x y) t := by
  classical
  let _ := Fintype.ofFinite n
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun (i : Fin M) u => f u (x i) (y i))
    (f' := fun i => D (x i) (y i)) (fun i _ => derivative_entry hf _ _)
  rw [tangent_slots, Matrix.sum_apply]
  simp only [slot_apply, mul_comm (D _ _), copies_apply]
  exact h

omit [DecidableEq n] [Fintype n] in
/-- The derivative of the entire tensor power, with no commutation
assumption on X and its derivative. -/
theorem copies_derivative [Finite n] (hf : HasDerivAt f D t) (M : ℕ) :
    HasDerivAt (fun u => copies M (f u)) (tangent M (f t) D) t := by
  classical
  let _ := Fintype.ofFinite n
  have h : HasDerivAt (fun u => fun x y => copies M (f u) x y)
      (fun x y => tangent M (f t) D x y) t :=
    hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => copies_entry_derivative hf x y
  exact h

/-- The actual joint outcome weight along the original parameter curve. -/
def outcomeLaw (H : Ω → Mat (Fin M → n)) (f : ℝ → Mat n) (y : Ω) (u : ℝ) : ℝ :=
  rp (H y) (copies M (f u))

variable {H : Ω → Mat (Fin M → n)}

omit [DecidableEq n] in
theorem law_derivative (hf : HasDerivAt f D t) (H : Ω → Mat (Fin M → n)) (y : Ω) :
    HasDerivAt (outcomeLaw H f y) (rp (H y) (tangent M (f t) D)) t :=
  hasDerivAt_rp (copies_derivative hf M) _

theorem null_law_derivative (ht : t ∈ Set.Ioo a b)
    (hp : ∀ x ∈ Set.Ioo a b, proc V (f x)) (hf : HasDerivAt f D t)
    (hH : ∀ y, (H y).PosSemidef) {y : Ω} (hz : outcomeLaw H f y t = 0) :
    deriv (outcomeLaw H f y) t = 0 := by
  have h : IsLocalMin (outcomeLaw H f y) t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [hz]
    exact rp_nonneg (hH y) (copies_psd M (hp x hx).1)
  rw [(law_derivative hf _ _).deriv]
  exact h.hasDerivAt_eq_zero (law_derivative hf _ _)

variable [Fintype Ω]

theorem law_normalized (ht : normalized V (∑ y, H y)) {u : ℝ} (hx : proc V (f u)) :
    ∑ y, outcomeLaw H f y u = 1 := by
  have h : rp (∑ y, H y) (copies M (f u)) = 1 := by
    rw [rp, ht.copies hx, Complex.one_re]
  rw [rp_comm, rp_sum] at h
  exact (Finset.sum_congr rfl fun _ _ => rp_comm _ _).trans h

/-- Classical Fisher information at a point, counting only positive
weights. This definition involves ordinary derivatives of the outcome laws. -/
def lawInformation (H : Ω → Mat (Fin M → n)) (f : ℝ → Mat n) (t : ℝ) : ℝ :=
  ∑ y, if 0 < outcomeLaw H f y t then
    deriv (outcomeLaw H f y) t ^ 2 / outcomeLaw H f y t else 0

omit [DecidableEq n] in
theorem lawInformation_eq (hx : (f t).PosSemidef) (hf : HasDerivAt f D t)
    (hH : ∀ y, (H y).PosSemidef) :
    lawInformation H f t = fisher H (f t) D := by
  classical
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(law_derivative hf H y).deriv]
  have hp : 0 ≤ outcomeLaw H f y t := rp_nonneg (hH y) (copies_psd M hx)
  rcases hp.eq_or_lt with hz | hp
  · rw [← hz, ite_eq_right (lt_irrefl _)]
    change 0 = _ / outcomeLaw H f y t
    rw [← hz, div_zero]
  · rw [ite_eq_left hp]
    rfl

/-- The supremum over values of the derivative formula is the supremum
over values computed by differentiating the physical probabilities. -/
theorem lawValues_eq (V : Submodule ℝ (Mat n)) (M : ℕ)
    (hx : (f t).PosSemidef) (hf : HasDerivAt f D t) :
    {j | ∃ (m : ℕ) (H : Fin m → Mat (Fin M → n)), (∀ i, (H i).PosSemidef) ∧
      normalized V (∑ i, H i) ∧ j = lawInformation H f t} = jointValues V M (f t) D := by
  ext j
  constructor
  · rintro ⟨m,G,hG,ht,rfl⟩
    exact ⟨m,G,hG,ht,lawInformation_eq hx hf hG⟩
  · rintro ⟨m,G,hG,ht,rfl⟩
    exact ⟨m,G,hG,ht,(lawInformation_eq hx hf hG).symm⟩


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
