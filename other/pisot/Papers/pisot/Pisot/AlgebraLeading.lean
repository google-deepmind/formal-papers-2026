/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraTaylor
public import Mathlib.RingTheory.PowerSeries.Order

public section

namespace Papers.pisot.Pisot.Algebra

open scoped BigOperators

variable {G K I : Type*} [AddCommMonoid G] [Field K] [CharZero K]

/-- Sum of the rational coefficients of a group algebra element. -/
@[expose] noncomputable def augmentation (p : AddMonoidAlgebra ℚ G) : ℚ :=
  ∑ u ∈ p.coeff.support, p.coeff u

theorem coeff_zero_exponentialCurve (h : G →+ K) (p : AddMonoidAlgebra ℚ G) :
    PowerSeries.coeff 0 (exponentialCurve h p) = (augmentation p : K) := by
  simpa [augmentation] using coefficient_exponentialCurve_mul_factorial h p 0

theorem exponentialCurve_mapDomain (h : G →+ K) (m : G →+ G) (β : K)
    (hm : ∀ u, h (m u) = β * h u) (p : AddMonoidAlgebra ℚ G) :
    exponentialCurve h (AddMonoidAlgebra.mapDomainRingHom ℚ m p) =
      PowerSeries.rescale β (exponentialCurve h p) := by
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a b p _ _ ih =>
    simp only [map_add, ih]
    congr 1
    change exponentialCurve h (AddMonoidAlgebra.mapDomain m (AddMonoidAlgebra.single a b)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    simp only [exponentialCurve, AddMonoidAlgebra.lift_single]
    change b • PowerSeries.rescale (h (m a)) (PowerSeries.exp K) =
      PowerSeries.rescale β (b • PowerSeries.rescale (h a) (PowerSeries.exp K))
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_smul, PowerSeries.coeff_rescale, hm, mul_pow]
    simp [Algebra.smul_def, mul_comm, mul_left_comm]

omit [CharZero K] in
theorem coeff_product_at_first (A Q : PowerSeries K) (k : ℕ)
    (hQ : ∀ t < k, PowerSeries.coeff t Q = 0) :
    PowerSeries.coeff k (A * Q) = PowerSeries.coeff 0 A * PowerSeries.coeff k Q := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, k) (by simp)]
  rintro ⟨i, j⟩ hij hne
  have hs : i + j = k := Finset.mem_antidiagonal.mp hij
  have hj : j ≠ k := by
    rintro rfl
    have : i = 0 := by omega
    exact hne (by simp [this])
  simp [hQ j (by omega)]

/-- Apply the exponent map to each entry of a column and multiply by the prefix matrix. -/
@[expose] noncomputable def matrixSubstitution [Fintype I] (m : G →+ G)
    (J : Matrix I I (AddMonoidAlgebra ℚ G)) (P : I → AddMonoidAlgebra ℚ G) :
    I → AddMonoidAlgebra ℚ G :=
  fun i ↦ ∑ j, J i j * AddMonoidAlgebra.mapDomainRingHom ℚ m (P j)

/-- The leading vector of an eigenline for a monomial substitution gives
an actual eigen-equation over the coefficient field. The index can be zero. -/
theorem leadingVector_equation [Fintype I] (h : G →+ K) (hh : Function.Injective h)
    (m : G →+ G) (β : K) (hm : ∀ u, h (m u) = β * h u)
    (J : Matrix I I (AddMonoidAlgebra ℚ G)) (Q : I → AddMonoidAlgebra ℚ G) (hQ : Q ≠ 0)
    (f : AddMonoidAlgebra ℚ G) (heig : ∀ i, matrixSubstitution m J Q i = f * Q i) :
    ∃ (k : ℕ) (v : I → K), v ≠ 0 ∧
      ∀ i, β ^ k * (∑ j, (augmentation (J i j) : K) * v j) = (augmentation f : K) * v i := by
  classical
  have hex : ∃ n : ℕ, ∃ i : I, PowerSeries.coeff n (exponentialCurve h (Q i)) ≠ 0 := by
    by_contra! hall
    apply hQ
    funext i
    apply exponentialCurve_injective h hh
    rw [Pi.zero_apply, map_zero]
    exact (PowerSeries.forall_coeff_eq_zero _).mp (fun n ↦ hall n i)
  let k := Nat.find hex
  let v (i : I) := PowerSeries.coeff k (exponentialCurve h (Q i))
  have hlow (i : I) (t : ℕ) (ht : t < k) :
      PowerSeries.coeff t (exponentialCurve h (Q i)) = 0 := by
    by_contra hnon
    exact Nat.find_min hex ht ⟨i, hnon⟩
  refine ⟨k, v, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Nat.find_spec hex
    exact fun hv ↦ hi (congrFun hv i)
  intro i
  have hi := congrArg (exponentialCurve h) (heig i)
  simp only [matrixSubstitution, map_sum, map_mul, exponentialCurve_mapDomain h m β hm] at hi
  have hc := congrArg (PowerSeries.coeff k) hi
  rw [map_sum, coeff_product_at_first _ _ k (hlow i), coeff_zero_exponentialCurve] at hc
  have hterm (j : I) : PowerSeries.coeff k
      (exponentialCurve h (J i j) * PowerSeries.rescale β (exponentialCurve h (Q j))) =
      (augmentation (J i j) : K) * (β ^ k * v j) := by
    rw [coeff_product_at_first, coeff_zero_exponentialCurve, PowerSeries.coeff_rescale]
    intro t ht
    simp [hlow j t ht]
  simp only [hterm] at hc
  change _ = (augmentation f : K) * v i at hc
  convert hc using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end Papers.pisot.Pisot.Algebra
