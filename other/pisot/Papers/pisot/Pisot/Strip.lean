/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Normed.Field.Lemmas

public section

/-!
# Finite Laurent division on a physical band

Exponents lie in an additive group equipped with a real height. Multiplication in
`AddMonoidAlgebra` is convolution, so coefficients with the same exponent have
already been combined when their norms are summed.
-/

noncomputable section

open scoped BigOperators Pointwise
open AddMonoidAlgebra

namespace Papers.pisot.Pisot.Strip

variable {k G : Type*} [NormedField k]

/-- The sum of norms of the coefficients of a finite Laurent polynomial. -/
@[expose] def l1 (P : AddMonoidAlgebra k G) : ℝ := P.coeff.sum fun _ c ↦ ‖c‖

theorem l1_nonneg (P : AddMonoidAlgebra k G) : 0 ≤ l1 P :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp] theorem l1_zero : l1 (0 : AddMonoidAlgebra k G) = 0 := by
  simp [l1]

@[simp] theorem l1_single (u : G) (c : k) : l1 (single u c) = ‖c‖ := by
  simp [l1, Finsupp.sum_single_index]

@[simp] theorem l1_neg (P : AddMonoidAlgebra k G) : l1 (-P) = l1 P := by
  simp [l1, Finsupp.sum, Finsupp.support_neg]

theorem l1_add_le (P Q : AddMonoidAlgebra k G) : l1 (P + Q) ≤ l1 P + l1 Q := by
  classical
  let s := P.coeff.support ∪ Q.coeff.support
  have expand (T : AddMonoidAlgebra k G) (hT : T.coeff.support ⊆ s) :
      l1 T = ∑ x ∈ s, ‖T.coeff x‖ :=
    Finsupp.sum_of_support_subset T.coeff hT _ (by simp)
  rw [expand (P + Q) (by simpa [s] using Finsupp.support_add (g₁ := P.coeff) (g₂ := Q.coeff)),
    expand P Finset.subset_union_left, expand Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ norm_add_le _ _

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra k G) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (l1_add_le (f i) (∑ j ∈ s, f j)).trans (add_le_add le_rfl ih)

variable [AddCommGroup G]

@[simp] theorem l1_one : l1 (1 : AddMonoidAlgebra k G) = 1 := by
  rw [AddMonoidAlgebra.one_def, l1_single, norm_one]

/-- Young's coefficient ℓ¹ inequality for finite Laurent convolution. -/
theorem l1_mul_le (P Q : AddMonoidAlgebra k G) : l1 (P * Q) ≤ l1 P * l1 Q := by
  classical
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum]
  refine (l1_sum_le _ _).trans ?_
  conv_rhs =>
    simp only [l1, Finsupp.sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  exact (l1_sum_le Q.coeff.support (fun v ↦ single (u + v) (P.coeff u * Q.coeff v))).trans_eq
    (by simp only [l1_single, norm_mul])

theorem l1_pow_le (P : AddMonoidAlgebra k G) (n : ℕ) : l1 (P ^ n) ≤ l1 P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (l1_nonneg P))

theorem l1_mapDomain_le (f : G →+ G) (P : AddMonoidAlgebra k G) :
    l1 (mapDomainRingHom k f P) ≤ l1 P := by
  change l1 (AddMonoidAlgebra.ofCoeff (P.coeff.sum fun u c ↦ Finsupp.single (f u) c)) ≤ _
  rw [ofCoeff_finsuppSum]
  refine (l1_sum_le P.coeff.support (fun u ↦ single (f u) (P.coeff u))).trans_eq ?_
  simp only [l1_single]
  rfl

/-- Pushing forward exponents by an injection preserves the coefficient norm. -/
theorem l1_mapDomain (f : G →+ G) (hf : Function.Injective f) (P : AddMonoidAlgebra k G) :
    l1 (mapDomainRingHom k f P) = l1 P := by
  exact Finsupp.sum_mapDomain_index_inj hf

/-- Every occupied exponent has height at least `d`. -/
@[expose] def Above (ell : G →+ ℝ) (d : ℝ) (P : AddMonoidAlgebra k G) : Prop :=
  ∀ u ∈ P.coeff.support, d ≤ ell u

/-- Closed physical band, including both endpoints. -/
@[expose] def InBand (ell : G →+ ℝ) (a b : ℝ) (P : AddMonoidAlgebra k G) : Prop :=
  ∀ u ∈ P.coeff.support, a ≤ ell u ∧ ell u ≤ b

theorem Above.mul {ell : G →+ ℝ} {c d : ℝ} {P Q : AddMonoidAlgebra k G}
    (hP : Above ell c P) (hQ : Above ell d Q) : Above ell (c + d) (P * Q) := by
  classical
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset P Q hw)
  rw [map_add]
  exact add_le_add (hP u hu) (hQ v hv)

theorem Above.neg {ell : G →+ ℝ} {d : ℝ} {P : AddMonoidAlgebra k G}
    (hP : Above ell d P) : Above ell d (-P) := by
  simpa only [Above, coeff_neg, Finsupp.support_neg] using hP

theorem Above.pow {ell : G →+ ℝ} {d : ℝ} {P : AddMonoidAlgebra k G}
    (hP : Above ell d P) (m : ℕ) : Above ell (m * d) (P ^ m) := by
  classical
  induction m with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by simpa [AddMonoidAlgebra.one_def] using hu
    simp [hu0]
  | succ m ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul hP

theorem Above.mapDomain {ell : G →+ ℝ} {d t : ℝ} {P : AddMonoidAlgebra k G}
    (hP : Above ell d P) (f : G →+ G) (ht : 0 ≤ t)
    (hscale : ∀ u, ell (f u) = t * ell u) :
    Above ell (t * d) (mapDomainRingHom k f P) := by
  classical
  intro v hv
  change v ∈ (P.coeff.mapDomain f).support at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (hP u hu) ht

/-- Keep exactly the coefficients whose exponents lie in the specified closed band. -/
def project (ell : G →+ ℝ) (a b : ℝ) (P : AddMonoidAlgebra k G) : AddMonoidAlgebra k G :=
  .ofCoeff (P.coeff.filter fun u ↦ a ≤ ell u ∧ ell u ≤ b)

theorem l1_project_le (ell : G →+ ℝ) (a b : ℝ) (P : AddMonoidAlgebra k G) :
    l1 (project ell a b P) ≤ l1 P := by
  classical
  unfold l1 project
  rw [coeff_ofCoeff, Finsupp.sum_filter_index, Finsupp.support_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _

/-- If the entire remainder lies strictly above the top of the band, the
coefficient filter recovers the original polynomial exactly. -/
theorem project_sub_of_above {ell : G →+ ℝ} {a b d : ℝ} {P R : AddMonoidAlgebra k G}
    (hP : InBand ell a b P) (hR : Above ell d R) (hbd : b < d) :
    project ell a b (P - R) = P := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext u
  by_cases hu : a ≤ ell u ∧ ell u ≤ b
  · have hzero : R.coeff u = 0 := by
      by_contra h
      exact (hbd.trans_le (hR _ (Finsupp.mem_support_iff.mpr h))).not_ge hu.2
    simp [project, hu, hzero]
  · have hzero : P.coeff u = 0 := by
      by_contra h
      exact hu (hP _ (Finsupp.mem_support_iff.mpr h))
    simp [project, hu, hzero]

/-- A nonzero Laurent polynomial has a unique lowest exponent and a positive
height gap after removing its lowest monomial. The empty tail is allowed. -/
theorem normalize (ell : G →+ ℝ) (hinj : Function.Injective ell)
    (A : AddMonoidAlgebra k G) (hA : A ≠ 0) :
    ∃ u ∈ A.coeff.support,
      (∀ v ∈ A.coeff.support, v ≠ u → ell u < ell v) ∧
      ∃ (E : AddMonoidAlgebra k G) (ε : ℝ), 0 < ε ∧ Above ell ε E ∧
        A = single u (A.coeff u) * (1 + E) := by
  classical
  have hne : A.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h ↦ hA (coeff_eq_zero.mp h))
  obtain ⟨u, hu, hmin⟩ := A.coeff.support.exists_min_image ell hne
  have hstrict (v : G) (hv : v ∈ A.coeff.support) (hvu : v ≠ u) :
      ell u < ell v := lt_of_le_of_ne (hmin v hv) fun h ↦ hvu (hinj h.symm)
  refine ⟨u, hu, hstrict, ?_⟩
  let c := A.coeff u
  have hc : c ≠ 0 := Finsupp.mem_support_iff.mp hu
  let E : AddMonoidAlgebra k G := single (-u) c⁻¹ * A.erase u
  have hpos (w : G) (hw : w ∈ E.coeff.support) : 0 < ell w := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
      (support_coeff_single_mul_subset (A.erase u) c⁻¹ (-u) hw)
    have hv' : v ≠ u ∧ v ∈ A.coeff.support := by
      simpa only [coeff_erase, Finsupp.support_erase, Finset.mem_erase] using hv
    rw [map_add, map_neg, add_comm, ← sub_eq_add_neg, sub_pos]
    exact hstrict v hv'.2 hv'.1
  have hgap : ∃ ε : ℝ, 0 < ε ∧ Above ell ε E := by
    by_cases h : E.coeff.support.Nonempty
    · obtain ⟨w, hw, hlow⟩ := E.coeff.support.exists_min_image ell h
      exact ⟨ell w, hpos w hw, hlow⟩
    · exact ⟨1, zero_lt_one, fun w hw ↦ (h ⟨w, hw⟩).elim⟩
  obtain ⟨ε, hε, hE⟩ := hgap
  refine ⟨E, ε, hε, hE, ?_⟩
  have hinverse : single u c * single (-u) c⁻¹ = (1 : AddMonoidAlgebra k G) := by
    simp [single_mul_single, AddMonoidAlgebra.one_def, hc]
  change A = single u c * (1 + (single (-u) c⁻¹ * A.erase u))
  rw [mul_add, mul_one, ← mul_assoc, hinverse, one_mul]
  exact (single_add_erase u A).symm

/-- The finite multiplier in the original, uninflated exponent lattice. -/
def geometricInverse (u : G) (c : k) (E : AddMonoidAlgebra k G) (m : ℕ) :
    AddMonoidAlgebra k G :=
  (∑ j ∈ Finset.range m, (-E) ^ j) * single (-u) c⁻¹

/-- Explicit real upper bound for the finite recovery multiplier. -/
theorem l1_geometricInverse_le (u : G) (c : k) (E : AddMonoidAlgebra k G) (m : ℕ) :
    l1 (geometricInverse u c E m) ≤ (∑ j ∈ Finset.range m, (l1 E) ^ j) * ‖c⁻¹‖ := by
  refine (l1_mul_le _ _).trans ?_
  rw [l1_single]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (l1_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  simpa only [l1_neg] using l1_pow_le (-E) j

theorem geometricInverse_mul {u : G} {c : k} (hc : c ≠ 0)
    {E A : AddMonoidAlgebra k G} (hA : A = single u c * (1 + E)) (m : ℕ) :
    geometricInverse u c E m * A = 1 - (-E) ^ m := by
  have hinverse : single (-u) c⁻¹ * single u c = (1 : AddMonoidAlgebra k G) := by
    simp [single_mul_single, AddMonoidAlgebra.one_def, hc]
  calc
    geometricInverse u c E m * A =
        (∑ j ∈ Finset.range m, (-E) ^ j) * ((single (-u) c⁻¹ * single u c) * (1 + E)) := by
      rw [hA]
      simp only [geometricInverse, mul_assoc]
    _ = 1 - (-E) ^ m := by
      rw [hinverse, one_mul]
      simpa only [sub_neg_eq_add] using geom_sum_mul_neg (-E) m

/-- Exact recovery after any exponent map that scales heights by a positive
factor. The strict cutoff excludes the remainder even at the top endpoint. -/
theorem geometric_recovery {ell : G →+ ℝ} {u : G} {c : k} (hc : c ≠ 0)
    {E A : AddMonoidAlgebra k G} (hA : A = single u c * (1 + E))
    {ε L : ℝ} (hE : Above ell ε E) {m : ℕ} (hm : L < m * ε)
    (f : G →+ G) {t : ℝ} (ht : 0 < t) (hscale : ∀ v, ell (f v) = t * ell v)
    (a : ℝ) (P : AddMonoidAlgebra k G) (hP : InBand ell a (a + L * t) P) :
    project ell a (a + L * t)
      (mapDomainRingHom k f (geometricInverse u c E m) * (mapDomainRingHom k f A * P)) = P := by
  rw [← mul_assoc, ← map_mul, geometricInverse_mul hc hA, map_sub, map_one, sub_mul, one_mul]
  have hlow : Above ell a P := fun v hv ↦ (hP v hv).1
  have hrest := ((hE.neg.pow m).mapDomain f ht.le hscale).mul hlow
  apply project_sub_of_above hP hrest
  simpa only [mul_comm t, add_comm a] using
    (add_lt_add_left (mul_lt_mul_of_pos_right hm ht) a)

/-- A single finite multiplier works for every base point, positive scale, and
exponent endomorphism with that height scale. -/
theorem exists_recovery_multiplier (ell : G →+ ℝ) (hinj : Function.Injective ell)
    (A : AddMonoidAlgebra k G) (hA : A ≠ 0) (L : ℝ) :
    ∃ B : AddMonoidAlgebra k G,
      ∀ (f : G →+ G) (t : ℝ), 0 < t → (∀ v, ell (f v) = t * ell v) →
      ∀ (a : ℝ) (P : AddMonoidAlgebra k G), InBand ell a (a + L * t) P →
        project ell a (a + L * t)
          (mapDomainRingHom k f B * (mapDomainRingHom k f A * P)) = P := by
  obtain ⟨u, hu, _, E, ε, hε, hE, hform⟩ := normalize ell hinj A hA
  obtain ⟨m, hm⟩ := exists_nat_gt (L / ε)
  refine ⟨geometricInverse u (A.coeff u) E m, ?_⟩
  intro f t ht hscale a P hP
  exact geometric_recovery (Finsupp.mem_support_iff.mp hu) hform hE
    ((div_lt_iff₀ hε).mp hm) f ht hscale a P hP

/-- Finite physical band division for scalar Laurent polynomials. The constant
is chosen before the dilation map, scale, band origin, and dividend. -/
theorem uniform_band_division (ell : G →+ ℝ) (hinj : Function.Injective ell)
    (A : AddMonoidAlgebra k G) (hA : A ≠ 0) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (f : G →+ G) (t : ℝ), 0 < t → (∀ v, ell (f v) = t * ell v) →
      ∀ (a : ℝ) (P : AddMonoidAlgebra k G), InBand ell a (a + L * t) P →
        l1 P ≤ K * l1 (mapDomainRingHom k f A * P) := by
  obtain ⟨B, hB⟩ := exists_recovery_multiplier ell hinj A hA L
  refine ⟨max 1 (l1 B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro f t ht hscale a P hP
  have hf : Function.Injective f := by
    intro u v huv
    apply hinj
    exact mul_left_cancel₀ ht.ne' (by simpa only [hscale] using congrArg ell huv)
  calc
    l1 P = l1 (project ell a (a + L * t)
        (mapDomainRingHom k f B * (mapDomainRingHom k f A * P))) :=
      congrArg l1 (hB f t ht hscale a P hP).symm
    _ ≤ _ := l1_project_le _ _ _ _
    _ ≤ l1 (mapDomainRingHom k f B) * l1 (mapDomainRingHom k f A * P) := l1_mul_le _ _
    _ ≤ max 1 (l1 B) * l1 (mapDomainRingHom k f A * P) := by
      rw [l1_mapDomain f hf]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (l1_nonneg _)

/-- Total coefficient norm over a finite label alphabet. -/
@[expose] def chainL1 {ι : Type*} [Fintype ι] (P : ι → AddMonoidAlgebra k G) : ℝ := ∑ i, l1 (P i)

theorem height_pow (ell : G →+ ℝ) (f : AddMonoid.End G) {β : ℝ}
    (hscale : ∀ v, ell (f v) = β * ell v) (n : ℕ) (v : G) :
    ell ((f ^ n) v) = β ^ n * ell v := by
  change ell (f^[n] v) = β ^ n * ell v
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, hscale, pow_succ, mul_assoc]

theorem mapDomain_pow_apply (f : AddMonoid.End G) (n : ℕ) (P : AddMonoidAlgebra k G) :
    mapDomainRingHom k (f ^ n) P = (mapDomainRingHom k f)^[n] P := by
  induction n generalizing P with
  | zero =>
    change mapDomainRingHom k (AddMonoidHom.id G) P = P
    simp
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact (DFunLike.congr_fun (mapDomainRingHom_comp (R := k) (f ^ n : AddMonoid.End G) f) P).trans
      (ih _)

/-- The all-level vector estimate for actual iterates of the Laurent ring map.
The chain at each level can be chosen independently for each band origin. -/
theorem uniform_chain_band_division {ι : Type*} [Fintype ι]
    (ell : G →+ ℝ) (hinj : Function.Injective ell) (A : AddMonoidAlgebra k G)
    (hA : A ≠ 0) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (f : AddMonoid.End G) (β : ℝ), 0 < β → (∀ v, ell (f v) = β * ell v) →
      ∀ (n : ℕ) (a : ℝ) (P : ι → AddMonoidAlgebra k G),
        (∀ i, InBand ell a (a + L * β ^ n) (P i)) →
        chainL1 P ≤ K * chainL1 (fun i ↦ (mapDomainRingHom k f)^[n] A * P i) := by
  obtain ⟨K, hK, hbound⟩ := uniform_band_division ell hinj A hA L
  refine ⟨K, hK, ?_⟩
  intro f β hβ hscale n a P hP
  unfold chainL1
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mapDomain_pow_apply]
  exact hbound (f ^ n) (β ^ n) (pow_pos hβ _) (height_pow ell f hscale n) a (P i) (hP i)


end Papers.pisot.Pisot.Strip
