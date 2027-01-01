/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.HigherLiftSupport
public import Papers.HeineShephard.VolumePolynomial.Holonomy
public import Papers.HeineShephard.VolumePolynomial.LinearFrame

namespace Papers.HeineShephard

/-! Ordinary coefficient arithmetic for multiplication by one monomial. -/

@[expose] public section Shift
noncomputable section
open VolumePolynomials
open scoped BigOperators

namespace Arithmetic

variable {n d : ℕ}

/-- Index shift for multiplication by the `k`th power of variable `i`. -/
def shift (i : Fin n) (k : ℕ) (α : MultiIndex n d) : MultiIndex n (d+k) :=
  ⟨fun j => ⟨(α.val j : ℕ) + if j = i then k else 0, by
    have h := (α.val j).isLt
    split <;> omega⟩, by
    simp only [Finset.sum_add_distrib, α.property]
    simp⟩

@[simp] theorem shift_apply (i : Fin n) (k : ℕ) (α : MultiIndex n d) (j : Fin n) :
    ((shift i k α).val j : ℕ) = (α.val j : ℕ) + if j = i then k else 0 := rfl

theorem shift_injective (i : Fin n) (k : ℕ) :
    Function.Injective (shift (d := d) i k) := by
  intro α β h
  apply Subtype.ext
  funext j
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg (fun γ : MultiIndex n (d+k) => (γ.val j : ℕ)) h)

/-- Coefficients of `t_i^k F` for ordinary degree-`d` coefficients `c`.
The same formula works over any additive coefficient monoid. -/
def shifted {R : Type*} [AddCommMonoid R] (i : Fin n) (k : ℕ) (c : MultiIndex n d → R) :
    MultiIndex n (d+k) → R :=
  fun β => ∑ α, if shift i k α = β then c α else 0

@[simp] theorem shifted_shift {R : Type*} [AddCommMonoid R] (i : Fin n)
    (k : ℕ) (c : MultiIndex n d → R) (α : MultiIndex n d) :
    shifted i k c (shift i k α) = c α := by
  simp [shifted, (shift_injective i k).eq_iff]

theorem shifted_support {R : Type*} [AddCommMonoid R] (i : Fin n)
    (k : ℕ) (c : MultiIndex n d → R) {β : MultiIndex n (d + k)}
    (hβ : shifted i k c β ≠ 0) :
    ∃ α, shift i k α = β ∧ c α ≠ 0 := by
  by_contra! h
  apply hβ
  apply Finset.sum_eq_zero
  intro α _
  split
  · exact h _ ‹_›
  · rfl

theorem evaluate_shifted (i : Fin n) (k : ℕ) (c : Coefficients n d) (t : Fin n → ℝ) :
    evaluate (shifted i k c) t = t i ^ k * evaluate c t := by
  simp only [evaluate, shifted, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, shift_apply, pow_add,
    Finset.prod_mul_distrib]
  have hp : (∏ j : Fin n, t j ^ (if j = i then k else 0)) = t i ^ k := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [hp]
  ring

/-- Degree at most one in the reference variable. -/
def SquarefreeAt {R : Type*} [Zero R] (i : Fin n) (c : MultiIndex n d → R) : Prop :=
  ∀ α, c α ≠ 0 → (α.val i : ℕ) ≤ 1

end Arithmetic

end
end Shift

/-! Conversion between a symmetric trilinear table and ordinary
coefficient arrays, including the multiplicities of repeated indices. -/

@[expose] public section Cubic
noncomputable section
open VolumePolynomials

namespace Arithmetic

/-- Three-index array of scalar entries. -/
abbrev Table (ι R : Type*) := ι → ι → ι → R

/-- Symmetry of the triple table under the two adjacent transpositions. -/
structure TableSymm {ι R : Type*} (T : Table ι R) : Prop where
  swap : ∀ i j k, T i j k = T j i k
  flip : ∀ i j k, T i j k = T i k j

variable {ι R : Type*} {n : ℕ}

/-- Count the appearances of each variable in one ordered triple. -/
def counts (p : Fin 3 → Fin n) : MultiIndex n 3 :=
  ⟨fun i => ⟨(if p 0 = i then 1 else 0) + (if p 1 = i then 1 else 0) +
    (if p 2 = i then 1 else 0), by split_ifs <;> omega⟩,
   by simp only [Finset.sum_add_distrib]; simp⟩

theorem counts_apply (p : Fin 3 → Fin n) (i : Fin n) :
    ((counts p).val i : ℕ) = (if p 0 = i then 1 else 0) +
      (if p 1 = i then 1 else 0) + (if p 2 = i then 1 else 0) := rfl

theorem counts_prod (p : Fin 3 → Fin n) (t : Fin n → ℝ) :
    (∏ i, t i ^ ((counts p).val i : ℕ)) = ∏ j, t (p j) := by
  have h (j : Fin 3) : (∏ i, t i ^ (if p j = i then 1 else 0 : ℕ)) = t (p j) := by
    rw [Finset.prod_eq_single (p j)]
    · simp
    · intro i _ h
      simp [Ne.symm h]
    · simp
  simp only [counts_apply, pow_add, Finset.prod_mul_distrib, h, Fin.prod_univ_three]

theorem TableSymm.counts_eq {T : Table ι R} (h : TableSymm T) (u : Fin n ≃ ι)
    {p q : Fin 3 → Fin n} (hp : counts p = counts q) :
    T (u (p 0)) (u (p 1)) (u (p 2)) = T (u (q 0)) (u (q 1)) (u (q 2)) := by
  let occ (x i : Fin n) : ℕ := if x = i then 1 else 0
  have he (i : Fin n) :
      occ (p 0) i + occ (p 1) i + occ (p 2) i =
      occ (q 0) i + occ (q 1) i + occ (q 2) i :=
    congrArg (fun α : MultiIndex n 3 => (α.val i : ℕ)) hp
  have single {x y : Fin n} (hs : ∀ i, occ x i = occ y i) : x = y := by
    by_contra hn
    have h' := hs x
    simp [occ, Ne.symm hn] at h'
  have pair {x y v w : Fin n} (z : ι)
      (hs : ∀ i, occ x i + occ y i = occ v i + occ w i) :
      T z (u x) (u y) = T z (u v) (u w) := by
    have ht : x = v ∨ x = w := by
      by_contra! hn
      have h' := hs x
      simp [occ, hn.1.symm, hn.2.symm] at h'
    rcases ht with rfl|rfl
    · rw [show y = w from single (fun i => by have := hs i; omega)]
    · rw [show y = v from single (fun i => by have := hs i; omega), h.flip]
  have h₀ : p 0 = q 0 ∨ p 0 = q 1 ∨ p 0 = q 2 := by
    by_contra! hn
    have h' := he (p 0)
    simp [occ, hn.1.symm, hn.2.1.symm, hn.2.2.symm] at h'
  rcases h₀ with h₀|h₀|h₀
  · rw [h₀]
    apply pair
    intro i
    have hh := he i
    rw [h₀] at hh
    omega
  · rw [h.swap (u (q 0)), h₀]
    apply pair
    intro i
    have hh := he i
    rw [h₀] at hh
    omega
  · rw [h.flip (u (q 0)), h.swap (u (q 0)), h₀]
    apply pair
    intro i
    have hh := he i
    rw [h₀] at hh
    omega

/-- Cubic coefficient obtained by summing the ordered triple entries and dividing by six. -/
def cubic [Field R] (u : Fin n ≃ ι) (T : Table ι R) (α : MultiIndex n 3) : R :=
  ∑ p : Fin 3 → Fin n, if counts p = α then T (u (p 0)) (u (p 1)) (u (p 2)) / 6 else 0

theorem evaluate_cubic (u : Fin n ≃ ι) (T : Table ι ℝ) (t : Fin n → ℝ) :
    evaluate (cubic u T) t =
      ∑ p : Fin 3 → Fin n, (∏ j, t (p j)) * (T (u (p 0)) (u (p 1)) (u (p 2)) / 6) := by
  simp only [evaluate, cubic, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, counts_prod, mul_comm]

theorem cubic_support [Field R] {u : Fin n ≃ ι} {T : Table ι R} {α : MultiIndex n 3}
    (h : cubic u T α ≠ 0) :
    ∃ p : Fin 3 → Fin n, counts p = α ∧ T (u (p 0)) (u (p 1)) (u (p 2)) ≠ 0 := by
  by_contra! hn
  apply h
  apply Finset.sum_eq_zero
  intro p _
  split
  · rw [hn p ‹_›, zero_div]
  · rfl

theorem cubic_squarefree [Field R] {u : Fin n ≃ ι} {T : Table ι R} (h : TableSymm T)
    {i : ι} (hi : ∀ j, T i i j = 0) : SquarefreeAt (u.symm i) (cubic u T) := by
  intro α hα
  obtain ⟨p, rfl, hp⟩ := cubic_support hα
  have hn (j : Fin 3) : p j = u.symm i → u (p j) = i :=
    fun hj => by rw [hj, u.apply_symm_apply]
  have h₀ : p 0 = u.symm i → p 1 ≠ u.symm i := fun h₁ h₂ =>
    hp (by rw [hn 0 h₁, hn 1 h₂, hi])
  have h₁ : p 0 = u.symm i → p 2 ≠ u.symm i := fun h₁ h₂ =>
    hp (by rw [hn 0 h₁, hn 2 h₂, h.flip, hi])
  have h₂ : p 1 = u.symm i → p 2 ≠ u.symm i := fun h₁ h₂ =>
    hp (by rw [hn 1 h₁, hn 2 h₂, h.swap, h.flip, hi])
  rw [counts_apply]
  split_ifs <;> omega

/-- Number of ordered triples with the same multiplicities as p. -/
def multiplicity (p : Fin 3 → Fin n) : ℝ :=
  ∑ q : Fin 3 → Fin n, if counts q = counts p then (1:ℝ) else 0

theorem multiplicity_pos (p : Fin 3 → Fin n) : 0 < multiplicity p := by
  apply Finset.sum_pos'
  · intro q _
    split <;> norm_num
  · exact ⟨p, Finset.mem_univ _, by simp⟩

theorem cubic_counts {T : Table ι ℝ} (h : TableSymm T) (u : Fin n ≃ ι) (p : Fin 3 → Fin n) :
    cubic u T (counts p) = multiplicity p * (T (u (p 0)) (u (p 1)) (u (p 2)) / 6) := by
  rw [multiplicity, Finset.sum_mul, cubic]
  apply Finset.sum_congr rfl
  intro q _
  split
  · rw [h.counts_eq u ‹_›, one_mul]
  · rw [zero_mul]

theorem cubic_injective {T U : Table ι ℝ} (u : Fin n ≃ ι)
    (hT : TableSymm T) (hU : TableSymm U) (h : cubic u T = cubic u U) : T = U := by
  funext i j k
  let p := ![u.symm i, u.symm j, u.symm k]
  have he := congrFun h (counts p)
  rw [cubic_counts hT, cubic_counts hU] at he
  have hs := mul_left_cancel₀ (multiplicity_pos p).ne' he
  simpa [p] using (div_left_inj₀ (by norm_num : (6:ℝ) ≠ 0)).mp hs

end Arithmetic

end
end Cubic

/-!
# Realizations in product frames

A choice of coordinates changes Lebesgue volume by one positive scalar.
Absorb this factor by a common dilation of all bodies. This also lets us
add the stabilizing coordinates without using a particular enumeration of
a sum of finite index types.
-/

@[expose] public section Transport
noncomputable section
open Module MeasureTheory Set VolumePolynomials
open scoped BigOperators Pointwise

namespace Arithmetic

variable {n d k : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Minkowski sum of the indexed bodies with the given scalar weights. -/
def mix (K : Fin n → ConvexBody E) (t : Fin n → ℝ) : ConvexBody E :=
  ∑ i, t i • K i

theorem mix_map (f : E →L[ℝ] F) (K : Fin n → ConvexBody E) (t : Fin n → ℝ) :
    mix (fun i => mapBody f (K i)) t = mapBody f (mix K t) := by
  simp only [mix]
  rw [show mapBody f (∑ i, t i • K i) = ∑ i, mapBody f (t i • K i) from
    map_sum (mapBodyHom f) _ _]
  simp only [mapBody_smul]

theorem mix_add_single (K : Fin n → ConvexBody E) (i : Fin n)
    (C : ConvexBody E) (t : Fin n → ℝ) :
    mix (fun j => K j + if j = i then C else 0) t = mix K t + t i • C := by
  simp [mix, smul_add, Finset.sum_add_distrib]

theorem locus_of_product [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (hd : 0 < d) (hE : finrank ℝ E = d)
    {c : Coefficients n d} (K : Fin n → ConvexBody E) {a : ℝ} (ha : 0 < a)
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      evaluate c t = a * volume.real (mix K t : Set E)) :
    c ∈ VolumeLocus n d := by
  let T := (LinearEquiv.ofFinrankEq (R := ℝ) E (Space d)
    (by simpa [Space] using hE)).toContinuousLinearEquiv
  let J : ℝ := LinearFrame.volumeFactor T
  have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
  have hfac := mul_pos ha hJ
  have hK : (a * J)⁻¹ • c ∈ VolumeLocus n d := by
    let L := fun i => mapBody T.toContinuousLinearMap (K i)
    refine ⟨L, ?_⟩
    intro s hs
    rw [evaluate_eq_polynomial_eval]
    refine polynomial_volume_eq_of_positive volume L _ ?_ s hs
    intro t ht
    rw [← evaluate_eq_polynomial_eval]
    change evaluate _ t = volumeFunction (fun i => mapBody T.toContinuousLinearMap (K i)) t
    rw [evaluate_smul, h t ht,
      LinearFrame.realVolume_eq_factor_mul_image T (mix K t : Set E)]
    have heq : volumeFunction (fun i => mapBody T.toContinuousLinearMap (K i)) t =
        volume.real (T '' (mix K t : Set E)) := by
      change volume.real (mix (fun i => mapBody T.toContinuousLinearMap (K i)) t :
        Set (Space d)) = _
      rw [mix_map]
      rfl
    rw [heq, ← mul_assoc a (LinearFrame.volumeFactor T : ℝ), inv_mul_cancel_left₀ hfac.ne']
  simpa only [smul_smul, mul_inv_cancel₀ hfac.ne', one_smul] using
    smul_mem_volumeLocus hd hK hfac.le

/-- The sum of the two complementary coordinate copies is a Cartesian product. -/
theorem complementary_sum (C : ConvexBody E) (D : ConvexBody F) :
    ((mapBody (ContinuousLinearMap.inl ℝ E F) C +
      mapBody (ContinuousLinearMap.inr ℝ E F) D : ConvexBody (E × F)) : Set (E × F)) =
        (C : Set E) ×ˢ (D : Set F) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he⟩
    change (a, (0 : F)) + ((0 : E), b) = (x, y) at he
    have hx : a = x := by simpa using congrArg Prod.fst he
    have hy : b = y := by simpa using congrArg Prod.snd he
    exact ⟨hx ▸ ha, hy ▸ hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩

/-- Forward stabilization by a coordinate cube. No bound on the exponent of the selected
variable is needed in this direction. -/
theorem stabilize_forward (hd : 0 < d) {c : Coefficients n d}
    {c' : Coefficients n (d + k)} (i : Fin n)
    (he : ∀ t, evaluate c' t = t i ^ k * evaluate c t) (hc : c ∈ VolumeLocus n d) :
    c' ∈ VolumeLocus n (d+k) := by
  obtain ⟨K, hK⟩ := hc
  let C := fun j => mapBody (ContinuousLinearMap.inl ℝ (Space d) (Space k)) (K j)
  let D := mapBody (ContinuousLinearMap.inr ℝ (Space d) (Space k)) (unitCube k)
  apply locus_of_product (by omega) (by simp [Space]) (fun j => C j + if j = i then D else 0)
    (a := 1) zero_lt_one
  intro t ht
  dsimp only [C, D]
  rw [mix_add_single, mix_map, ← mapBody_smul, complementary_sum, one_mul,
    measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  change evaluate c' t = volumeFunction K t * bodyVolume (t i • unitCube k)
  rw [he, hK t (fun j => (ht j).le), bodyVolume_smul _ (ht i).le, bodyVolume_unitCube, mul_one,
    mul_comm]

end Arithmetic

end
end Transport

/-! Trilinear mixed volume normalized as the coefficient of three
distinct variables in dimension three. -/

@[expose] public section Triple
noncomputable section

open Module VolumePolynomials MeasureTheory
open scoped Pointwise

namespace Arithmetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Six times the three-dimensional mixed volume of the three bodies. -/
def triple (A B C : ConvexBody E) : ℝ := 6 * mixedVolume3 volume A B C

theorem triple_nonneg (A B C : ConvexBody E) : 0 ≤ triple A B C :=
  mul_nonneg (by norm_num) (mixedVolume_nonnegative volume _)

theorem triple_swap (A B C : ConvexBody E) : triple A B C = triple B A C := by
  rw [triple, triple, mixedVolume3_swap_first]

theorem triple_flip (A B C : ConvexBody E) : triple A B C = triple A C B := by
  rw [triple, triple, mixedVolume3_swap_last]

theorem triple_cycle (A B C : ConvexBody E) : triple A B C = triple B C A := by
  rw [triple, triple, mixedVolume3_cycle volume A B C]

theorem triple_diag (hdim : finrank ℝ E = 3) (A : ConvexBody E) :
    triple A A A = 6 * volume.real (A : Set E) := by
  rw [triple, mixedVolume3_diagonal _ hdim]

theorem triple_translations (A B C : ConvexBody E) (x y z : E) :
    triple (translateBody x A) (translateBody y B) (translateBody z C) = triple A B C := by
  have h := mixedVolume_translate volume ![A,B,C] ![x,y,z]
  have he : (fun i : Fin 3 => translateBody (![x,y,z] i) (![A,B,C] i)) =
      ![translateBody x A, translateBody y B, translateBody z C] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact congrArg (fun r : ℝ => 6*r) h

@[simp] theorem triple_translate₁ (A B C : ConvexBody E) (x : E) :
    triple (translateBody x A) B C = triple A B C := by
  simpa using triple_translations A B C x 0 0

@[simp] theorem triple_translate₂ (A B C : ConvexBody E) (x : E) :
    triple A (translateBody x B) C = triple A B C := by
  simpa using triple_translations A B C 0 x 0

@[simp] theorem triple_translate₃ (A B C : ConvexBody E) (x : E) :
    triple A B (translateBody x C) = triple A B C := by
  simpa using triple_translations A B C 0 0 x

theorem triple_add₁ (A B C D : ConvexBody E) :
    triple (A+B) C D = triple A C D + triple B C D := by
  have h := mixedVolume_add volume ![A,C,D] 0 A B
  simp only [triple, mixedVolume3]
  simpa only [Matrix.vecCons, Fin.update_cons_zero, mul_add] using
    congrArg (fun r : ℝ => 6*r) h

theorem triple_add₂ (A B C D : ConvexBody E) :
    triple A (B+C) D = triple A B D + triple A C D := by
  rw [triple_swap, triple_add₁, triple_swap B, triple_swap C]

theorem triple_add₃ (A B C D : ConvexBody E) :
    triple A B (C+D) = triple A B C + triple A B D := by
  rw [triple_flip, triple_add₂, triple_flip A C, triple_flip A D]

@[simp] theorem triple_zero₁ (B C : ConvexBody E) : triple 0 B C = 0 := by
  have h := triple_add₁ 0 0 B C
  rw [add_zero] at h
  linarith

@[simp] theorem triple_zero₂ (A C : ConvexBody E) : triple A 0 C = 0 := by
  rw [triple_swap, triple_zero₁]

@[simp] theorem triple_zero₃ (A B : ConvexBody E) : triple A B 0 = 0 := by
  rw [triple_flip, triple_zero₂]

theorem triple_sum₁ {ι : Type*} (s : Finset ι) (K : ι → ConvexBody E) (B C : ConvexBody E) :
    triple (∑ i ∈ s, K i) B C = ∑ i ∈ s, triple (K i) B C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, triple_add₁, ih]

theorem triple_sum₂ {ι : Type*} (s : Finset ι) (A : ConvexBody E) (K : ι → ConvexBody E)
    (C : ConvexBody E) :
    triple A (∑ i ∈ s, K i) C = ∑ i ∈ s, triple A (K i) C := by
  rw [triple_swap, triple_sum₁]
  exact Finset.sum_congr rfl (fun i _ => triple_swap _ _ _)

theorem triple_sum₃ {ι : Type*} (s : Finset ι) (A B : ConvexBody E) (K : ι → ConvexBody E) :
    triple A B (∑ i ∈ s, K i) = ∑ i ∈ s, triple A B (K i) := by
  rw [triple_flip, triple_sum₂]
  exact Finset.sum_congr rfl (fun i _ => triple_flip _ _ _)

theorem triple_difference (hdim : finrank ℝ E = 3) (A B C : ConvexBody E) :
    triple A B C =
      volume.real ((A+B+C : ConvexBody E) : Set E) -
      volume.real ((A+B : ConvexBody E) : Set E) -
      volume.real ((A+C : ConvexBody E) : Set E) -
      volume.real ((B+C : ConvexBody E) : Set E) +
      volume.real (A : Set E) + volume.real (B : Set E) + volume.real (C : Set E) := by
  have h (K : ConvexBody E) : volume.real (K : Set E) = triple K K K / 6 := by
    rw [triple_diag hdim]; ring
  simp only [h, triple_add₁, triple_add₂, triple_add₃]
  simp only [triple_swap, triple_flip]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

theorem triple_map (hdim : finrank ℝ E = 3) (hdim' : finrank ℝ F = 3)
    (T : E →L[ℝ] F) {r : ℝ}
    (hT : ∀ K : ConvexBody E, volume.real (K : Set E) = r * volume.real (T '' (K : Set E)))
    (A B C : ConvexBody E) :
    triple A B C = r * triple (mapBody T A) (mapBody T B) (mapBody T C) := by
  rw [triple_difference hdim, triple_difference hdim']
  simp only [hT, ← mapBody_add, coe_mapBody]
  ring

theorem triple_frame (hdim : finrank ℝ E = 3) (T : E ≃L[ℝ] F) (A B C : ConvexBody E) :
    triple A B C = (LinearFrame.volumeFactor T : ℝ) *
      triple (mapBody T.toContinuousLinearMap A) (mapBody T.toContinuousLinearMap B)
        (mapBody T.toContinuousLinearMap C) :=
  triple_map hdim (T.toLinearEquiv.finrank_eq.symm.trans hdim) _
    (fun _ => LinearFrame.realVolume_eq_factor_mul_image T _) _ _ _

end Arithmetic

end
end Triple

/-! Recovering a prescribed trilinear table and squarefree segment
variables from *any* realization of its ordinary coefficient array. -/

@[expose] public section CubicBodies
noncomputable section

open Module VolumePolynomials MeasureTheory

namespace Arithmetic

variable {ι : Type*} {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Symmetric table of scaled triple mixed volumes of the family. -/
def bodyTable (K : ι → ConvexBody E) : Table ι ℝ :=
  fun i j k => triple (K i) (K j) (K k)

theorem bodyTable_symm (K : ι → ConvexBody E) : TableSymm (bodyTable K) :=
  ⟨fun _ _ _ => triple_swap _ _ _, fun _ _ _ => triple_flip _ _ _⟩

theorem evaluate_bodyTable (hdim : finrank ℝ E = 3) (u : Fin n ≃ ι)
    (K : ι → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate (cubic u (bodyTable K)) t = volume.real (mix (K ∘ u) t : Set E) := by
  have h := mixedVolume_weighted_sum_expansion volume (d := 3) (K ∘ u) t ht
  rw [mixedVolume_diagonal _ hdim] at h
  rw [evaluate_cubic]
  refine (Finset.sum_congr rfl ?_).trans h.symm
  intro p _
  have hv : ![K (u (p 0)), K (u (p 1)), K (u (p 2))] =
      (fun j : Fin 3 => (K ∘ u) (p j)) := by
    funext j
    fin_cases j <;> rfl
  rw [bodyTable, triple, mixedVolume3, hv, mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]

theorem cubic_locus (hdim : finrank ℝ E = 3) (u : Fin n ≃ ι)
    {T : Table ι ℝ} (K : ι → ConvexBody E)
    (h : ∀ i j k, triple (K i) (K j) (K k) = T i j k) :
    cubic u T ∈ VolumeLocus n 3 := by
  have he : bodyTable K = T := funext fun i => funext fun j => funext fun k => h i j k
  rw [← he]
  apply locus_of_product (by norm_num) hdim (K ∘ u) (a := 1) zero_lt_one
  intro t ht
  rw [one_mul]
  exact evaluate_bodyTable hdim _ _ _ (fun i => (ht i).le)

theorem cubic_recovers (u : Fin n ≃ ι) {T : Table ι ℝ} (hT : TableSymm T)
    {K : Fin n → Body 3} (h : Realizes K (cubic u T)) :
    ∀ i j k, triple (K (u.symm i)) (K (u.symm j)) (K (u.symm k)) = T i j k := by
  have hr : Realizes K (cubic u (bodyTable (K ∘ u.symm))) := by
    intro t ht
    rw [evaluate_bodyTable (by simp [Space]) _ _ _ ht]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rfl
  have he := cubic_injective u (bodyTable_symm _) hT (hr.unique h)
  intro i j k
  change bodyTable (K ∘ u.symm) i j k = _
  rw [he]

theorem cubic_full (u : Fin n ≃ ι) {T : Table ι ℝ} (hT : TableSymm T)
    {K : Fin n → Body 3} (h : Realizes K (cubic u T))
    {i j k : ι} (hp : 0 < T i j k) : 0 < bodyVolume (∑ a, K a) := by
  let p := ![u.symm i,u.symm j,u.symm k]
  have hc : 0 < cubic u T (counts p) := by
    rw [cubic_counts hT]
    exact mul_pos (multiplicity_pos _) (div_pos (by simpa [p]) (by norm_num))
  have hn := h.coefficients_nonnegative
  rw [← h.sum_coefficients]
  exact hc.trans_le (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ _))

theorem centered_cubic (u : Fin n ≃ ι) {T : Table ι ℝ} (hT : TableSymm T)
    {i j k : ι} (hp : 0 < T i j k) (hc : cubic u T ∈ VolumeLocus n 3) :
    ∃ K : ι → Body 3, (∀ i, (0 : Space 3) ∈ K i) ∧
      (∀ i j k, triple (K i) (K j) (K k) = T i j k) ∧
      (∀ i, (∀ j, T i i j = 0) → ∃ a b : Space 3, K i = segmentBody a b) := by
  obtain ⟨L,hL⟩ := hc
  choose p hp' using fun i => (L i).nonempty
  let D (i : Fin n) := translateBody (-(p i)) (L i)
  have hD : Realizes D (cubic u T) := hL.translate (fun i => -p i)
  have h₀ (i : Fin n) : (0 : Space 3) ∈ D i := zero_mem_translateBody_neg (hp' i)
  refine ⟨D ∘ u.symm, fun i => h₀ _, cubic_recovers u hT hD, ?_⟩
  intro z hz
  have hfull := cubic_full u hT hD hp
  obtain ⟨α,hα,he,-⟩ := degree_dimension hD hfull {u.symm z}
  have hsf := cubic_squarefree (u := u) hT hz α hα.ne'
  simp only [partialExponent, partialBodySum, Finset.sum_singleton,
    HigherLift.affineDimension_eq_linearHull _ (h₀ _)] at he
  obtain ⟨a,b,-,-,hab⟩ := exists_segment_of_finrank_linearHull_le_one _ (h₀ (u.symm z))
    (he ▸ hsf)
  exact ⟨a,b,body_eq_segmentBody hab⟩

end Arithmetic

end
end CubicBodies

end Papers.HeineShephard
