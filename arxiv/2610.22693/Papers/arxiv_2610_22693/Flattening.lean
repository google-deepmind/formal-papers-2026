/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth flattening of Taylor arrays (arXiv:2610.22693v1, Proposition 4.4)

The grid values `∂^α f(β/K)` are arranged into a single sequence along the lexicographic order.
As in the paper's proof, the row functions `F_ν(u) = ∂^α f(u, β̃(ν)/K)` are placed on the even
unit intervals and Hermite bridges `H_ν` (polynomials of degree `< 2h` matching the derivatives
of order `< h` of `F_ν` at `1` and of `F_{ν+1}` at `0`) on the odd unit intervals. The assembled
function `G` on `[0, ∞)` has (one-sided) derivatives `G^{(1)}, …, G^{(h-1)}`, all bounded by a
constant depending only on `s`, `G^{(h-1)}` has a `θ`-Hölder modulus at distances `≤ 1`, and
`y_i = G(i/K)`. The difference bounds follow from `|Δ^ℓ y_i| ≤ K^{-ℓ} ‖G^{(ℓ)}‖_∞` (`ℓ < h`) and,
leaving the last difference unexpanded, from the Hölder modulus of `G^{(h-1)}` (`ℓ = h`).

## Differences from the paper's proof

* The Hölder modulus of `G^{(h-1)}` is used only at distance `1/K ≤ 1` (the two arguments in
  the representation of `Δ^h y_i` differ by exactly `1/K`), so there is no assumption
  `K ≥ h + 1` and no separate case `K < h + 1`. The case `d = 1` is the case of a single row.
* `G` is defined on `[0, ∞)`, with a row for every `ν ∈ ℕ` (digits taken mod `K`), so the index
  restriction `i + ℓ ≤ M - 1` is not needed.
* `|Δ^ℓ y_i| ≤ K^{-ℓ} ‖G^{(ℓ)}‖_∞` is proved by induction with the mean value theorem instead of
  the iterated-integral representation.
* Existence, uniqueness, and the derivative bounds of the Hermite bridges are proved: uniqueness
  from `X^h (X - 1)^h ∣ p`, the bounds from the norm of the inverse linear map.
-/


public section

noncomputable section

namespace Papers.arxiv_2610_22693

open Finset

/-- The flattened position `κ(β) = β₁ + 2K ∑_{j=2}^D βⱼ K^{j-2}` of a grid index
`β ∈ {0, …, K-1}^D` (equation (4.3); coordinates are `0`-indexed in Lean). -/
@[expose] def flatIndex {D : ℕ} (K : ℕ) (β : Fin D → Fin K) : ℕ :=
  ∑ j : Fin D, (if (j : ℕ) = 0 then 1 else 2 * K * K ^ ((j : ℕ) - 1)) * (β j : ℕ)

/-! ### Hermite bridges

The Hermite interpolation map `p ↦ ((p^{(j)}(0))_{j<h}, (p^{(j)}(1))_{j<h})` is injective on
polynomials of degree `< 2h`, hence a linear bijection between `2h`-dimensional spaces; its
inverse is a bounded linear map, which bounds the bridge derivatives uniformly. -/

section Hermite

open Polynomial

/-- Uniqueness of Hermite interpolation: a polynomial of degree `< 2h` whose derivatives of
order `< h` vanish at `0` and at `1` is zero. -/
private lemma hermite_unique (h : ℕ) (p : ℝ[X]) (hp : p.degree < ↑(2 * h))
    (h0 : ∀ j < h, (derivative^[j] p).eval 0 = 0)
    (h1 : ∀ j < h, (derivative^[j] p).eval 1 = 0) : p = 0 := by
  by_contra hne
  have hm : ∀ t : ℝ, (∀ j < h, (derivative^[j] p).eval t = 0) → (X - C t) ^ h ∣ p := by
    intro t ht
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · simp
    have := lt_rootMultiplicity_of_isRoot_iterate_derivative hne (n := h - 1) (t := t)
      fun m hm ↦ ht m (by omega)
    exact (pow_dvd_pow _ (by omega)).trans (pow_rootMultiplicity_dvd p t)
  have hcop : IsCoprime ((X - C (0 : ℝ)) ^ h) ((X - C 1) ^ h) :=
    (isCoprime_X_sub_C_of_isUnit_sub (by norm_num)).pow
  have hdvd := natDegree_le_of_dvd (hcop.mul_dvd (hm 0 h0) (hm 1 h1)) hne
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] at hdvd
  have := (natDegree_lt_iff_degree_lt hne).mpr hp
  omega

/-- The endpoint data `((p^{(j)}(0))_{j<h}, (p^{(j)}(1))_{j<h})` of a polynomial. -/
private def hermiteData (h : ℕ) : ℝ[X] →ₗ[ℝ] (Fin h ⊕ Fin h → ℝ) where
  toFun p := Sum.elim (fun j ↦ (derivative^[j] p).eval 0) (fun j ↦ (derivative^[j] p).eval 1)
  map_add' p q := by
    ext (j | j) <;> simp [iterate_map_add]
  map_smul' c p := by
    ext (j | j) <;> simp [iterate_derivative_smul]

/-- The Hermite map on coefficient vectors: `c ↦` the endpoint data of `∑_{i<2h} cᵢ Xⁱ`. -/
private def hermiteMap (h : ℕ) : (Fin (2 * h) → ℝ) →ₗ[ℝ] (Fin h ⊕ Fin h → ℝ) :=
  hermiteData h ∘ₗ (degreeLT ℝ (2 * h)).subtype ∘ₗ (degreeLTEquiv ℝ (2 * h)).symm.toLinearMap

private lemma hermiteMap_bijective (h : ℕ) : Function.Bijective (hermiteMap h) := by
  have hinj : Function.Injective (hermiteMap h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    set P := (degreeLTEquiv ℝ (2 * h)).symm c
    have hP : (P : ℝ[X]) = 0 := hermite_unique h P (mem_degreeLT.mp P.2)
      (fun j hj ↦ congrFun hc (Sum.inl ⟨j, hj⟩)) (fun j hj ↦ congrFun hc (Sum.inr ⟨j, hj⟩))
    have : P = 0 := Subtype.ext hP
    simpa [P] using this
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum]
  ring

/-- Derivatives of a polynomial of degree `< 2h` with bounded coefficients are bounded on
`[0, 1]`. -/
private lemma abs_eval_iterate_derivative_le {h : ℕ} {P : ℝ[X]} (hdeg : P.degree < ↑(2 * h))
    {C : ℝ} (hcoeff : ∀ i, |P.coeff i| ≤ C) (k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |(derivative^[k] P).eval u| ≤ C * ∑ i ∈ range (2 * h + 1), ((i + k).descFactorial k : ℝ) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hcoeff 0)
  have hnat : (derivative^[k] P).natDegree < 2 * h + 1 := by
    refine (natDegree_iterate_derivative _ k).trans_lt ?_
    by_cases hP0 : P = 0
    · simp [hP0]
    · have := (natDegree_lt_iff_degree_lt hP0).mpr hdeg; omega
  rw [eval_eq_sum_range' hnat]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu1 : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  calc ∑ i ∈ range (2 * h + 1), |(derivative^[k] P).coeff i * u ^ i|
      ≤ ∑ i ∈ range (2 * h + 1), C * ((i + k).descFactorial k : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [coeff_iterate_derivative, nsmul_eq_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
        calc _ ≤ (((i + k).descFactorial k : ℝ) * C) * 1 := by
              gcongr
              · exact hcoeff _
              · exact pow_le_one₀ (abs_nonneg _) hu1
          _ = _ := by ring
    _ = C * ∑ i ∈ range (2 * h + 1), ((i + k).descFactorial k : ℝ) := by rw [mul_sum]

/-- Hermite bridges: for endpoint data `a, b` bounded by one there is a polynomial `P` of degree
`≤ 2h - 1` with `P^{(j)}(0) = a j` and `P^{(j)}(1) = b j` for `j < h`, whose derivatives of
order `≤ h` are bounded on `[0, 1]` by a constant depending only on `h`. -/
private lemma hermite_exists (h : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ a b : ℕ → ℝ,
    (∀ j < h, |a j| ≤ 1) → (∀ j < h, |b j| ≤ 1) →
    ∃ P : ℝ[X], P.degree < ↑(2 * h) ∧
      (∀ j < h, (derivative^[j] P).eval 0 = a j ∧ (derivative^[j] P).eval 1 = b j) ∧
      ∀ k ≤ h, ∀ u ∈ Set.Icc (0 : ℝ) 1, |(derivative^[k] P).eval u| ≤ c := by
  set e := LinearEquiv.ofBijective (hermiteMap h) (hermiteMap_bijective h)
  set L := LinearMap.toContinuousLinearMap
    (e.symm : (Fin h ⊕ Fin h → ℝ) →ₗ[ℝ] (Fin (2 * h) → ℝ))
  refine ⟨‖L‖ * ∑ k ∈ range (h + 1), ∑ i ∈ range (2 * h + 1), ((i + k).descFactorial k : ℝ),
    by positivity, fun a b ha hb ↦ ?_⟩
  set v : Fin h ⊕ Fin h → ℝ := Sum.elim (fun j ↦ a j) (fun j ↦ b j)
  set c := e.symm v
  set P := (degreeLTEquiv ℝ (2 * h)).symm c
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rcases i with j | j
    · simpa [v, Real.norm_eq_abs] using ha j j.isLt
    · simpa [v, Real.norm_eq_abs] using hb j j.isLt
  have hc : ‖c‖ ≤ ‖L‖ := by
    have := L.le_opNorm v
    rw [LinearMap.coe_toContinuousLinearMap'] at this
    exact this.trans (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  have hdeg : (P : ℝ[X]).degree < ↑(2 * h) := mem_degreeLT.mp P.2
  have hcoeff : ∀ i, |(P : ℝ[X]).coeff i| ≤ ‖L‖ := by
    intro i
    by_cases hi : i < 2 * h
    · have : (P : ℝ[X]).coeff i = c ⟨i, hi⟩ :=
        congrFun (LinearEquiv.apply_symm_apply (degreeLTEquiv ℝ (2 * h)) c) ⟨i, hi⟩
      rw [this, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm c _).trans hc
    · rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast (not_lt.mp hi))),
        abs_zero]
      exact norm_nonneg _
  have hdata : hermiteMap h c = v := LinearEquiv.apply_symm_apply e v
  refine ⟨P, hdeg, fun j hj ↦ ⟨congrFun hdata (Sum.inl ⟨j, hj⟩),
    congrFun hdata (Sum.inr ⟨j, hj⟩)⟩, fun k hk u hu ↦ ?_⟩
  refine (abs_eval_iterate_derivative_le hdeg hcoeff k hu).trans ?_
  gcongr
  exact single_le_sum (f := fun k ↦ ∑ i ∈ range (2 * h + 1), ((i + k).descFactorial k : ℝ))
    (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))

end Hermite

/-! ### The glued function `G`

Given pieces `J p` on the unit intervals `[p, p + 1]` (with jets `J p m`, `m` the order of the
derivative), `glue J m (p + u) = J p m u` for `u ∈ [0, 1)`. When the jets match at the junction
points, the glued jets are one-sided derivatives of each other, inherit the bounds of the pieces,
and the Hölder modulus of the top jet survives by inserting the (at most one) junction point. -/

/-- The function assembled from the pieces `J p` placed on the unit intervals `[p, p + 1]`. -/
private def glue (J : ℕ → ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ := J ⌊x⌋₊ m (x - ⌊x⌋₊)

private lemma glue_natCast_add (J : ℕ → ℕ → ℝ → ℝ) (m p : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) : glue J m (p + u) = J p m u := by
  have : ⌊(p : ℝ) + u⌋₊ = p :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  simp only [glue, this, add_sub_cancel_left]

private lemma glue_eqOn (J : ℕ → ℕ → ℝ → ℝ) (m : ℕ) (hJ : ∀ p, J p m 1 = J (p + 1) m 0)
    (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (p : ℝ) (p + 1)) : glue J m x = J p m (x - p) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have := glue_natCast_add J m (p + 1) le_rfl zero_lt_one
    push_cast at this
    rw [add_zero] at this
    rw [this, add_sub_cancel_left, hJ]
  · have := glue_natCast_add J m p (sub_nonneg.mpr hx.1) (by linarith)
    rwa [add_sub_cancel] at this

private lemma glue_hasDerivWithinAt_Icc (J : ℕ → ℕ → ℝ → ℝ) (m : ℕ)
    (hJ0 : ∀ p, J p m 1 = J (p + 1) m 0) (hJ1 : ∀ p, J p (m + 1) 1 = J (p + 1) (m + 1) 0)
    (hd : ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (J p m) (J p (m + 1) u) (Set.Icc 0 1) u)
    (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (p : ℝ) (p + 1)) :
    HasDerivWithinAt (glue J m) (glue J (m + 1) x) (Set.Icc (p : ℝ) (p + 1)) x := by
  have hmaps : Set.MapsTo (fun z : ℝ ↦ z - p) (Set.Icc (p : ℝ) (p + 1)) (Set.Icc 0 1) :=
    fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h1 := (hd p (x - p) (hmaps hx)).comp x
    ((hasDerivAt_id' x).sub_const (p : ℝ)).hasDerivWithinAt hmaps
  rw [mul_one] at h1
  rw [glue_eqOn J (m + 1) hJ1 p hx]
  exact h1.congr_of_mem (fun z hz ↦ glue_eqOn J m hJ0 p hz) hx

/-- Regularity of `G`: on `[0, ∞)`, including the junction points (where the one-sided
derivatives of the two neighbouring pieces match), glued jet `m + 1` is the derivative of glued
jet `m`. -/
private lemma glue_hasDerivWithinAt (J : ℕ → ℕ → ℝ → ℝ) (m : ℕ)
    (hJ0 : ∀ p, J p m 1 = J (p + 1) m 0) (hJ1 : ∀ p, J p (m + 1) 1 = J (p + 1) (m + 1) 0)
    (hd : ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (J p m) (J p (m + 1) u) (Set.Icc 0 1) u)
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (glue J m) (glue J (m + 1) x) (Set.Ici 0) x := by
  have hp1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hp2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hR := glue_hasDerivWithinAt_Icc J m hJ0 hJ1 hd ⌊x⌋₊ ⟨hp1, hp2.le⟩
  rcases eq_or_lt_of_le hp1 with hxp | hxp
  · rcases Nat.eq_zero_or_pos ⌊x⌋₊ with hp0 | hp0
    · rw [hp0, Nat.cast_zero] at hxp hR
      refine hR.mono_of_mem_nhdsWithin ?_
      rw [← hxp, zero_add]
      exact Icc_mem_nhdsGE zero_lt_one
    · obtain ⟨q, hq⟩ : ∃ q, ⌊x⌋₊ = q + 1 := ⟨⌊x⌋₊ - 1, by omega⟩
      rw [hq] at hxp hR
      push_cast at hxp hR
      have hL := glue_hasDerivWithinAt_Icc J m hJ0 hJ1 hd q (x := x)
        ⟨by linarith, by linarith⟩
      have hU := hL.union hR
      rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hU
      exact (hU.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))).hasDerivWithinAt
  · exact (hR.hasDerivAt (Icc_mem_nhds hxp hp2)).hasDerivWithinAt

private lemma glue_bound (J : ℕ → ℕ → ℝ → ℝ) (m : ℕ) (B : ℝ)
    (hb : ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, |J p m u| ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    |glue J m x| ≤ B :=
  hb _ _ ⟨sub_nonneg.mpr (Nat.floor_le hx), by linarith [Nat.lt_floor_add_one x]⟩

/-- The Hölder modulus of the glued top jet at distances `≤ 1`: two such points cross at most one
junction point, which is inserted. -/
private lemma glue_holder (J : ℕ → ℕ → ℝ → ℝ) (m : ℕ) (hJ : ∀ p, J p m 1 = J (p + 1) m 0)
    (B θ : ℝ) (hθ : 0 ≤ θ)
    (hH : ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |J p m u - J p m v| ≤ B * |u - v| ^ θ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    |glue J m y - glue J m x| ≤ 2 * B * (y - x) ^ θ := by
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans (hH 0 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩)
    rwa [zero_sub, abs_neg, abs_one, Real.one_rpow, mul_one] at this
  have hp1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hp2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hxI : x ∈ Set.Icc (⌊x⌋₊ : ℝ) (⌊x⌋₊ + 1) := ⟨hp1, hp2.le⟩
  have hpow : ∀ w, 0 ≤ w → w ≤ y - x → B * |w| ^ θ ≤ B * (y - x) ^ θ := fun w hw0 hw ↦ by
    rw [abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw0 hw hθ) hB
  have hyx : 0 ≤ B * (y - x) ^ θ := mul_nonneg hB (Real.rpow_nonneg (by linarith) _)
  rcases le_or_gt y (⌊x⌋₊ + 1) with hyp | hyp
  · rw [glue_eqOn J m hJ _ ⟨by linarith, hyp⟩, glue_eqOn J m hJ _ hxI]
    have := hH ⌊x⌋₊ (y - ⌊x⌋₊) ⟨by linarith, by linarith⟩ (x - ⌊x⌋₊) ⟨by linarith, by linarith⟩
    rw [sub_sub_sub_cancel_right] at this
    linarith [hpow (y - x) (by linarith) le_rfl]
  · have hyI : y ∈ Set.Icc ((⌊x⌋₊ + 1 : ℕ) : ℝ) ((⌊x⌋₊ + 1 : ℕ) + 1) := by
      push_cast; constructor <;> linarith
    rw [glue_eqOn J m hJ _ hyI, glue_eqOn J m hJ _ hxI]
    push_cast
    have h1 := hH (⌊x⌋₊ + 1) (y - (⌊x⌋₊ + 1)) ⟨by linarith, by linarith⟩ 0
      ⟨le_rfl, zero_le_one⟩
    have h2 := hH ⌊x⌋₊ 1 ⟨zero_le_one, le_rfl⟩ (x - ⌊x⌋₊) ⟨by linarith, by linarith⟩
    rw [← hJ] at h1
    have e : J (⌊x⌋₊ + 1) m (y - (⌊x⌋₊ + 1)) - J ⌊x⌋₊ m (x - ⌊x⌋₊) =
        (J (⌊x⌋₊ + 1) m (y - (⌊x⌋₊ + 1)) - J ⌊x⌋₊ m 1) + (J ⌊x⌋₊ m 1 - J ⌊x⌋₊ m (x - ⌊x⌋₊)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := hpow (y - (⌊x⌋₊ + 1) - 0) (by linarith) (by linarith)
    have h4 := hpow (1 - (x - ⌊x⌋₊)) (by linarith) (by linarith)
    linarith

/-! ### Finite differences of samples of `G`

`Δ^ℓ y_i` with `y_i = G(i/K)` is the `ℓ`-fold difference `Δ_δ^ℓ G(iδ)` with step `δ = 1/K`, and
`|Δ_δ^ℓ G(x)| ≤ δ^ℓ ‖G^{(ℓ)}‖_∞` (the paper's iterated fundamental theorem of calculus, here via
the mean value theorem). -/

/-- The forward difference `(Δ_δ g)(x) = g(x + δ) - g(x)` with step `δ`. -/
private def shiftDiff (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g (x + δ) - g x

private lemma fwdDiffIter_eq_shiftDiff (K : ℝ) (ℓ : ℕ) : ∀ (g : ℝ → ℝ) (i : ℕ),
    fwdDiffIter ℓ (fun i : ℕ ↦ g (i / K)) i = (shiftDiff (1 / K))^[ℓ] g (i / K) := by
  induction ℓ with
  | zero => exact fun _ _ ↦ rfl
  | succ ℓ ih =>
    intro g i
    have : fwdDiff 1 (fun i : ℕ ↦ g (i / K)) = fun i : ℕ ↦ shiftDiff (1 / K) g (i / K) := by
      funext j
      simp only [fwdDiff, shiftDiff, Nat.cast_add, Nat.cast_one, add_div]
    rw [fwdDiffIter, Function.iterate_succ_apply, this, Function.iterate_succ_apply]
    exact ih _ i

private lemma shiftDiff_hasDerivWithinAt {f f' : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Set.Ici 0) x) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (shiftDiff δ f) (shiftDiff δ f' x) (Set.Ici 0) x := by
  have hmaps : Set.MapsTo (fun z : ℝ ↦ z + δ) (Set.Ici 0) (Set.Ici 0) := fun z hz ↦ by
    rw [Set.mem_Ici] at hz ⊢; linarith
  have h1 := (hf (x + δ) (by linarith)).comp x ((hasDerivAt_id' x).add_const δ).hasDerivWithinAt
    hmaps
  rw [mul_one] at h1
  exact h1.sub (hf x hx)

private lemma abs_shiftDiff_le {f f' : ℝ → ℝ} {δ B : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Set.Ici 0) x) (hB : ∀ x, 0 ≤ x → |f' x| ≤ B)
    {x : ℝ} (hx : 0 ≤ x) : |shiftDiff δ f x| ≤ B * δ := by
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (C := B) (fun z hz ↦ hf z hz) (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hB z hz)
    (x := x) (y := x + δ) hx (by rw [Set.mem_Ici]; linarith)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hδ] at this

/-- `|Δ_δ^ℓ g₀(x)| ≤ δ^ℓ sup |g_ℓ|` for a jet `g₀, …, g_ℓ` of one-sided derivatives on `[0, ∞)`. -/
private lemma abs_shiftDiff_iter_le {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : ℕ) : ∀ (B : ℝ) (g : ℕ → ℝ → ℝ),
    (∀ m < ℓ, ∀ x, 0 ≤ x → HasDerivWithinAt (g m) (g (m + 1) x) (Set.Ici 0) x) →
    (∀ x, 0 ≤ x → |g ℓ x| ≤ B) → ∀ x, 0 ≤ x → |(shiftDiff δ)^[ℓ] (g 0) x| ≤ δ ^ ℓ * B := by
  induction ℓ with
  | zero => exact fun B g _ hB x hx ↦ by simpa using hB x hx
  | succ ℓ ih =>
    intro B g hd hB x hx
    rw [Function.iterate_succ_apply]
    have := ih (B * δ) (fun m ↦ shiftDiff δ (g m))
      (fun m hm z hz ↦ shiftDiff_hasDerivWithinAt hδ (hd m (by omega)) hz)
      (fun z hz ↦ abs_shiftDiff_le hδ (hd ℓ (by omega)) hB hz) x hx
    rw [show δ ^ ℓ * (B * δ) = δ ^ (ℓ + 1) * B by ring] at this
    exact this

/-! ### Row functions -/

/-- Partial derivative on the unit cube along a list of coordinate directions. -/
private def lpd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L : List (Fin n)) (x : Fin n → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ L.length f (unitCube n) x (fun k ↦ Pi.single (L.get k) 1)

private lemma multiIndexDirs_add_single {D' : ℕ} (α : Fin (D' + 1) → ℕ) (m : ℕ) :
    multiIndexDirs (α + Pi.single 0 m) = List.replicate m 0 ++ multiIndexDirs α := by
  simp only [multiIndexDirs, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
    Pi.add_apply, Pi.single_eq_same]
  rw [show α 0 + m = m + α 0 from Nat.add_comm _ _, List.replicate_add, List.append_assoc]
  congr 2

private lemma multiIndexOrder_add_single {D' : ℕ} (α : Fin (D' + 1) → ℕ) (m : ℕ) :
    multiIndexOrder (α + Pi.single 0 m) = multiIndexOrder α + m := by
  simp [multiIndexOrder, sum_add_distrib]

private lemma lpd_cons_hasDerivWithinAt {D' : ℕ} (f : (Fin (D' + 1) → ℝ) → ℝ) (N : ℕ)
    (hf : ContDiffOn ℝ (N : ℕ) f (unitCube (D' + 1))) (L : List (Fin (D' + 1)))
    (hL : L.length < N) (c : Fin D' → ℝ) (hc : c ∈ Set.Icc 0 1) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u : ℝ ↦ lpd f L (Fin.cons u c))
      (lpd f (0 :: L) (Fin.cons u c)) (Set.Icc 0 1) u := by
  set S := unitCube (D' + 1)
  set Φ := iteratedFDerivWithin ℝ L.length f S
  have hmaps : Set.MapsTo (fun u : ℝ ↦ (Fin.cons u c : Fin (D' + 1) → ℝ)) (Set.Icc 0 1) S := by
    intro u hu
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hu.1
      · simpa using hc.1 j
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hu.2
      · simpa using hc.2 j
  have hγ : HasDerivWithinAt (fun u : ℝ ↦ (Fin.cons u c : Fin (D' + 1) → ℝ))
      (Pi.single 0 1) (Set.Icc 0 1) u := by
    have : (fun u : ℝ ↦ (Fin.cons u c : Fin (D' + 1) → ℝ)) =
        fun u ↦ (Fin.cons 0 c : Fin (D' + 1) → ℝ) + u • Pi.single 0 1 := by
      funext u; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [this]
    simpa using (((hasDerivAt_id u).smul_const
      (Pi.single 0 1 : Fin (D' + 1) → ℝ)).const_add
      (Fin.cons 0 c : Fin (D' + 1) → ℝ)).hasDerivWithinAt
  have hΦ : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S (Fin.cons u c)) S (Fin.cons u c) :=
    ((hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hL)
      (uniqueDiffOn_unitCube _)) _ (hmaps hu)).hasFDerivWithinAt
  have h2 := hΦ.comp_hasDerivWithinAt u hγ hmaps
  have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin L.length ↦ Fin (D' + 1) → ℝ) ℝ
    (fun k ↦ Pi.single (L.get k) 1)).hasFDerivAt.comp_hasDerivWithinAt u h2
  convert h3 using 1
  · rfl
  simp only [lpd]
  exact iteratedFDerivWithin_succ_apply_left (n := L.length) _


/-- Jets of the row function `u ↦ ∂^α f(u, c)`: `rowJet f α c m u = ∂^{α + m e₁} f(u, c)`. -/
private def rowJet {D' : ℕ} (f : (Fin (D' + 1) → ℝ) → ℝ) (α : Fin (D' + 1) → ℕ)
    (c : Fin D' → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  lpd f (List.replicate m 0 ++ multiIndexDirs α) (Fin.cons u c)

private lemma rowJet_eq {D' : ℕ} (f : (Fin (D' + 1) → ℝ) → ℝ) (α : Fin (D' + 1) → ℕ)
    (c : Fin D' → ℝ) (m : ℕ) (u : ℝ) :
    rowJet f α c m u =
      multiIndexPartial (α + Pi.single 0 m) f (unitCube (D' + 1)) (Fin.cons u c) := by
  rw [rowJet, multiIndexPartial, multiIndexDirs_add_single]
  rfl

private lemma cons_mem_unitCube {D' : ℕ} (c : Fin D' → ℝ) (hc : c ∈ Set.Icc 0 1) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : (Fin.cons u c : Fin (D' + 1) → ℝ) ∈ unitCube (D' + 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hu.1
    · simpa using hc.1 j
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hu.2
    · simpa using hc.2 j

private lemma norm_cons_sub_cons_le {D' : ℕ} (c : Fin D' → ℝ) (u v : ℝ) :
    ‖(Fin.cons u c : Fin (D' + 1) → ℝ) - Fin.cons v c‖ ≤ |u - v| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Real.norm_eq_abs]
  · simp

/-- The properties of the row functions `t ↦ ∂^{α + m e₀} f(t, c)` used in Proposition 4.4:
derivatives along the row, bounds, and the Hölder condition of the top derivative. -/
private structure RowProps {D' : ℕ} (s : ℝ) (α : Fin (D' + 1) → ℕ)
    (f : (Fin (D' + 1) → ℝ) → ℝ) (c : Fin D' → ℝ) : Prop where
  deriv : ∀ m, m + 1 < ⌈s⌉₊ - multiIndexOrder α → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (rowJet f α c m) (rowJet f α c (m + 1) x) (Set.Icc 0 1) x
  bound : ∀ m < ⌈s⌉₊ - multiIndexOrder α, ∀ x ∈ Set.Icc (0 : ℝ) 1, |rowJet f α c m x| ≤ 1
  holder : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |rowJet f α c (⌈s⌉₊ - multiIndexOrder α - 1) y -
        rowJet f α c (⌈s⌉₊ - multiIndexOrder α - 1) x| ≤
      1 * |y - x| ^ (s - ((⌈s⌉₊ - 1 : ℕ) : ℝ))

/-- Every row `t ↦ f(t, c)` of a Hölder function satisfies `RowProps`. -/
private lemma row_props {D' : ℕ} (s : ℝ) (α : Fin (D' + 1) → ℕ)
    (hα : (multiIndexOrder α : ℝ) < s) (f : (Fin (D' + 1) → ℝ) → ℝ)
    (hf : f ∈ holderClass s 1 (0 : Fin (D' + 1) → ℝ) 1) (c : Fin D' → ℝ)
    (hc : c ∈ Set.Icc 0 1) : RowProps s α f c := by
  obtain ⟨hcd, hbd, hhol⟩ := hf
  have hαN : multiIndexOrder α < ⌈s⌉₊ := Nat.lt_ceil.mpr hα
  have hθ : 0 < s - ((⌈s⌉₊ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s from le_trans (Nat.cast_nonneg _) hα.le)]
  refine ⟨fun m hm x hx ↦ ?_, fun m hm x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have := lpd_cons_hasDerivWithinAt f (⌈s⌉₊ - 1) hcd
      (List.replicate m 0 ++ multiIndexDirs α)
      (by simp only [List.length_append, List.length_replicate,
          length_multiIndexDirs]; omega) c hc x hx
    exact this
  · rw [rowJet_eq]
    exact hbd _ (by rw [multiIndexOrder_add_single]; omega) _ (cons_mem_unitCube c hc x hx)
  · rw [one_mul, rowJet_eq, rowJet_eq]
    rcases eq_or_ne y x with rfl | hne
    · simp only [sub_self, abs_zero]
      exact Real.rpow_nonneg le_rfl _
    have hne' : (Fin.cons y c : Fin (D' + 1) → ℝ) ≠ Fin.cons x c := by
      intro h; exact hne (by simpa using congrFun h 0)
    have h1 := hhol (α + Pi.single 0 (⌈s⌉₊ - multiIndexOrder α - 1))
      (by rw [multiIndexOrder_add_single]; omega) _
      (cons_mem_unitCube c hc y hy) _ (cons_mem_unitCube c hc x hx) hne'
    have hpos : 0 < ‖(Fin.cons y c : Fin (D' + 1) → ℝ) - Fin.cons x c‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne')
    rw [div_le_one (Real.rpow_pos_of_pos hpos _)] at h1
    exact h1.trans (Real.rpow_le_rpow (norm_nonneg _) (norm_cons_sub_cons_le c y x) hθ.le)


/-- `0 < s - (⌈s⌉ - 1) ≤ 1`. -/
private lemma ceil_theta {s : ℝ} (hs : 0 < s) :
    0 < s - ((⌈s⌉₊ - 1 : ℕ) : ℝ) ∧ s - ((⌈s⌉₊ - 1 : ℕ) : ℝ) ≤ 1 := by
  have hN1 : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  rw [Nat.cast_sub hN1, Nat.cast_one]
  exact ⟨by linarith [Nat.ceil_lt_add_one hs.le], by linarith [Nat.le_ceil s]⟩

/-- A common bound `Cp ≥ 1` for finitely many nonnegative constants. -/
private lemma exists_common_bound (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (N : ℕ) :
    ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ j ≤ N, c j ≤ Cp := by
  refine ⟨1 + ∑ j ∈ range (N + 1), c j, ?_, fun j hj ↦ ?_⟩
  · linarith [sum_nonneg fun j (_ : j ∈ range (N + 1)) ↦ hc j]
  · linarith [single_le_sum (fun j _ ↦ hc j) (mem_range.mpr (Nat.lt_succ_of_le hj))]

/-- The base-`K` digits `(⌊ν / K^j⌋ mod K) / K`, `j < D'`, of `ν`. -/
private def digs (K D' ν : ℕ) : Fin D' → ℝ := fun j ↦ ((ν / K ^ (j : ℕ) % K : ℕ) : ℝ) / K

private lemma digs_mem {K : ℕ} (hK : 1 ≤ K) (D' ν : ℕ) :
    digs K D' ν ∈ Set.Icc (0 : Fin D' → ℝ) 1 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨fun j ↦ by simp only [digs, Pi.zero_apply]; positivity, fun j ↦ ?_⟩
  have : ((ν / K ^ (j : ℕ) % K : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.mod_lt _ hK).le
  exact (div_le_one hKr).mpr this

/-- Rows on the even unit intervals, Hermite bridges on the odd ones. -/
private def jetPieces (row : ℕ → ℕ → ℝ → ℝ) (H : ℕ → Polynomial ℝ) (p m : ℕ) (u : ℝ) : ℝ :=
  if p % 2 = 0 then row (p / 2) m u else (Polynomial.derivative^[m] (H (p / 2))).eval u

private lemma jetPieces_even (row : ℕ → ℕ → ℝ → ℝ) (H : ℕ → Polynomial ℝ) (ν m : ℕ) :
    jetPieces row H (2 * ν) m = row ν m := by
  funext u
  simp only [jetPieces, Nat.mul_mod_right, ite_true]
  rw [Nat.mul_div_cancel_left _ two_pos]

private lemma jetPieces_odd (row : ℕ → ℕ → ℝ → ℝ) (H : ℕ → Polynomial ℝ) (ν m : ℕ) :
    jetPieces row H (2 * ν + 1) m = fun u ↦ (Polynomial.derivative^[m] (H ν)).eval u := by
  funext u
  simp only [jetPieces, show (2 * ν + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  rw [show (2 * ν + 1) / 2 = ν by omega]

/-- The jet of order `h - 1` of a polynomial whose `h`-th derivative is bounded by `C` on
`[0, 1]` is `θ`-Hölder there with constant `C`. -/
private lemma poly_holder {P : Polynomial ℝ} {h : ℕ} (hh1 : 1 ≤ h) {C θ : ℝ} (hC : 0 ≤ C)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hbd : ∀ z ∈ Set.Icc (0 : ℝ) 1, |(Polynomial.derivative^[h] P).eval z| ≤ C)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |(Polynomial.derivative^[h - 1] P).eval u - (Polynomial.derivative^[h - 1] P).eval v| ≤
      C * |u - v| ^ θ := by
  have hder : ∀ z, HasDerivAt (fun u ↦ (Polynomial.derivative^[h - 1] P).eval u)
      ((Polynomial.derivative^[h] P).eval z) z := by
    intro z
    have := Polynomial.hasDerivAt (Polynomial.derivative^[h - 1] P) z
    rwa [← Function.iterate_succ_apply' (f := Polynomial.derivative), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hh1] at this
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hder z).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact hbd z hz) hv hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 : |u - v| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  calc |u - v| = |u - v| ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ |u - v| ^ θ := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h1 hθ0.le hθ1

/-- The glued rows and bridges have matching jets of order `< h`, bounded by `Cp`, with a
`θ`-Hölder jet of order `h - 1`. -/
private lemma jetPieces_props {h : ℕ} (hh1 : 1 ≤ h) {θ Cp : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hCp1 : 1 ≤ Cp) {row : ℕ → ℕ → ℝ → ℝ} {H : ℕ → Polynomial ℝ}
    (hrd : ∀ ν m, m + 1 < h → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (row ν m) (row ν (m + 1) u) (Set.Icc 0 1) u)
    (hrb : ∀ ν, ∀ m < h, ∀ u ∈ Set.Icc (0 : ℝ) 1, |row ν m u| ≤ 1)
    (hrh : ∀ ν, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |row ν (h - 1) v - row ν (h - 1) u| ≤ 1 * |v - u| ^ θ)
    (hHint : ∀ ν, ∀ m < h, (Polynomial.derivative^[m] (H ν)).eval 0 = row ν m 1 ∧
      (Polynomial.derivative^[m] (H ν)).eval 1 = row (ν + 1) m 0)
    (hHbd : ∀ ν, ∀ k ≤ h, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(Polynomial.derivative^[k] (H ν)).eval u| ≤ Cp) :
    (∀ m < h, ∀ p, jetPieces row H p m 1 = jetPieces row H (p + 1) m 0) ∧
    (∀ m, m + 1 < h → ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (jetPieces row H p m)
      (jetPieces row H p (m + 1) u) (Set.Icc 0 1) u) ∧
    (∀ m < h, ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, |jetPieces row H p m u| ≤ Cp) ∧
    ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |jetPieces row H p (h - 1) u - jetPieces row H p (h - 1) v| ≤ Cp * |u - v| ^ θ := by
  have hJe := jetPieces_even row H
  have hJo := jetPieces_odd row H
  have hpar : ∀ p : ℕ, ∃ ν, p = 2 * ν ∨ p = 2 * ν + 1 := fun p ↦ ⟨p / 2, by omega⟩
  refine ⟨fun m hm p ↦ ?_, fun m hm p u hu ↦ ?_, fun m hm p u hu ↦ ?_, fun p u hu v hv ↦ ?_⟩ <;>
    obtain ⟨ν, rfl | rfl⟩ := hpar p
  · rw [hJe, hJo]
    exact (hHint ν m hm).1.symm
  · rw [hJo, show 2 * ν + 1 + 1 = 2 * (ν + 1) by ring, hJe]
    exact (hHint ν m hm).2
  · rw [hJe, hJe]
    exact hrd ν m hm u hu
  · rw [hJo, hJo, Function.iterate_succ_apply']
    exact (Polynomial.hasDerivAt _ u).hasDerivWithinAt
  · rw [hJe]
    exact (hrb ν m hm u hu).trans hCp1
  · rw [hJo]
    exact hHbd ν m hm.le u hu
  · rw [hJe]
    exact (hrh ν v hv u hu).trans (mul_le_mul_of_nonneg_right hCp1 (by positivity))
  · rw [hJo]
    exact poly_holder hh1 (by linarith) hθ0 hθ1 (fun z hz ↦ hHbd ν h le_rfl z hz) hu hv

/-- The `h`-th differences of the samples `G(i / K)` of the glued function `G = glue J 0`. -/
private lemma glue_fwdDiff_top {J : ℕ → ℕ → ℝ → ℝ} {h K : ℕ} {Cp θ : ℝ} (hh1 : 1 ≤ h)
    (hK : 1 ≤ K) (hθ0 : 0 < θ) (hm : ∀ p, J p (h - 1) 1 = J (p + 1) (h - 1) 0)
    (hG1 : ∀ m, m + 1 < h → ∀ x, 0 ≤ x →
      HasDerivWithinAt (glue J m) (glue J (m + 1) x) (Set.Ici 0) x)
    (hholJ : ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |J p (h - 1) u - J p (h - 1) v| ≤ Cp * |u - v| ^ θ) (i : ℕ) :
    |(shiftDiff (1 / (K : ℝ)))^[h] (glue J 0) ((i : ℝ) / K)| ≤
      2 * Cp * (K : ℝ) ^ (-((h : ℝ) - 1 + θ)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hδ : (0 : ℝ) ≤ 1 / K := by positivity
  have hδ1 : (1 : ℝ) / K ≤ 1 := (div_le_one hKr).mpr (by exact_mod_cast hK)
  have hx0 : (0 : ℝ) ≤ (i : ℝ) / K := by positivity
  have hpowK : ∀ n : ℕ, ((1 : ℝ) / K) ^ n = (K : ℝ) ^ (-(n : ℝ)) := fun n ↦ by
    rw [Real.rpow_neg hKr.le, Real.rpow_natCast, one_div, inv_pow]
  have hsplit : (shiftDiff (1 / (K : ℝ)))^[h] (glue J 0) =
      (shiftDiff (1 / (K : ℝ)))^[h - 1] (shiftDiff (1 / (K : ℝ)) (glue J 0)) := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hh1]
  have hmod : ∀ x, 0 ≤ x →
      |shiftDiff (1 / (K : ℝ)) (glue J (h - 1)) x| ≤ 2 * Cp * (1 / (K : ℝ)) ^ θ := by
    intro x hx
    have := glue_holder J (h - 1) hm Cp θ hθ0.le hholJ hx
      (y := x + 1 / K) (by linarith) (by linarith)
    rwa [add_sub_cancel_left] at this
  have := abs_shiftDiff_iter_le hδ (h - 1) (2 * Cp * (1 / (K : ℝ)) ^ θ)
    (fun m ↦ shiftDiff (1 / (K : ℝ)) (glue J m))
    (fun m hm x hx ↦ shiftDiff_hasDerivWithinAt hδ (fun z hz ↦ hG1 m (by omega) z hz) hx)
    hmod _ hx0
  rw [hsplit]
  refine this.trans (le_of_eq ?_)
  have e2 : ((1 : ℝ) / K) ^ θ = (K : ℝ) ^ (-θ) := by
    rw [Real.rpow_neg hKr.le, one_div, Real.inv_rpow hKr.le]
  have e3 : (K : ℝ) ^ (-((h : ℝ) - 1 + θ)) =
      (K : ℝ) ^ (-((h - 1 : ℕ) : ℝ)) * (K : ℝ) ^ (-θ) := by
    rw [← Real.rpow_add hKr, Nat.cast_sub hh1, Nat.cast_one]
    congr 1
    ring
  rw [hpowK, e2, e3]
  ring

/-- Difference bounds for the samples `G(i / K)` of a glued function `G = glue J 0` whose
pieces have matching jets of order `< h`, bounded by `Cp`, and a `θ`-Hölder jet of order
`h - 1`. -/
private lemma glue_fwdDiff_le {J : ℕ → ℕ → ℝ → ℝ} {h K : ℕ} {Cp θ : ℝ} (hh1 : 1 ≤ h)
    (hK : 1 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hCp1 : 1 ≤ Cp)
    (hmatch : ∀ m < h, ∀ p, J p m 1 = J (p + 1) m 0)
    (hderJ : ∀ m, m + 1 < h → ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (J p m) (J p (m + 1) u) (Set.Icc 0 1) u)
    (hbdJ : ∀ m < h, ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, |J p m u| ≤ Cp)
    (hholJ : ∀ p, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |J p (h - 1) u - J p (h - 1) v| ≤ Cp * |u - v| ^ θ) (ℓ : ℕ) (hℓ : ℓ ≤ h) (i : ℕ) :
    |fwdDiffIter ℓ (fun i : ℕ ↦ glue J 0 ((i : ℝ) / K)) i| ≤
      2 * Cp * (K : ℝ) ^ (-(min (ℓ : ℝ) ((h : ℝ) - 1 + θ))) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hδ : (0 : ℝ) ≤ 1 / K := by positivity
  have hx0 : (0 : ℝ) ≤ (i : ℝ) / K := by positivity
  have hpowK : ∀ n : ℕ, ((1 : ℝ) / K) ^ n = (K : ℝ) ^ (-(n : ℝ)) := fun n ↦ by
    rw [Real.rpow_neg hKr.le, Real.rpow_natCast, one_div, inv_pow]
  have hG1 : ∀ m, m + 1 < h → ∀ x, 0 ≤ x →
      HasDerivWithinAt (glue J m) (glue J (m + 1) x) (Set.Ici 0) x :=
    fun m hm x hx ↦ glue_hasDerivWithinAt J m (hmatch m (by omega)) (hmatch (m + 1) hm)
      (hderJ m hm) hx
  have hG2 : ∀ m < h, ∀ x, 0 ≤ x → |glue J m x| ≤ Cp :=
    fun m hm x hx ↦ glue_bound J m Cp (hbdJ m hm) hx
  rw [fwdDiffIter_eq_shiftDiff]
  rcases lt_or_eq_of_le hℓ with hlt | heq
  · -- `ℓ < h`: `|Δ^ℓ y_i| ≤ K^{-ℓ} ‖G^{(ℓ)}‖_∞`.
      have := abs_shiftDiff_iter_le hδ ℓ Cp (glue J) (fun m hm x hx ↦ hG1 m (by omega) x hx)
        (fun x hx ↦ hG2 ℓ hlt x hx) _ hx0
      have hℓh : (ℓ : ℝ) + 1 ≤ h := by exact_mod_cast hlt
      rw [min_eq_left (by linarith), ← hpowK]
      nlinarith [pow_nonneg hδ ℓ]
  · -- `ℓ = h`: leave the last difference unexpanded and use the Hölder modulus of `G^{(h-1)}`.
    subst heq
    rw [min_eq_right (by linarith)]
    exact glue_fwdDiff_top hh1 hK hθ0 (hmatch _ (by omega)) hG1 hholJ i

/-- The samples of the glued function at the flattened grid points are the values
`∂^α f(β / K)`. -/
private lemma glue_flatIndex {D' K : ℕ} (hK : 1 ≤ K) {f : (Fin (D' + 1) → ℝ) → ℝ}
    {α : Fin (D' + 1) → ℕ} {J : ℕ → ℕ → ℝ → ℝ}
    (hJe : ∀ ν, J (2 * ν) 0 = rowJet f α (digs K D' ν) 0) (β : Fin (D' + 1) → Fin K) :
    glue J 0 (((flatIndex K β : ℕ) : ℝ) / K) =
      multiIndexPartial α f (unitCube (D' + 1)) (gridPoint β) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set β' : Fin D' → Fin K := fun j ↦ β j.succ with hβ'
  set ν : ℕ := ∑ j : Fin D', (β' j : ℕ) * K ^ (j : ℕ) with hν
  have hflat : flatIndex K β = (2 * ν) * K + β 0 := by
    simp only [flatIndex, Fin.sum_univ_succ, Fin.val_zero, ite_true, one_mul, Fin.val_succ,
      Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, hν, hβ']
    rw [Finset.mul_sum, Finset.sum_mul, add_comm]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  have hdigν : digs K D' ν = fun j ↦ ((β j.succ : ℕ) : ℝ) / K := by
    funext j
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv β') j
    rw [Equiv.symm_apply_apply, finFunctionFinEquiv_apply, ← hν] at this
    simp only [digs, ← this, hβ']
  -- `κ(β)/K = 2ν + β₁/K`, so `y_{κ(β)} = F_ν(β₁/K)`.
  have hx : ((flatIndex K β : ℕ) : ℝ) / K = ((2 * ν : ℕ) : ℝ) + ((β 0 : ℕ) : ℝ) / K := by
    rw [hflat]
    push_cast
    field_simp
  rw [hx, glue_natCast_add J 0 (2 * ν) (by positivity)
    ((div_lt_one hKr).mpr (by exact_mod_cast (β 0).isLt)), hJe]
  rw [rowJet_eq, hdigν, Pi.single_zero, add_zero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [gridPoint]
  · simp [gridPoint]

/-- Proposition 4.4 (smooth flattening of Taylor arrays). For `f ∈ 𝓗₁^s([0,1]^D)`, a
multi-index `α` with `r = ‖α‖₁ < s`, `h = ⌈s⌉ - r`, and `M = 2K^D - K + 1`, there is a
sequence `y₀, …, y_{M-1}` with `y_{κ(β)} = ∂^α f(β/K)` and
`|Δ^ℓ yᵢ| ≲ K^{-min {ℓ, s - r}}` for `ℓ = 0, …, h` and `0 ≤ i ≤ M - 1 - ℓ`.

As in the paper, the implicit constant `C` depends only on `s`. -/
theorem smoothFlattening (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, ∀ D : ℕ, 1 ≤ D → ∀ (K : ℕ), 1 ≤ K → ∀ α : Fin D → ℕ, (multiIndexOrder α : ℝ) < s →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
        ∃ y : ℕ → ℝ,
          (∀ β : Fin D → Fin K,
            y (flatIndex K β) = multiIndexPartial α f (unitCube D) (gridPoint β)) ∧
          ∀ ℓ, ℓ ≤ ⌈s⌉₊ - multiIndexOrder α → ∀ i, i + ℓ ≤ 2 * K ^ D - K →
            |fwdDiffIter ℓ y i| ≤
              C * (K : ℝ) ^ (-(min (ℓ : ℝ) (s - multiIndexOrder α))) := by
  set N := ⌈s⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  -- Hermite constants for all possible `h ≤ N`; `Cp` bounds the jets of rows and bridges.
  choose cH hcH0 hcH using hermite_exists
  obtain ⟨Cp, hCp1, hcHCp⟩ := exists_common_bound cH hcH0 N
  refine ⟨2 * Cp, ?_⟩
  intro D hD K hK α hα f hf
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  set r := multiIndexOrder α with hr
  have hrN : r < N := Nat.lt_ceil.mpr hα
  set h := N - r with hh
  have hh1 : 1 ≤ h := by omega
  set θ : ℝ := s - ((N - 1 : ℕ) : ℝ) with hθ
  obtain ⟨hθ0, hθ1⟩ := ceil_theta hs
  have ht : (h : ℝ) - 1 + θ = s - r := by
    rw [hθ, hh, Nat.cast_sub hrN.le, Nat.cast_sub hN1]
    ring
  -- Row `ν` is `F_ν(u) = ∂^α f(u, β̃(ν)/K)`, where `β̃(ν)` are the base-`K` digits of `ν`.
  set row : ℕ → ℕ → ℝ → ℝ := fun ν ↦ rowJet f α (digs K D' ν) with hrow
  have hRP := fun ν ↦ row_props s α hα f hf (digs K D' ν) (digs_mem hK D' ν)
  -- Bridge `ν` is the Hermite polynomial `H_ν` with `H_ν^{(m)}(0) = F_ν^{(m)}(1)` and
  -- `H_ν^{(m)}(1) = F_{ν+1}^{(m)}(0)` for `m < h`.
  choose H _ hHint hHbd using fun ν ↦ hcH h (fun m ↦ row ν m 1) (fun m ↦ row (ν + 1) m 0)
    (fun m hm ↦ (hRP ν).bound m hm 1 ⟨zero_le_one, le_rfl⟩)
    (fun m hm ↦ (hRP (ν + 1)).bound m hm 0 ⟨le_rfl, zero_le_one⟩)
  -- Rows on the even unit intervals, bridges on the odd ones, glued to `G = glue J 0`.
  obtain ⟨hmatch, hderJ, hbdJ, hholJ⟩ := jetPieces_props hh1 hθ0 hθ1 hCp1
    (fun ν ↦ (hRP ν).deriv) (fun ν ↦ (hRP ν).bound) (fun ν ↦ (hRP ν).holder) hHint
    (fun ν k hk u hu ↦ (hHbd ν k hk u hu).trans (hcHCp h (Nat.sub_le _ _)))
  refine ⟨fun i ↦ glue (jetPieces row H) 0 ((i : ℝ) / K), fun β ↦ ?_, fun ℓ hℓ i _ ↦ ?_⟩
  · exact glue_flatIndex hK (fun ν ↦ by rw [jetPieces_even]) β
  · rw [← ht]
    exact glue_fwdDiff_le hh1 hK hθ0 hθ1 hCp1 hmatch hderJ hbdJ hholJ ℓ hℓ i

end Papers.arxiv_2610_22693
