module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix C (`lem:pairing-enumeration`, `thm:cauchy-coeff`,
`lem:polynomial-representation`).
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Pairing Combinatorics, Iterated Cauchy Formula, and Fixed-Density Weights

Formalization of Appendix C of Chen--Wang--Zhang (arXiv:2610.40510v2):
1. **Theorem C.3 (`thm:cauchy-coeff`)**: `iterated_cauchy_coeff_formula`.
2. **Lemma C.2 (`lem:pairing-enumeration`, Eq. 44)**: exact compatible-pairing and spin--pairing
   enumeration (`card_compatiblePairings_mul`, `card_profile_pairs_mul`,
   `expected_profile_assignments_eq`), conditional uniformity
   (`cond_configPairingMeasure_profile_eq_uniformOn`), exact falling-factorial edge-inclusion
   probability (`cond_edge_inclusion_prob_exact`), and the uniform asymptotic bound
   (`pairing_enumeration_and_edge_prob`).
3. **Lemma C.4 (`lem:polynomial-representation`)**: `polynomial_representation_fixed_density`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Iterated Cauchy Coefficient Formula (Theorem C.3) -/

section IteratedCauchy

private lemma integral_Icc_exp_I_mul_int (m : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  · simp only [hm, ↓reduceIte]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)),
      show Complex.I * (m : ℂ) * (Real.pi : ℂ) =
        Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- **Theorem C.3 (`thm:cauchy-coeff`)**: Iterated Cauchy coefficient formula for a multivariate
complex polynomial `F : MvPolynomial (Fin k) ℂ`, multi-index `α : Fin k → ℕ`, and nonzero radii
`u : Fin k → ℂ`. -/
theorem iterated_cauchy_coeff_formula {k : ℕ}
    (F : MvPolynomial (Fin k) ℂ) (α : Fin k → ℕ) (u : Fin k → ℂ)
    (hu : ∀ i, u i ≠ 0) :
    F.coeff (Finsupp.equivFunOnFinite.symm α) =
      (∏ i, (u i) ^ (α i))⁻¹ * (2 * Real.pi : ℂ) ^ (-(k : ℤ)) *
        ∫ θ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi),
          MvPolynomial.eval (fun i ↦ u i * Complex.exp (Complex.I * θ i)) F *
            Complex.exp (-Complex.I * ∑ i, (α i : ℂ) * θ i) := by
  let B : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi)
  let α₀ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  let E (d : Fin k →₀ ℕ) (i : Fin k) (t : ℝ) : ℂ :=
    Complex.exp (Complex.I * (((d i : ℤ) - (α i : ℤ) : ℤ) : ℂ) * (t : ℂ))
  have hfun : (fun θ : Fin k → ℝ ↦
      MvPolynomial.eval (fun i ↦ u i * Complex.exp (Complex.I * θ i)) F *
        Complex.exp (-Complex.I * ∑ i, (α i : ℂ) * θ i)) =
      fun θ ↦ ∑ d ∈ F.support, F.coeff d * (∏ i, u i ^ d i) * ∏ i, E d i (θ i) := by
    funext θ; conv_lhs => rw [F.as_sum]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), mul_assoc]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, mul_assoc, Finset.mul_sum, Complex.exp_sum,
      ← Finset.prod_mul_distrib, ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring)
  have hprod (d : Fin k →₀ ℕ) :
      ∫ θ in B, ∏ i, E d i (θ i) = if d = α₀ then (2 * Real.pi : ℂ) ^ k else 0 := by
    change ∫ θ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi), _ = _
    rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k ↦ volume) from rfl,
      Measure.restrict_pi_pi, MeasureTheory.integral_fintype_prod_eq_prod (E d),
      show (∏ i, ∫ t in Set.Icc (-Real.pi) Real.pi, E d i t) =
          ∏ i, if d i = α i then (2 * Real.pi : ℂ) else 0 from
        Finset.prod_congr rfl fun i _ ↦ by
          rw [integral_Icc_exp_I_mul_int]
          simp [show ((d i : ℤ) - (α i : ℤ) = 0) ↔ d i = α i by omega]]
    by_cases hda : d = α₀
    · subst hda; simp [α₀]
    · simp only [hda, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, d i ≠ α i := by
        by_contra hall; push Not at hall; exact hda (Finsupp.ext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  change F.coeff α₀ = (∏ i, (u i) ^ (α i))⁻¹ * (2 * Real.pi : ℂ) ^ (-(k : ℤ)) * ∫ θ in B, _
  rw [hfun, MeasureTheory.integral_finsetSum _ (fun d _ ↦
    (by fun_prop : Continuous fun θ : Fin k → ℝ ↦
      F.coeff d * (∏ i, u i ^ d i) * ∏ i, E d i (θ i)).continuousOn.integrableOn_compact
      (show IsCompact B from isCompact_univ_pi fun _ ↦ isCompact_Icc))]
  simp_rw [MeasureTheory.integral_const_mul, hprod, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', show (if α₀ ∈ F.support then F.coeff α₀ * (∏ i, u i ^ α₀ i) *
      (2 * Real.pi : ℂ) ^ k else 0) = F.coeff α₀ * (∏ i, u i ^ α i) * (2 * Real.pi : ℂ) ^ k by
      split_ifs with hmem
      · simp [α₀]
      · simp [MvPolynomial.notMem_support_iff.mp hmem], zpow_neg, zpow_natCast]
  field_simp [Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hu i),
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

end IteratedCauchy

/-! ### 2. Combinatorial Primitives -/

section CombinatorialPrimitives

private lemma prod_fact_ne_zero {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (s : Finset ι) (f : ι → ℕ) : (∏ i ∈ s, ((f i)! : 𝕜)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma prod_df_ne_zero {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (s : Finset ι) (f : ι → ℕ) : (∏ i ∈ s, ((f i)‼ : 𝕜)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _))

private lemma card_compl_filter_add {H : Type*} [Fintype H] [DecidableEq H]
    (S : Finset H) (p : H → Prop) [DecidablePred p] :
    #(Finset.univ.filter fun h : {h : H // h ∉ S} ↦ p h.1) + #(S.filter p) =
      #(Finset.univ.filter p) := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_subtype Sᶜ (fun _ ↦ by simp) (fun h ↦ if p h then 1 else 0),
    add_comm, Finset.sum_add_sum_compl]

private lemma prod_comp_eq_prod_pow {α M : Type*} [Fintype α] [CommMonoid M] {m : ℕ}
    (f : α → Fin m) (g : Fin m → M) :
    (∏ x : α, g (f x)) = ∏ i : Fin m, (g i) ^ #(Finset.univ.filter fun x : α ↦ f x = i) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

private lemma card_halfEdge_even {n d : ℕ} (hS : Even (d * n)) :
    Fintype.card (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)) = 2 * (d * n / 2) := by
  rw [SimpleGraph.card_halfEdge]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n d]
  obtain ⟨k, hk⟩ := hS; omega

private lemma card_pairingFinset_halfEdge {n d : ℕ} (hS : Even (d * n)) :
    #(SimpleGraph.pairingFinset (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))) = (d * n - 1)‼ := by
  simpa [show 2 * (d * n / 2) = d * n by obtain ⟨k, hk⟩ := hS; omega] using
    SimpleGraph.card_pairingFinset (card_halfEdge_even hS)

private lemma card_fun_with_fiber_counts {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (s : Fin m → ℕ) (hs : ∑ a : Fin m, s a = Fintype.card α) :
    #((Finset.univ : Finset (α → Fin m)).filter
        fun f ↦ ∀ a : Fin m, #(Finset.univ.filter fun x : α ↦ f x = a) = s a) *
        (∏ a : Fin m, (s a)!) =
      (Fintype.card α)! := by
  let T := Σ a : Fin m, Fin (s a)
  let Fset := (Finset.univ : Finset (α → Fin m)).filter
    fun f ↦ ∀ a : Fin m, #(Finset.univ.filter fun x : α ↦ f x = a) = s a
  let mkF (ψ : α ≃ T) (f : α → Fin m) (hψ : ∀ x, (ψ x).1 = f x) (a : Fin m) :
      {x : α // f x = a} ≃ Fin (s a) :=
    { toFun := fun ⟨x, hx⟩ ↦ Fin.cast (congrArg s ((hψ x).trans hx)) (ψ x).2
      invFun := fun j ↦ ⟨ψ.symm ⟨a, j⟩, by simp [← hψ (ψ.symm ⟨a, j⟩)]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| ψ.injective <| by
        rw [ψ.apply_symm_apply]; have hax : a = (ψ x).1 := ((hψ x).trans hx).symm
        exact Sigma.ext hax ((Fin.heq_ext_iff (congrArg s hax)).mpr rfl)
      right_inv := fun j ↦ Fin.ext <| by
        change (ψ (ψ.symm ⟨a, j⟩)).2.val = j.val; rw [ψ.apply_symm_apply] }
  have hmaps : ∀ ψ ∈ (Finset.univ : Finset (α ≃ T)), (fun x ↦ (ψ x).1) ∈ Fset := fun ψ _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ by
      rw [← Fintype.card_subtype, Fintype.card_congr (mkF ψ _ (fun _ ↦ rfl) a), Fintype.card_fin]⟩
  have hfiber : ∀ f ∈ Fset,
      #((Finset.univ : Finset (α ≃ T)).filter fun ψ ↦ (fun x ↦ (ψ x).1) = f) =
        ∏ a : Fin m, (s a)! := fun f hf ↦ by
    let e : {ψ : α ≃ T // (fun x ↦ (ψ x).1) = f} ≃
        ∀ a : Fin m, {x : α // f x = a} ≃ Fin (s a) :=
      { toFun := fun ⟨ψ, hψ⟩ a ↦ mkF ψ f (congrFun hψ) a
        invFun := fun χ ↦ ⟨(Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight χ), rfl⟩
        left_inv := fun ⟨ψ, hψ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
          have h1 : f x = (ψ x).1 := (congrFun hψ x).symm
          exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg s h1)).mpr rfl)
        right_inv := fun χ ↦ funext fun a ↦ Equiv.ext fun ⟨x, hx⟩ ↦ by cases hx; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hsub : Fintype.card {x : α // f x = a} = s a :=
      (Fintype.card_subtype _).trans ((Finset.mem_filter.mp hf).2 a)
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hsub.trans (Fintype.card_fin _).symm)), hsub]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivOfCardEq
    (by simp [T, Fintype.card_sigma, hs] : Fintype.card α = Fintype.card T))] at hsum
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

end CombinatorialPrimitives

/-! ### 3. Empirical Profiles and Exact Pairing Enumeration (Lemma C.2, Part 1) -/

section PairingEnumeration

/-- Empirical vertex spin counts `n_a(σ) = |σ⁻¹(a)|` of a spin assignment `σ : Fin n → Fin m`. -/
@[expose] def vertexSpinCount {n m : ℕ} (σ : Fin n → Fin m) (a : Fin m) : ℕ :=
  #(Finset.univ.filter fun v : Fin n ↦ σ v = a)

/-- Oriented edge-type counts `E_{a,b}(c, ℳ) = |{h ∈ H : c h = a ∧ c (ℳ h) = b}|` of a pairing `ℳ`
on a finite half-edge type `H` equipped with a spin map `c : H → Fin m`. -/
@[expose] def halfEdgeEdgeCount {H : Type*} [Fintype H] {m : ℕ}
    (c : H → Fin m) (ℳ : Equiv.Perm H) (a b : Fin m) : ℕ :=
  #(Finset.univ.filter fun h : H ↦ c h = a ∧ c (ℳ h) = b)

/-- Empirical spin profile `(n_a, E_{a,b})` of a spin assignment `σ : Fin n → Fin m` and a pairing
`ℳ` on the `d`-regular half-edge space `SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)`. -/
@[expose] def spinProfile {n d m : ℕ} (σ : Fin n → Fin m)
    (ℳ : Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))) :
    (Fin m → ℕ) × (Fin m → Fin m → ℕ) :=
  (vertexSpinCount σ, halfEdgeEdgeCount (fun h ↦ σ h.1) ℳ)

/-- Feasibility predicate for an integer profile `(vCount, edgeCount)` in the `d`-regular
configuration model on `Fin n` with spin space `Fin m`: vertex counts sum to `n`, the edge-count
matrix is symmetric with row sums `d * vCount a`, and every diagonal entry `edgeCount a a` is
even. -/
@[expose] def IsFeasibleProfile (n d m : ℕ) (vCount : Fin m → ℕ)
    (edgeCount : Fin m → Fin m → ℕ) : Prop :=
  (∑ a : Fin m, vCount a = n) ∧
    (∀ a b : Fin m, edgeCount a b = edgeCount b a) ∧
    (∀ a : Fin m, ∑ b : Fin m, edgeCount a b = d * vCount a) ∧
    (∀ a : Fin m, Even (edgeCount a a))

/-- The finite set of pairings on `SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)` compatible with a
fixed spin assignment `σ : Fin n → Fin m` and oriented edge-count matrix `E`. -/
@[expose] def compatiblePairings {n m : ℕ} (d : ℕ) (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ) :
    Finset (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))) :=
  (SimpleGraph.pairingFinset (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))).filter
    fun ℳ ↦ halfEdgeEdgeCount (fun h ↦ σ h.1) ℳ = E

/-- The set of strictly upper-triangular index pairs `{(a, b) ∈ Fin m × Fin m : a < b}`. -/
@[expose] def strictUpperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2

private lemma factorial_eq_doubleFactorial_mul_pred {k : ℕ} (hk : Even k) :
    k ! = k‼ * (k - 1)‼ := by
  obtain ⟨t, rfl⟩ := hk
  cases t with
  | zero => simp
  | succ t =>
    rw [show t + 1 + (t + 1) = (2 * t + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial]; simp

private lemma prod_symm_split {m : ℕ} (f : Fin m → Fin m → ℕ) (hf : ∀ a b, f a b = f b a) :
    (∏ a : Fin m, ∏ b : Fin m, f a b) =
      (∏ p ∈ strictUpperPairs m, f p.1 p.2) * (∏ p ∈ strictUpperPairs m, f p.1 p.2) *
        ∏ a : Fin m, f a a := by
  rw [← Fintype.prod_prod_type',
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
    ← Finset.prod_filter_mul_prod_filter_not _ (fun p : Fin m × Fin m ↦ p.1 < p.2),
    show ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).filter fun p ↦ p.1 < p.2) =
        strictUpperPairs m by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, strictUpperPairs]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩,
    show ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).filter fun p ↦ ¬ p.1 < p.2) =
        (strictUpperPairs m).image Prod.swap by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        strictUpperPairs, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨hne, hnl⟩ ↦ ⟨b, a, by omega, rfl, rfl⟩,
        by rintro ⟨x, y, hxy, rfl, rfl⟩; omega⟩,
    Finset.prod_image (fun _ _ _ _ h ↦ Prod.swap_injective h),
    show (∏ p ∈ strictUpperPairs m, f (Prod.swap p).1 (Prod.swap p).2) =
        ∏ p ∈ strictUpperPairs m, f p.1 p.2 from
      Finset.prod_congr rfl fun p _ ↦ hf p.2 p.1,
    show (Finset.univ.filter fun p : Fin m × Fin m ↦ ¬ p.1 ≠ p.2) =
        Finset.univ.image (fun a : Fin m ↦ (a, a)) by ext ⟨a, b⟩; simp [eq_comm],
    Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]

/-- General exact pairing count on any finite half-edge type `H` with spin coloring `c : H → Fin m`
and feasible oriented edge-count matrix `E`. -/
private lemma card_pairingFinset_filter_edgeCount_mul {H : Type*} [Fintype H] [DecidableEq H]
    {m : ℕ} (c : H → Fin m) (E : Fin m → Fin m → ℕ)
    (hE_symm : ∀ a b, E a b = E b a)
    (hE_row : ∀ a, ∑ b : Fin m, E a b = #(Finset.univ.filter fun h : H ↦ c h = a))
    (hE_even : ∀ a, Even (E a a)) :
    #((SimpleGraph.pairingFinset H).filter fun ℳ ↦ halfEdgeEdgeCount c ℳ = E) *
        ((∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a)‼) =
      ∏ a : Fin m, (#(Finset.univ.filter fun h : H ↦ c h = a))! := by
  classical
  let Compat := (SimpleGraph.pairingFinset H).filter fun ℳ ↦ halfEdgeEdgeCount c ℳ = E
  let ValidP := (Finset.univ : Finset (H → Fin m)).filter fun g ↦
    ∀ a b : Fin m, #(Finset.univ.filter fun h : H ↦ c h = a ∧ g h = b) = E a b
  have hmaps : ∀ ℳ ∈ Compat, (fun h ↦ c (ℳ h)) ∈ ValidP := fun ℳ hℳ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b ↦
      congrFun (congrFun (Finset.mem_filter.mp hℳ).2 a) b⟩
  have hfiber : ∀ g ∈ ValidP,
      #(Compat.filter fun ℳ ↦ (fun h ↦ c (ℳ h)) = g) =
        (∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a - 1)‼ := fun g hg ↦ by
    have hg' := (Finset.mem_filter.mp hg).2
    let Hab (a b : Fin m) := {h : H // c h = a ∧ g h = b}
    have hcard_Hab (a b : Fin m) : Fintype.card (Hab a b) = E a b :=
      (Fintype.card_subtype _).trans (hg' a b)
    let Fib := {ℳ : Equiv.Perm H // SimpleGraph.IsPairing ℳ ∧ ∀ h, c (ℳ h) = g h}
    let Off := ∀ p : {p : Fin m × Fin m // p.1 < p.2}, Hab p.1.1 p.1.2 ≃ Hab p.1.2 p.1.1
    let Diag := ∀ a : Fin m, {τ : Equiv.Perm (Hab a a) // SimpleGraph.IsPairing τ}
    have hcard_fib : #(Compat.filter fun ℳ ↦ (fun h ↦ c (ℳ h)) = g) = Fintype.card Fib := by
      rw [Fintype.card_subtype]; congr 1; ext ℳ
      simp only [Compat, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_pairingFinset]
      refine ⟨fun ⟨⟨hP, _⟩, hfun⟩ ↦ ⟨hP, congrFun hfun⟩,
        fun ⟨hP, hfun⟩ ↦ ⟨⟨hP, funext fun a ↦ funext fun b ↦ ?_⟩, funext hfun⟩⟩
      change #(Finset.univ.filter fun h : H ↦ c h = a ∧ c (ℳ h) = b) = E a b
      simp_rw [hfun]; exact hg' a b
    let eH : H ≃ Σ p : Fin m × Fin m, Hab p.1 p.2 :=
      ⟨fun h ↦ ⟨(c h, g h), ⟨h, rfl, rfl⟩⟩, fun x ↦ x.2.1, fun _ ↦ rfl,
       fun ⟨⟨_, _⟩, ⟨_, rfl, rfl⟩⟩ ↦ rfl⟩
    let ψ (f : Off) (d : Diag) (a b : Fin m) : Hab a b ≃ Hab b a :=
      if hlt : a < b then f ⟨(a, b), hlt⟩
      else if hgt : b < a then (f ⟨(b, a), hgt⟩).symm
      else (by obtain rfl : a = b := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt); exact (d a).1)
    have hψ_lt (f : Off) (d : Diag) {a b : Fin m} (hlt : a < b) :
        ψ f d a b = f ⟨(a, b), hlt⟩ := by simp [ψ, hlt]
    have hψ_gt (f : Off) (d : Diag) {a b : Fin m} (hgt : b < a) :
        ψ f d a b = (f ⟨(b, a), hgt⟩).symm := by simp [ψ, not_lt.mpr (le_of_lt hgt), hgt]
    have hψ_eq (f : Off) (d : Diag) (a : Fin m) : ψ f d a a = (d a).1 := by simp [ψ]
    let σP (f : Off) (d : Diag) : Equiv.Perm (Σ p : Fin m × Fin m, Hab p.1 p.2) :=
      Equiv.sigmaCongr (Equiv.prodComm (Fin m) (Fin m)) fun ⟨a, b⟩ ↦ ψ f d a b
    let mkPerm (f : Off) (d : Diag) : Equiv.Perm H := eH.symm.permCongr (σP f d)
    have hmk (f : Off) (d : Diag) {a b : Fin m} (x : Hab a b) :
        mkPerm f d x.1 = (ψ f d a b x).1 := by
      change eH.symm (σP f d (eH (eH.symm ⟨(a, b), x⟩))) = _; rw [eH.apply_symm_apply]; rfl
    let rPair (ℳ : Equiv.Perm H) (hP : SimpleGraph.IsPairing ℳ) (hfun : ∀ h, c (ℳ h) = g h)
        (a b : Fin m) : Hab a b ≃ Hab b a :=
      let fn (a b : Fin m) : Hab a b → Hab b a := fun ⟨h, h1, h2⟩ ↦
        ⟨ℳ h, (hfun h).trans h2, by rw [← hfun (ℳ h), hP.apply_apply]; exact h1⟩
      ⟨fn a b, fn b a, fun _ ↦ Subtype.ext (hP.apply_apply _),
        fun _ ↦ Subtype.ext (hP.apply_apply _)⟩
    let toF (ℳ : Equiv.Perm H) (hP : SimpleGraph.IsPairing ℳ) (hfun : ∀ h, c (ℳ h) = g h) : Off :=
      fun ⟨⟨a, b⟩, _⟩ ↦ rPair ℳ hP hfun a b
    let toD (ℳ : Equiv.Perm H) (hP : SimpleGraph.IsPairing ℳ) (hfun : ∀ h, c (ℳ h) = g h) : Diag :=
      fun a ↦ ⟨rPair ℳ hP hfun a a, ⟨fun _ ↦ Subtype.ext (hP.apply_apply _),
        fun ⟨h, _, _⟩ hx ↦ hP.apply_ne h (congrArg Subtype.val hx)⟩⟩
    let eFib : Fib ≃ Off × Diag :=
      { toFun := fun ⟨ℳ, hP, hfun⟩ ↦ (toF ℳ hP hfun, toD ℳ hP hfun)
        invFun := fun ⟨f, d⟩ ↦ ⟨mkPerm f d,
          (SimpleGraph.isPairing_permCongr_iff eH.symm _).mpr ⟨fun ⟨⟨a, b⟩, x⟩ ↦ by
            change (⟨(a, b), ψ f d b a (ψ f d a b x)⟩ : Σ p : Fin m × Fin m, Hab p.1 p.2) = _
            congr 1; rcases lt_trichotomy a b with hlt | rfl | hgt
            · rw [hψ_lt _ _ hlt, hψ_gt _ _ hlt]; exact (f ⟨(a, b), hlt⟩).symm_apply_apply x
            · rw [hψ_eq]; exact (d a).2.apply_apply x
            · rw [hψ_gt _ _ hgt, hψ_lt _ _ hgt]; exact (f ⟨(b, a), hgt⟩).apply_symm_apply x,
            fun ⟨⟨a, b⟩, x⟩ heq ↦ by
              have hab : b = a := congrArg (fun z ↦ z.1.1) heq; subst hab
              have hx : ψ f d b b x = x := eq_of_heq (Sigma.mk.inj heq).2
              rw [hψ_eq] at hx; exact (d b).2.apply_ne x hx⟩,
          fun h ↦ by rw [hmk f d (⟨h, rfl, rfl⟩ : Hab (c h) (g h))]; exact (ψ f d _ _ _).2.1⟩
        left_inv := fun ⟨ℳ, hP, hfun⟩ ↦ Subtype.ext <| Equiv.ext fun h ↦ by
          have hall (a b : Fin m) (x : Hab a b) :
              (ψ (toF ℳ hP hfun) (toD ℳ hP hfun) a b x).1 = ℳ x.1 := by
            rcases lt_trichotomy a b with hlt | rfl | hgt <;>
              [rw [hψ_lt _ _ hlt]; rw [hψ_eq]; rw [hψ_gt _ _ hgt]] <;> rfl
          rw [hmk _ _ (⟨h, rfl, rfl⟩ : Hab (c h) (g h))]; exact hall (c h) (g h) ⟨h, rfl, rfl⟩
        right_inv := fun ⟨f, d⟩ ↦ Prod.ext
          (funext fun ⟨⟨a, b⟩, hab⟩ ↦ Equiv.ext fun x ↦ Subtype.ext <| by
            change mkPerm f d x.1 = _; rw [hmk, hψ_lt _ _ hab])
          (funext fun a ↦ Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext <| by
            change mkPerm f d x.1 = _; rw [hmk, hψ_eq]) }
    rw [hcard_fib, Fintype.card_congr eFib, Fintype.card_prod]; congr 1
    · rw [Fintype.card_pi]
      refine Finset.prod_bij (fun p _ ↦ p.1)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ ↦ by rw [Fintype.card_equiv (Fintype.equivOfCardEq
          (by rw [hcard_Hab, hcard_Hab, hE_symm])), hcard_Hab])
    · rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Fintype.card_subtype]; change #(SimpleGraph.pairingFinset (Hab a a)) = (E a a - 1)‼
      obtain ⟨k, hk⟩ := hE_even a; simpa [show 2 * k = E a a by omega] using
        SimpleGraph.card_pairingFinset (by rw [hcard_Hab]; omega : Fintype.card (Hab a a) = 2 * k)
  have hcard_validP : #ValidP * (∏ a : Fin m, ∏ b : Fin m, (E a b)!) =
      ∏ a : Fin m, (#(Finset.univ.filter fun h : H ↦ c h = a))! := by
    let eV : {g : H → Fin m //
        ∀ a b : Fin m, #(Finset.univ.filter fun h : H ↦ c h = a ∧ g h = b) = E a b} ≃
        ∀ a : Fin m, {f : {h : H // c h = a} → Fin m //
          ∀ b : Fin m, #(Finset.univ.filter fun x : {h : H // c h = a} ↦ f x = b) = E a b} :=
      { toFun := fun ⟨g, hg⟩ a ↦ ⟨fun x ↦ g x.1, fun b ↦ (Finset.card_bij (fun x _ ↦ x.1)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun h hh ↦ let ⟨h1, h2⟩ := (Finset.mem_filter.mp hh).2
            ⟨⟨h, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)).trans (hg a b)⟩
        invFun := fun f ↦ ⟨fun h ↦ (f (c h)).1 ⟨h, rfl⟩, fun a b ↦ (Finset.card_bij
          (fun h hh ↦ (⟨h, (Finset.mem_filter.mp hh).2.1⟩ : {h : H // c h = a}))
          (fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hh).2; cases h1; exact h2⟩)
          (fun _ _ _ _ he ↦ congrArg Subtype.val he)
          (fun ⟨h, h1⟩ hx ↦ ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by
            cases h1; exact (Finset.mem_filter.mp hx).2⟩, rfl⟩)).trans ((f a).2 b)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext <| funext fun ⟨_, hh⟩ ↦ by cases hh; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eV, Fintype.card_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ by
      rw [Fintype.card_subtype]
      simpa [Fintype.card_subtype] using card_fun_with_fiber_counts (α := {h : H // c h = a}) (E a)
        (by rw [Fintype.card_subtype, hE_row a])
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, mul_assoc, ← (show (∏ a : Fin m, ∏ b : Fin m, (E a b)!) =
      ((∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a - 1)‼) *
        ((∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a)‼) by
      rw [prod_symm_split (fun a b ↦ (E a b)!) (fun a b ↦ by rw [hE_symm a b]),
        show (∏ a : Fin m, (E a a)!) = (∏ a : Fin m, (E a a - 1)‼) * ∏ a : Fin m, (E a a)‼ by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun a _ ↦ by
            rw [factorial_eq_doubleFactorial_mul_pred (hE_even a), mul_comm]]; ring), hcard_validP]

private lemma card_halfEdge_spin {n d m : ℕ} (σ : Fin n → Fin m) (a : Fin m) :
    #(Finset.univ.filter fun h : SimpleGraph.HalfEdge (fun _ : Fin n ↦ d) ↦ σ h.1 = a) =
      d * vertexSpinCount σ a := by
  let heq : {h : SimpleGraph.HalfEdge (fun _ : Fin n ↦ d) // σ h.1 = a} ≃
      {v : Fin n // σ v = a} × Fin d :=
    ⟨fun ⟨⟨v, j⟩, hv⟩ ↦ (⟨v, hv⟩, j), fun ⟨⟨v, hv⟩, j⟩ ↦ ⟨⟨v, j⟩, hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_prod, Fintype.card_subtype,
    Fintype.card_fin, mul_comm]; rfl

/-- Exact integer enumeration of compatible pairings for a fixed spin assignment `σ` with feasible
edge-count matrix `E`:
`#(compatiblePairings d σ E) * (∏_{a < b} E_{a,b}!) * (∏_a E_{a,a}!!) = ∏_a (d * n_a)!`. -/
theorem card_compatiblePairings_mul {n m : ℕ} (d : ℕ) (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ)
    (hfeas : IsFeasibleProfile n d m (vertexSpinCount σ) E) :
    #(compatiblePairings d σ E) *
        ((∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a)‼) =
      ∏ a : Fin m, (d * vertexSpinCount σ a)! := by
  simpa only [compatiblePairings, card_halfEdge_spin] using
    card_pairingFinset_filter_edgeCount_mul (fun h : SimpleGraph.HalfEdge (fun _ : Fin n ↦ d) ↦
      σ h.1) E hfeas.2.1 (fun a ↦ (hfeas.2.2.1 a).trans (card_halfEdge_spin σ a).symm) hfeas.2.2.2

/-- Exact real-valued cardinality of `compatiblePairings d σ E` for a fixed spin assignment `σ`. -/
theorem card_compatiblePairings_real {n m : ℕ} (d : ℕ) (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ)
    (hfeas : IsFeasibleProfile n d m (vertexSpinCount σ) E) :
    (#(compatiblePairings d σ E) : ℝ) =
      (∏ a : Fin m, ((d * vertexSpinCount σ a)! : ℝ)) /
        ((∏ p ∈ strictUpperPairs m, ((E p.1 p.2)! : ℝ)) * ∏ a : Fin m, ((E a a)‼ : ℝ)) :=
  eq_div_of_mul_eq (mul_ne_zero (prod_fact_ne_zero (strictUpperPairs m) fun p ↦ E p.1 p.2)
    (prod_df_ne_zero Finset.univ fun a ↦ E a a))
    (by exact_mod_cast card_compatiblePairings_mul d σ E hfeas)

/-- Exact integer count of spin assignments `σ : Fin n → Fin m` realizing vertex counts `vCount`. -/
theorem card_spinAssignments_mul {n m : ℕ} (vCount : Fin m → ℕ) (hv : ∑ a : Fin m, vCount a = n) :
    #((Finset.univ : Finset (Fin n → Fin m)).filter fun σ ↦ vertexSpinCount σ = vCount) *
        (∏ a : Fin m, (vCount a)!) = n ! := by
  simpa [show (Finset.univ.filter fun σ : Fin n → Fin m ↦ vertexSpinCount σ = vCount) =
    Finset.univ.filter fun σ : Fin n → Fin m ↦
      ∀ a : Fin m, #(Finset.univ.filter fun v : Fin n ↦ σ v = a) = vCount a by
    ext σ; simp [vertexSpinCount, funext_iff]] using
    card_fun_with_fiber_counts (α := Fin n) vCount (by simpa using hv)

/-- Exact integer enumeration of spin--pairing pairs `(σ, ℳ)` realizing a feasible profile
`(vCount, E)`. -/
theorem card_profile_pairs_mul {n m : ℕ} (d : ℕ) (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ)
    (hfeas : IsFeasibleProfile n d m vCount E) :
    #(((Finset.univ : Finset (Fin n → Fin m)) ×ˢ
        SimpleGraph.pairingFinset (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))).filter
          fun p ↦ spinProfile p.1 p.2 = (vCount, E)) *
        ((∏ a : Fin m, (vCount a)!) *
          ((∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a)‼)) =
      n ! * ∏ a : Fin m, (d * vCount a)! := by
  let S_σ := (Finset.univ : Finset (Fin n → Fin m)).filter fun σ ↦ vertexSpinCount σ = vCount
  let P_all := SimpleGraph.pairingFinset (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))
  have hterm : ∀ σ ∈ S_σ, #(compatiblePairings d σ E) *
        ((∏ a : Fin m, (vCount a)!) *
          ((∏ p ∈ strictUpperPairs m, (E p.1 p.2)!) * ∏ a : Fin m, (E a a)‼)) =
      (∏ a : Fin m, (vCount a)!) * ∏ a : Fin m, (d * vCount a)! := fun σ hσ ↦ by
    have hσ' : vertexSpinCount σ = vCount := (Finset.mem_filter.mp hσ).2
    have hc := card_compatiblePairings_mul d σ E (hσ'.symm ▸ hfeas)
    rw [hσ'] at hc; rw [mul_left_comm, hc]
  rw [show #(((Finset.univ : Finset (Fin n → Fin m)) ×ˢ P_all).filter
        fun p ↦ spinProfile p.1 p.2 = (vCount, E)) = ∑ σ ∈ S_σ, #(compatiblePairings d σ E) by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : vertexSpinCount σ = vCount
      · simp only [hσ, ↓reduceIte, compatiblePairings, spinProfile, Prod.mk.injEq, true_and]
        rw [Finset.card_filter]
      · simp [hσ, spinProfile],
    Finset.sum_mul, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← mul_assoc,
    card_spinAssignments_mul vCount hfeas.1]

/-- **Lemma C.2, Part 1 (`lem:pairing-enumeration`, Eq. 44)**: under the `d`-regular configuration
model `SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d)` with `Even (d * n)`, the expected
number of spin assignments realizing a feasible profile `(vCount, E)` equals
`n! * (∏_a (d * n_a)!) / ((d * n - 1)!! * (∏_a n_a!) * (∏_{a < b} E_{a,b}!) * (∏_a E_{a,a}!!))`.
-/
theorem expected_profile_assignments_eq {n d m : ℕ}
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (hS : Even (d * n)) (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ)
    (hfeas : IsFeasibleProfile n d m vCount E) :
    ∫ ℳ, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ ℳ = (vCount, E)) : ℝ)
        ∂(SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d)) =
      ((n ! : ℝ) * ∏ a : Fin m, ((d * vCount a)! : ℝ)) /
        ((((d * n - 1)‼ : ℝ) * ∏ a : Fin m, ((vCount a)! : ℝ)) *
          ((∏ p ∈ strictUpperPairs m, ((E p.1 p.2)! : ℝ)) * ∏ a : Fin m, ((E a a)‼ : ℝ))) := by
  let P_all := SimpleGraph.pairingFinset (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))
  rw [SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul,
    card_pairingFinset_halfEdge hS, ← Nat.cast_sum,
    show ∑ ℳ ∈ P_all,
          #(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ ℳ = (vCount, E)) =
        #(((Finset.univ : Finset (Fin n → Fin m)) ×ˢ P_all).filter
          fun p ↦ spinProfile p.1 p.2 = (vCount, E)) by
      rw [Finset.card_filter, Finset.sum_product_right]; simp_rw [Finset.card_filter],
    ← (by exact_mod_cast card_profile_pairs_mul d vCount E hfeas :
      (#(((Finset.univ : Finset (Fin n → Fin m)) ×ˢ P_all).filter
          fun p ↦ spinProfile p.1 p.2 = (vCount, E)) : ℝ) *
        ((∏ a : Fin m, ((vCount a)! : ℝ)) *
          ((∏ p ∈ strictUpperPairs m, ((E p.1 p.2)! : ℝ)) * ∏ a : Fin m, ((E a a)‼ : ℝ))) =
        (n ! : ℝ) * ∏ a : Fin m, ((d * vCount a)! : ℝ))]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos (d * n - 1))),
    prod_fact_ne_zero (𝕜 := ℝ) Finset.univ vCount,
    prod_fact_ne_zero (𝕜 := ℝ) (strictUpperPairs m) fun p ↦ E p.1 p.2,
    prod_df_ne_zero (𝕜 := ℝ) Finset.univ fun a ↦ E a a]

end PairingEnumeration

/-! ### 4. Conditional Edge-Inclusion Probability (Lemma C.2, Part 2) -/

section ConditionalEdgeInclusion

/-- Number of prescribed pairs of unordered spin type `{x, y}` (`x ≠ y`). -/
@[expose] def pairSpinOffCount {e m : ℕ} (a b : Fin e → Fin m) (x y : Fin m) : ℕ :=
  #(Finset.univ.filter fun r : Fin e ↦ (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))

/-- Number of prescribed monochromatic pairs of spin type `(x, x)`. -/
@[expose] def pairSpinDiagCount {e m : ℕ} (a b : Fin e → Fin m) (x : Fin m) : ℕ :=
  #(Finset.univ.filter fun r : Fin e ↦ a r = x ∧ b r = x)

/-- Total number of prescribed half-edge endpoints of spin `x`. -/
@[expose] def pairSpinEndpointCount {e m : ℕ} (a b : Fin e → Fin m) (x : Fin m) : ℕ :=
  #(Finset.univ.filter fun s : Fin e ⊕ Fin e ↦ Sum.elim a b s = x)

/-- Conditional on a spin assignment `σ` and oriented edge-count matrix `E`, the configuration
model pairing measure is uniform on `compatiblePairings d σ E`. -/
theorem cond_configPairingMeasure_profile_eq_uniformOn {n d m : ℕ}
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ) :
    ProbabilityTheory.cond (SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d))
        {ℳ | halfEdgeEdgeCount (fun h ↦ σ h.1) ℳ = E} =
      ProbabilityTheory.uniformOn (compatiblePairings d σ E : Set _) := by
  rw [SimpleGraph.configPairingMeasure_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.uniformOn, ProbabilityTheory.cond_cond_eq_cond_inter'
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
      (Measure.count_apply_lt_top.mpr (Set.toFinite _)).ne]
  congr 1; ext ℳ; simp [compatiblePairings]

private lemma factorial_div_sub_eq_prod_desc {M k : ℕ} (hk : k ≤ M) :
    (M ! : ℝ) / ((M - k)! : ℝ) = ∏ j ∈ Finset.range k, ((M : ℝ) - (j : ℝ)) := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    have hfac : (M - k)! = (M - k) * (M - (k + 1))! := by
      have h : M - k = (M - (k + 1)) + 1 := by omega
      conv_lhs => rw [h, Nat.factorial_succ, ← h]
    rw [Finset.prod_range_succ, ← ih (by omega), ← Nat.cast_sub (by omega : k ≤ M),
      show ((M - k)! : ℝ) = ((M - k : ℕ) : ℝ) * ((M - (k + 1))! : ℝ) by exact_mod_cast hfac]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - (k + 1))),
      Nat.cast_ne_zero.mpr (by omega : M - k ≠ 0)]

private lemma doubleFactorial_div_sub_eq_prod_desc {M k : ℕ} (hk : 2 * k ≤ M) :
    (M‼ : ℝ) / ((M - 2 * k)‼ : ℝ) = ∏ j ∈ Finset.range k, ((M : ℝ) - 2 * (j : ℝ)) := by
  induction k with
  | zero => simp [Nat.ne_of_gt (Nat.doubleFactorial_pos _)]
  | succ k ih =>
    have hdf : (M - 2 * k)‼ = (M - 2 * k) * (M - 2 * (k + 1))‼ := by
      have h : M - 2 * k = (M - 2 * (k + 1)) + 2 := by omega
      conv_lhs => rw [h, Nat.doubleFactorial_add_two, ← h]
    rw [Finset.prod_range_succ, ← ih (by omega),
      show (M : ℝ) - 2 * (k : ℝ) = ((M - 2 * k : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 * k ≤ M)]; push_cast; rfl,
      show ((M - 2 * k)‼ : ℝ) = ((M - 2 * k : ℕ) : ℝ) * ((M - 2 * (k + 1))‼ : ℝ) by
        exact_mod_cast hdf]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos (M - 2 * (k + 1)))),
      Nat.cast_ne_zero.mpr (by omega : M - 2 * k ≠ 0)]

private lemma pairSpinEndpointCount_eq_sum {e m : ℕ} (a b : Fin e → Fin m) (x : Fin m) :
    pairSpinEndpointCount a b x =
      (∑ y ∈ Finset.univ.erase x, pairSpinOffCount a b x y) + 2 * pairSpinDiagCount a b x := by
  simp only [pairSpinEndpointCount, pairSpinOffCount, pairSpinDiagCount, Finset.card_filter,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases ha : a r = x <;> by_cases hb : b r = x <;> simp [ha, hb, Finset.sum_ite_eq]

private lemma pairSpinOffCount_symm {e m : ℕ} (a b : Fin e → Fin m) (x y : Fin m) :
    pairSpinOffCount a b x y = pairSpinOffCount a b y x := by
  unfold pairSpinOffCount; congr 1; ext r; simp [or_comm]

private lemma prod_symm_eq_grouped {e m : ℕ} {M : Type*} [CommMonoid M] (a b : Fin e → Fin m)
    (Q : Fin m → Fin m → M) (hQ : ∀ x y, Q x y = Q y x) :
    (∏ r : Fin e, Q (a r) (b r)) =
      (∏ p ∈ strictUpperPairs m, (Q p.1 p.2) ^ pairSpinOffCount a b p.1 p.2) *
      (∏ x : Fin m, (Q x x) ^ pairSpinDiagCount a b x) := by
  classical
  let u (r : Fin e) : Fin m × Fin m := if a r ≤ b r then (a r, b r) else (b r, a r)
  let U := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≤ p.2
  rw [← Finset.prod_fiberwise_of_maps_to (g := u) (t := U) fun r _ ↦ by
        simp only [U, u, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> [exact h; exact le_of_lt (lt_of_not_ge h)],
    ← Finset.prod_filter_mul_prod_filter_not U (fun p : Fin m × Fin m ↦ p.1 < p.2)]
  congr 1
  · rw [show U.filter (fun p ↦ p.1 < p.2) = strictUpperPairs m by
      ext ⟨x, y⟩; simp only [U, strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_of_lt h, h⟩⟩]
    refine Finset.prod_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
    have hlt : x < y := (Finset.mem_filter.mp hxy).2
    rw [show (Finset.univ.filter fun r : Fin e ↦ u r = (x, y)) =
          Finset.univ.filter fun r : Fin e ↦ (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
        split_ifs with h <;> simp only [Prod.mk.injEq]
        · exact ⟨Or.inl, fun h1 ↦ h1.elim id fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ h) (not_le_of_gt hlt)⟩
        · exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, fun h1 ↦ h1.elim
            (fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ le_of_lt hlt) h) fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩,
      pairSpinOffCount, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr ↦ by
      rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, hQ]]
  · rw [show U.filter (fun p ↦ ¬ p.1 < p.2) = Finset.univ.image (fun x : Fin m ↦ (x, x)) by
          ext ⟨x, y⟩; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x, rfl, le_antisymm h1 (not_lt.mp h2)⟩,
            by rintro ⟨z, rfl, rfl⟩; simp⟩,
        Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [show (Finset.univ.filter fun r : Fin e ↦ u r = (x, x)) =
          Finset.univ.filter fun r : Fin e ↦ a r = x ∧ b r = x by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
        split_ifs <;> simp [and_comm],
      pairSpinDiagCount, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr ↦ by
      rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2⟩; rw [h1, h2]

private lemma sum_pairSpinCounts {e m : ℕ} (a b : Fin e → Fin m) :
    (∑ p ∈ strictUpperPairs m, pairSpinOffCount a b p.1 p.2) +
      (∑ x : Fin m, pairSpinDiagCount a b x) = e := by
  simpa using (congrArg Multiplicative.toAdd
    (prod_symm_eq_grouped a b (fun _ _ ↦ Multiplicative.ofAdd (1 : ℕ)) fun _ _ ↦ rfl)).symm

private lemma prod_endpoints_eq_grouped {e m : ℕ} (a b : Fin e → Fin m) (ρ : Fin m → ℝ) :
    (∏ r : Fin e, ρ (a r) * ρ (b r)) = ∏ x : Fin m, (ρ x) ^ pairSpinEndpointCount a b x := by
  rw [show (∏ r : Fin e, ρ (a r) * ρ (b r)) = ∏ s : Fin e ⊕ Fin e, ρ (Sum.elim a b s) by
    rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]; rfl]
  exact prod_comp_eq_prod_pow (Sum.elim a b) ρ

/-- **Lemma C.2, Part 2 (exact ratio formula)**: conditional on a spin assignment `σ` and feasible
edge-count matrix `E`, the probability that a uniform compatible pairing contains `e` prescribed
disjoint half-edge pairs `(h₁ r, h₂ r)` of spin types `(a r, b r)` equals the exact
falling-factorial ratio
`(∏_{x < y} (E_{xy})_{e_{xy}} * ∏_x ∏_{j=0}^{e_{xx}-1} (E_{xx} - 2j)) / ∏_x (d n_x)_{k_x}`. -/
theorem cond_edge_inclusion_prob_exact {n d m e : ℕ}
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ)
    (hfeas : IsFeasibleProfile n d m (vertexSpinCount σ) E)
    (h₁ h₂ : Fin e → SimpleGraph.HalfEdge (fun _ : Fin n ↦ d))
    (hinj : Function.Injective (Sum.elim h₁ h₂)) :
    let a : Fin e → Fin m := fun r ↦ σ (h₁ r).1
    let b : Fin e → Fin m := fun r ↦ σ (h₂ r).1
    (ProbabilityTheory.cond (SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d))
        {ℳ | halfEdgeEdgeCount (fun h ↦ σ h.1) ℳ = E}).real
        {ℳ | ∀ r : Fin e, ℳ (h₁ r) = h₂ r} =
      ((∏ p ∈ strictUpperPairs m, ∏ j ∈ Finset.range (pairSpinOffCount a b p.1 p.2),
          ((E p.1 p.2 : ℝ) - (j : ℝ))) *
        (∏ x : Fin m, ∏ j ∈ Finset.range (pairSpinDiagCount a b x),
          ((E x x : ℝ) - 2 * (j : ℝ)))) /
        (∏ x : Fin m, ∏ j ∈ Finset.range (pairSpinEndpointCount a b x),
          (((d * vertexSpinCount σ x : ℕ) : ℝ) - (j : ℝ))) := by
  classical
  intro a b
  let H := SimpleGraph.HalfEdge (fun _ : Fin n ↦ d); let c : H → Fin m := fun h ↦ σ h.1
  let S : Finset H := Finset.univ.image (Sum.elim h₁ h₂); let U := strictUpperPairs m
  let ko := pairSpinOffCount a b; let kd := pairSpinDiagCount a b
  let kp := pairSpinEndpointCount a b; let Compat := compatiblePairings d σ E
  let CompatSub := Compat.filter fun ℳ ↦ ∀ r : Fin e, ℳ (h₁ r) = h₂ r
  rw [cond_configPairingMeasure_profile_eq_uniformOn, measureReal_def,
    show ({ℳ : Equiv.Perm H | ∀ r : Fin e, ℳ (h₁ r) = h₂ r} : Set _) =
      ((Finset.univ.filter fun ℳ : Equiv.Perm H ↦ ∀ r : Fin e, ℳ (h₁ r) = h₂ r) : Set _) by
      ext; simp,
    ProbabilityTheory.uniformOn_apply_finset,
    show Compat ∩ Finset.univ.filter (fun ℳ : Equiv.Perm H ↦ ∀ r : Fin e, ℳ (h₁ r) = h₂ r) =
      CompatSub by ext; simp [CompatSub],
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  change (#CompatSub : ℝ) / (#Compat : ℝ) =
    ((∏ p ∈ U, ∏ j ∈ Finset.range (ko p.1 p.2), ((E p.1 p.2 : ℝ) - (j : ℝ))) *
      (∏ x : Fin m, ∏ j ∈ Finset.range (kd x), ((E x x : ℝ) - 2 * (j : ℝ)))) /
      (∏ x : Fin m, ∏ j ∈ Finset.range (kp x), (((d * vertexSpinCount σ x : ℕ) : ℝ) - (j : ℝ)))
  have hS_filter_img (P : H → Prop) [DecidablePred P] :
      #(S.filter P) = #(Finset.univ.filter fun s : Fin e ⊕ Fin e ↦ P (Sum.elim h₁ h₂ s)) := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have hS_spin (x : Fin m) : #(S.filter fun h : H ↦ c h = x) = kp x := by
    rw [hS_filter_img]; unfold kp pairSpinEndpointCount; congr 1
    ext s; rcases s with r | r <;> simp [a, b, c]
  have hk_le (x : Fin m) : kp x ≤ d * vertexSpinCount σ x := by
    rw [← hS_spin x, ← card_halfEdge_spin σ x]
    exact Finset.card_le_card fun _ hh ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
  have hS_contrib (ℳ : Equiv.Perm H) (hℳP : SimpleGraph.IsPairing ℳ) (hℳr : ∀ r, ℳ (h₁ r) = h₂ r)
      (x y : Fin m) : #(S.filter fun h : H ↦ c h = x ∧ c (ℳ h) = y) =
        if x = y then 2 * kd x else ko x y := by
    have hℳ2 : ∀ r, ℳ (h₂ r) = h₁ r := fun r ↦ by rw [← hℳr r, hℳP.apply_apply]
    rw [hS_filter_img, Finset.card_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hℳr, hℳ2, ← Finset.card_filter]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, two_mul, kd, pairSpinDiagCount, a, b, c]
      congr 2; ext r; simp [and_comm]
    · simp only [hxy, ↓reduceIte, ko, pairSpinOffCount, a, b, c]
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hxy (h1.1.symm.trans h2.2))]
      congr 1; ext r; simp [and_comm]
  by_cases hbound : (∀ p ∈ U, ko p.1 p.2 ≤ E p.1 p.2) ∧ (∀ x : Fin m, 2 * kd x ≤ E x x)
  · rcases hbound with ⟨hoff_le, hdiag_le⟩
    have hoff_le_all (x y : Fin m) (hne : x ≠ y) : ko x y ≤ E x y := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hoff_le (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · dsimp only [ko]; rw [pairSpinOffCount_symm, hfeas.2.1 x y]
        exact hoff_le (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    let E' (x y : Fin m) : ℕ := if x = y then E x x - 2 * kd x else E x y - ko x y
    let H' := {h : H // h ∉ S}; let c' : H' → Fin m := fun h ↦ c h.1
    have hcard_H'_spin (x : Fin m) :
        #(Finset.univ.filter fun h : H' ↦ c' h = x) = d * vertexSpinCount σ x - kp x := by
      have h := card_compl_filter_add S (fun h : H ↦ c h = x)
      change #(Finset.univ.filter fun h : H' ↦ c' h = x) + _ = _ at h
      rw [hS_spin x, card_halfEdge_spin σ x] at h; omega
    have hE'_symm (x y : Fin m) : E' x y = E' y x := by
      by_cases hxy : x = y
      · subst hxy; rfl
      · simp [E', hxy, Ne.symm hxy, hfeas.2.1 x y, ko, pairSpinOffCount_symm]
    have hE'_even (x : Fin m) : Even (E' x x) := by
      simp only [E', ↓reduceIte]; obtain ⟨k, hk⟩ := hfeas.2.2.2 x; have := hdiag_le x
      exact ⟨k - kd x, by omega⟩
    have hE'_row (x : Fin m) :
        ∑ y : Fin m, E' x y = #(Finset.univ.filter fun h : H' ↦ c' h = x) := by
      rw [hcard_H'_spin x, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hsum_er : (∑ y ∈ Finset.univ.erase x, E' x y) +
          (∑ y ∈ Finset.univ.erase x, ko x y) = ∑ y ∈ Finset.univ.erase x, E x y := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y hy ↦ by
          have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          simp only [E', hxy, ↓reduceIte]; exact Nat.sub_add_cancel (hoff_le_all x y hxy)
      have hE_sum : E x x + ∑ y ∈ Finset.univ.erase x, E x y = d * vertexSpinCount σ x := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ x), hfeas.2.2.1 x]
      have : kp x = (∑ y ∈ Finset.univ.erase x, ko x y) + 2 * kd x :=
        pairSpinEndpointCount_eq_sum a b x
      have := hdiag_le x
      rw [show E' x x = E x x - 2 * kd x by simp [E']]; omega
    let eS : Fin e ⊕ Fin e ≃ {h : H // h ∈ S} :=
      Equiv.ofBijective (fun s ↦ ⟨Sum.elim h₁ h₂ s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨s, rfl⟩⟩
    have heS_val : ∀ s, (eS s).1 = Sum.elim h₁ h₂ s := fun _ ↦ rfl
    let ρS : Equiv.Perm {h : H // h ∈ S} := eS.permCongr (Equiv.sumComm (Fin e) (Fin e))
    have hρS : SimpleGraph.IsPairing ρS := (SimpleGraph.isPairing_permCongr_iff eS _).mpr
      ⟨fun s ↦ by rcases s with r | r <;> rfl, fun s ↦ by rcases s with r | r <;> simp⟩
    have hρS_apply (s : Fin e ⊕ Fin e) : (ρS (eS s)).1 = Sum.elim h₂ h₁ s := by
      rcases s with r | r <;> simp [ρS, Equiv.permCongr_apply, heS_val]
    have hag_iff {ℳ : Equiv.Perm H} (hℳP : SimpleGraph.IsPairing ℳ) :
        (∀ x : {h : H // h ∈ S}, ℳ x.1 = (ρS x).1) ↔ ∀ r : Fin e, ℳ (h₁ r) = h₂ r :=
      ⟨fun hag r ↦ by simpa [heS_val, hρS_apply] using hag (eS (Sum.inl r)),
       fun hr ⟨_, hy⟩ ↦ by
         obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
         change ℳ (eS s).1 = (ρS (eS s)).1; rw [heS_val, hρS_apply]
         rcases s with r | r <;> [exact hr r; exact hℳP.apply_eq_iff.mp (hr r)]⟩
    have hcount_rel {ℳ : Equiv.Perm H} {ℳ' : Equiv.Perm H'} (hℳP : SimpleGraph.IsPairing ℳ)
        (hℳr : ∀ r, ℳ (h₁ r) = h₂ r) (happ : ∀ h : H', (ℳ' h).1 = ℳ h.1) (x y : Fin m) :
        halfEdgeEdgeCount c' ℳ' x y + (if x = y then 2 * kd x else ko x y) =
          halfEdgeEdgeCount c ℳ x y := by
      unfold halfEdgeEdgeCount
      rw [← hS_contrib ℳ hℳP hℳr x y, ← card_compl_filter_add S (fun h ↦ c h = x ∧ c (ℳ h) = y)]
      congr 2; ext h; simp [c', happ]
    have hCompatSub_card : #CompatSub =
        #((SimpleGraph.pairingFinset H').filter fun ℳ' ↦ halfEdgeEdgeCount c' ℳ' = E') := by
      have hbij := SimpleGraph.bijOn_restrictPairingOnCompl (S := S) hρS
      have hmem {ℳ : Equiv.Perm H} (hℳ : ℳ ∈ CompatSub) : SimpleGraph.IsPairing ℳ ∧
          (∀ x : {h : H // h ∈ S}, ℳ x.1 = (ρS x).1) ∧ halfEdgeEdgeCount c ℳ = E := by
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hℳ).1
        have hP := SimpleGraph.mem_pairingFinset.mp h1.1
        exact ⟨hP, (hag_iff hP).mpr (Finset.mem_filter.mp hℳ).2, h1.2⟩
      refine Finset.card_bij (fun ℳ _ ↦ SimpleGraph.restrictPairingOnCompl S ℳ)
        (fun ℳ hℳ ↦ by
          obtain ⟨hℳP, hag, hE⟩ := hmem hℳ
          have hpres (h : H) : ℳ h ∈ S ↔ h ∈ S :=
            ⟨fun hm ↦ by have h1 := hag ⟨ℳ h, hm⟩; rw [hℳP.apply_apply] at h1; exact h1 ▸ (ρS _).2,
             fun hh ↦ by rw [hag ⟨h, hh⟩]; exact (ρS _).2⟩
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_pairingFinset.mpr (hbij.mapsTo ⟨hℳP, hag⟩),
            funext fun x ↦ funext fun y ↦ ?_⟩
          have hrel := hcount_rel hℳP ((hag_iff hℳP).mp hag)
            (SimpleGraph.restrictPairingOnCompl_apply hpres) x y
          rw [congrFun (congrFun hE x) y] at hrel; dsimp only [E']
          split_ifs at hrel ⊢ with hxy <;> [subst hxy; skip] <;> omega)
        (fun _ h₁m _ h₂m heq ↦
          hbij.injOn ⟨(hmem h₁m).1, (hmem h₁m).2.1⟩ ⟨(hmem h₂m).1, (hmem h₂m).2.1⟩ heq)
        (fun ℳ' hℳ' ↦ by
          have hℳ'1 := Finset.mem_filter.mp hℳ'; let ℳ := SimpleGraph.extendPairing S ρS ℳ'
          have hℳP : SimpleGraph.IsPairing ℳ := (SimpleGraph.isPairing_extendPairing_iff ρS ℳ').mpr
            ⟨hρS, SimpleGraph.mem_pairingFinset.mp hℳ'1.1⟩
          have hℳr : ∀ r, ℳ (h₁ r) = h₂ r :=
            (hag_iff hℳP).mp fun x ↦ SimpleGraph.extendPairing_apply_of_mem ρS ℳ' x.2
          refine ⟨ℳ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_pairingFinset.mpr hℳP, funext fun x ↦ funext fun y ↦ ?_⟩, hℳr⟩,
            SimpleGraph.restrictPairingOnCompl_extendPairing S ρS ℳ'⟩
          have hrel := hcount_rel hℳP hℳr
            (fun h ↦ (SimpleGraph.extendPairing_apply_of_not_mem ρS ℳ' h.2).symm) x y
          rw [← hrel, congrFun (congrFun hℳ'1.2 x) y]; dsimp only [E']
          split_ifs with hxy <;> [subst hxy; skip] <;>
            exact Nat.sub_add_cancel (by first | exact hdiag_le x | exact hoff_le_all x y hxy))
    have hsub_mul := hCompatSub_card ▸
      card_pairingFinset_filter_edgeCount_mul c' E' hE'_symm hE'_row hE'_even
    simp_rw [hcard_H'_spin] at hsub_mul
    rw [show (∏ p ∈ U, (E' p.1 p.2)!) = ∏ p ∈ U, (E p.1 p.2 - ko p.1 p.2)! from
        Finset.prod_congr rfl fun p hp ↦ by simp [E', ne_of_lt (Finset.mem_filter.mp hp).2],
      show (∏ x : Fin m, (E' x x)‼) = ∏ x : Fin m, (E x x - 2 * kd x)‼ from
        Finset.prod_congr rfl fun x _ ↦ by simp [E']] at hsub_mul
    have hff {ι : Type} (s : Finset ι) (M k : ι → ℕ) (h : ∀ i ∈ s, k i ≤ M i) :
        (∏ i ∈ s, ∏ j ∈ Finset.range (k i), ((M i : ℝ) - (j : ℝ))) =
          (∏ i ∈ s, ((M i)! : ℝ)) / (∏ i ∈ s, (((M i - k i)! : ℕ) : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ (factorial_div_sub_eq_prod_desc (h i hi)).symm
    rw [show (#CompatSub : ℝ) = (∏ x : Fin m, (((d * vertexSpinCount σ x - kp x)! : ℕ) : ℝ)) /
          ((∏ p ∈ U, (((E p.1 p.2 - ko p.1 p.2)! : ℕ) : ℝ)) *
            (∏ x : Fin m, (((E x x - 2 * kd x)‼ : ℕ) : ℝ))) from
        eq_div_of_mul_eq (mul_ne_zero (prod_fact_ne_zero U fun p ↦ E p.1 p.2 - ko p.1 p.2)
          (prod_df_ne_zero Finset.univ fun x ↦ E x x - 2 * kd x)) (by exact_mod_cast hsub_mul),
      show (#Compat : ℝ) = _ from card_compatiblePairings_real d σ E hfeas,
      hff U (fun p ↦ E p.1 p.2) (fun p ↦ ko p.1 p.2) hoff_le,
      hff Finset.univ (fun x ↦ d * vertexSpinCount σ x) kp (fun x _ ↦ hk_le x),
      show (∏ x : Fin m, ∏ j ∈ Finset.range (kd x), ((E x x : ℝ) - 2 * (j : ℝ))) =
          (∏ x : Fin m, ((E x x)‼ : ℝ)) / (∏ x : Fin m, (((E x x - 2 * kd x)‼ : ℕ) : ℝ)) by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun x _ ↦
          (doubleFactorial_div_sub_eq_prod_desc (hdiag_le x)).symm]
    field_simp [prod_fact_ne_zero (𝕜 := ℝ) Finset.univ fun x ↦ d * vertexSpinCount σ x,
      prod_fact_ne_zero (𝕜 := ℝ) Finset.univ fun x ↦ d * vertexSpinCount σ x - kp x,
      prod_fact_ne_zero (𝕜 := ℝ) U fun p ↦ E p.1 p.2,
      prod_fact_ne_zero (𝕜 := ℝ) U fun p ↦ E p.1 p.2 - ko p.1 p.2,
      prod_df_ne_zero (𝕜 := ℝ) Finset.univ fun x ↦ E x x,
      prod_df_ne_zero (𝕜 := ℝ) Finset.univ fun x ↦ E x x - 2 * kd x]; rfl
  · have hempty : CompatSub = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ℳ hℳ ↦ by
      have hℳ1 := Finset.mem_filter.mp (Finset.mem_filter.mp hℳ).1
      have hℳP := SimpleGraph.mem_pairingFinset.mp hℳ1.1; have hℳr := (Finset.mem_filter.mp hℳ).2
      have hsub (x y : Fin m) : #(S.filter fun h : H ↦ c h = x ∧ c (ℳ h) = y) ≤ E x y := by
        rw [← congrFun (congrFun hℳ1.2 x) y]; exact Finset.card_le_card fun _ hh ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
      refine hbound ⟨fun p hp ↦ ?_, fun x ↦ ?_⟩
      · have h := hsub p.1 p.2; rw [hS_contrib ℳ hℳP hℳr] at h
        simpa [ne_of_lt (Finset.mem_filter.mp hp).2] using h
      · have h := hsub x x; rw [hS_contrib ℳ hℳP hℳr] at h; simpa using h
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div,
      show (∏ p ∈ U, ∏ j ∈ Finset.range (ko p.1 p.2), ((E p.1 p.2 : ℝ) - (j : ℝ))) *
          (∏ x : Fin m, ∏ j ∈ Finset.range (kd x), ((E x x : ℝ) - 2 * (j : ℝ))) = 0 by
        push Not at hbound
        by_cases hoff : ∀ p ∈ U, ko p.1 p.2 ≤ E p.1 p.2
        · obtain ⟨x, hx⟩ := hbound hoff; obtain ⟨t, ht⟩ := hfeas.2.2.2 x
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x)
            (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : t < kd x)) ?_))
          have : (E x x : ℝ) = 2 * (t : ℝ) := by exact_mod_cast (by omega : E x x = 2 * t)
          linarith
        · push Not at hoff; obtain ⟨p, hp, hlt⟩ := hoff
          exact mul_eq_zero_of_left (Finset.prod_eq_zero hp
            (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _))) _, zero_div]

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]; simpa using Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hf

private lemma abs_prod_sub_shift_le {ι : Type*} (s : Finset ι) (q r : ι → ℝ) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ δ) :
    |(∏ i ∈ s, (q i - r i)) - (∏ i ∈ s, q i)| ≤ (#s : ℝ) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hqa := hq a (Finset.mem_insert_self a s); have hra := hr a (Finset.mem_insert_self a s)
    have hq' := fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hr' := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
    let P1 := ∏ i ∈ s, (q i - r i); let P0 := ∏ i ∈ s, q i
    have hpf : |P1| ≤ 1 := abs_prod_le_one s _ fun i hi ↦
      abs_le.mpr ⟨by linarith [(hq' i hi).1, (hr' i hi).2],
        by linarith [(hq' i hi).2, (hr' i hi).1]⟩
    have hih : |P1 - P0| ≤ (#s : ℝ) * δ := ih hq' hr'
    have h1 : |q a| ≤ 1 := (abs_of_nonneg hqa.1).symm ▸ hqa.2
    have h2 : |r a| ≤ δ := (abs_of_nonneg hra.1).symm ▸ hra.2
    calc |(q a - r a) * P1 - q a * P0| = |-r a * P1 + q a * (P1 - P0)| := by ring_nf
      _ ≤ |r a| * |P1| + |q a| * |P1 - P0| := by
            simpa [abs_mul, abs_neg] using abs_add_le (-r a * P1) (q a * (P1 - P0))
      _ ≤ δ * 1 + 1 * ((#s : ℝ) * δ) := by gcongr; exact le_trans hra.1 hra.2
      _ = ((#s + 1 : ℕ) : ℝ) * δ := by push_cast; ring

private lemma prod_sigma_scale {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (v : ι → ℝ) (c L : ℝ) (hL : L ≠ 0) :
    (∏ p ∈ s, ∏ j ∈ Finset.range (k p), (L * v p - c * (j : ℝ))) =
      L ^ (#(s.sigma fun p ↦ Finset.range (k p))) *
        ∏ t ∈ s.sigma fun p ↦ Finset.range (k p), (v t.1 - c * (t.2 : ℝ) / L) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.prod_sigma]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
    rw [mul_sub, mul_div_cancel₀ _ hL]

/-- **Lemma C.2, Part 2 (`lem:pairing-enumeration`, uniform asymptotic bound)**: for fixed
`d ≥ 1`, `m`, `e ≥ 1`, and `c₀ > 0`, there exists a uniform constant `C ≥ 0` such that for every
`n ≥ 1`, spin assignment `σ : Fin n → Fin m`, feasible edge-count matrix `E`, and `e` disjoint
prescribed half-edge pairs `(h₁ r, h₂ r)` whose endpoint densities satisfy `ρ_{a_r}, ρ_{b_r} ≥ c₀`,
the conditional inclusion probability satisfies
`|P(∀ r, ℳ (h₁ r) = h₂ r | σ, E) - (dn)^(-e) ∏_r Q_{a_r b_r} / (ρ_{a_r} ρ_{b_r})| ≤
  (dn)^(-e) * (C / n)`. -/
theorem pairing_enumeration_and_edge_prob {d m e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ)
        [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
        [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
        (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ)
        (h₁ h₂ : Fin e → SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)),
        1 ≤ n →
        IsFeasibleProfile n d m (vertexSpinCount σ) E →
        Function.Injective (Sum.elim h₁ h₂) →
        (∀ r : Fin e,
          c₀ ≤ (vertexSpinCount σ (σ (h₁ r).1) : ℝ) / (n : ℝ) ∧
          c₀ ≤ (vertexSpinCount σ (σ (h₂ r).1) : ℝ) / (n : ℝ)) →
        |(ProbabilityTheory.cond (SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d))
            {ℳ | halfEdgeEdgeCount (fun h ↦ σ h.1) ℳ = E}).real
            {ℳ | ∀ r : Fin e, ℳ (h₁ r) = h₂ r} -
          (((d * n : ℕ) : ℝ) ^ e)⁻¹ *
            ∏ r : Fin e,
              ((E (σ (h₁ r).1) (σ (h₂ r).1) : ℝ) / ((d * n : ℕ) : ℝ)) /
                (((vertexSpinCount σ (σ (h₁ r).1) : ℝ) / (n : ℝ)) *
                  ((vertexSpinCount σ (σ (h₂ r).1) : ℝ) / (n : ℝ)))| ≤
          (((d * n : ℕ) : ℝ) ^ e)⁻¹ * (C / (n : ℝ)) := by
  let C₁ : ℝ := (4 * (e : ℝ) / c₀) * ((4 * (e : ℝ) / c₀) ^ e + (c₀ ^ (2 * e))⁻¹)
  let C₂ : ℝ := (2 * (e : ℝ) ^ 2) / ((c₀ / 2) ^ (2 * e)) +
    (4 * (e : ℝ) ^ 2) / ((c₀ / 2) ^ (2 * e) * c₀ ^ (2 * e))
  refine ⟨max C₁ C₂, le_trans (by positivity) (le_max_left C₁ C₂), ?_⟩
  intro n _ _ σ E h₁ h₂ hn hfeas hinj hc_lb
  let a : Fin e → Fin m := fun r ↦ σ (h₁ r).1; let b : Fin e → Fin m := fun r ↦ σ (h₂ r).1
  let ρ : Fin m → ℝ := fun x ↦ (vertexSpinCount σ x : ℝ) / (n : ℝ)
  let Q : Fin m → Fin m → ℝ := fun x y ↦ (E x y : ℝ) / ((d * n : ℕ) : ℝ)
  let L : ℝ := ((d * n : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdn_pos : (0 : ℝ) < L := by dsimp [L]; push_cast; positivity
  have hdn_ge_n : (n : ℝ) ≤ L := by
    dsimp [L]; push_cast; exact le_mul_of_one_le_left (le_of_lt hn_pos) (by exact_mod_cast hd)
  have hvc_le (x : Fin m) : vertexSpinCount σ x ≤ n := le_of_le_of_eq
    (Finset.single_le_sum (f := vertexSpinCount σ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x))
    hfeas.1
  have hρ_bounds (x : Fin m) : 0 ≤ ρ x ∧ ρ x ≤ 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hvc_le x)⟩
  have hQ_bounds (x y : Fin m) : 0 ≤ Q x y ∧ Q x y ≤ 1 :=
    ⟨by positivity, (div_le_one hdn_pos).mpr <| by
      have h1 : E x y ≤ d * vertexSpinCount σ x := le_of_le_of_eq
        (Finset.single_le_sum (f := E x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y))
        (hfeas.2.2.1 x)
      dsimp [L]; exact_mod_cast le_trans h1 (Nat.mul_le_mul_left d (hvc_le x))⟩
  let prob : ℝ := (ProbabilityTheory.cond (SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d))
      {ℳ | halfEdgeEdgeCount (fun h ↦ σ h.1) ℳ = E}).real {ℳ | ∀ r : Fin e, ℳ (h₁ r) = h₂ r}
  let lead : ℝ := ∏ r : Fin e, Q (a r) (b r) / (ρ (a r) * ρ (b r))
  have hLe_pos : (0 : ℝ) < L ^ e := pow_pos hdn_pos e
  change |prob - (L ^ e)⁻¹ * lead| ≤ (L ^ e)⁻¹ * (max C₁ C₂ / (n : ℝ))
  suffices hscaled : |L ^ e * prob - lead| ≤ max C₁ C₂ / (n : ℝ) by
    have hmul := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr (le_of_lt hLe_pos))
    conv_lhs at hmul => rw [← abs_of_pos (inv_pos.mpr hLe_pos)]
    rwa [← abs_mul, mul_sub, inv_mul_cancel_left₀ (ne_of_gt hLe_pos)] at hmul
  by_cases hsmall : L * c₀ ≤ 4 * (e : ℝ)
  · have hlead_nonneg : 0 ≤ lead := Finset.prod_nonneg fun _ _ ↦
      div_nonneg (hQ_bounds _ _).1 (mul_nonneg (hρ_bounds _).1 (hρ_bounds _).1)
    have hlead_le : lead ≤ (c₀ ^ (2 * e))⁻¹ := by
      calc lead ≤ ∏ _r : Fin e, (c₀ ^ 2)⁻¹ := Finset.prod_le_prod₀
            (fun _ _ ↦ div_nonneg (hQ_bounds _ _).1 (mul_nonneg (hρ_bounds _).1 (hρ_bounds _).1))
            fun r _ ↦ by
              simpa [one_div, sq] using div_le_div₀ zero_le_one (hQ_bounds _ _).2 (by positivity)
                (mul_le_mul (hc_lb r).1 (hc_lb r).2 (le_of_lt hc₀) (hρ_bounds _).1)
        _ = (c₀ ^ (2 * e))⁻¹ := by simp [← pow_mul]
    have hdn_le : L ≤ 4 * (e : ℝ) / c₀ := (le_div_iff₀ hc₀).mpr hsmall
    have hterm1 : L ^ e * prob ≤ (4 * (e : ℝ) / c₀) ^ e :=
      le_trans (mul_le_of_le_one_right (le_of_lt hLe_pos) MeasureTheory.measureReal_le_one)
        (pow_le_pow_left₀ (le_of_lt hdn_pos) hdn_le e)
    have hprob0 : 0 ≤ prob := MeasureTheory.measureReal_nonneg
    refine le_trans (abs_le.mpr ⟨by linarith [mul_nonneg (le_of_lt hLe_pos) hprob0], by linarith⟩ :
        |L ^ e * prob - lead| ≤ (4 * (e : ℝ) / c₀) ^ e + (c₀ ^ (2 * e))⁻¹)
      (le_trans ?_ (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (le_of_lt hn_pos)))
    rw [show C₁ / (n : ℝ) = ((4 * (e : ℝ) / c₀) / (n : ℝ)) *
      ((4 * (e : ℝ) / c₀) ^ e + (c₀ ^ (2 * e))⁻¹) by dsimp [C₁]; ring]
    exact le_mul_of_one_le_left (by positivity) ((one_le_div hn_pos).mpr (le_trans hdn_ge_n hdn_le))
  · push Not at hsmall
    have hdn_gt_4e : 4 * (e : ℝ) < L := lt_of_lt_of_le hsmall <| by
      simpa using mul_le_mul_of_nonneg_left (le_trans (hc_lb ⟨0, he⟩).1 (hρ_bounds _).2)
        (le_of_lt hdn_pos)
    let δ : ℝ := 2 * (e : ℝ) / L; have hδ1 : δ ≤ 1 := (div_le_one hdn_pos).mpr (by linarith)
    let T_off := (strictUpperPairs m).sigma fun p ↦ Finset.range (pairSpinOffCount a b p.1 p.2)
    let T_diag := Finset.univ.sigma fun x : Fin m ↦ Finset.range (pairSpinDiagCount a b x)
    let T_den := Finset.univ.sigma fun x : Fin m ↦ Finset.range (pairSpinEndpointCount a b x)
    have hcard_off_diag : #T_off + #T_diag = e := by
      simp only [T_off, T_diag, Finset.card_sigma, Finset.card_range]; exact sum_pairSpinCounts a b
    have hcard_den : #T_den = 2 * e := by
      simp only [T_den, Finset.card_sigma, Finset.card_range, pairSpinEndpointCount,
        Finset.card_filter]; rw [Finset.sum_comm]; simp [two_mul]
    let N1o := ∏ t ∈ T_off, (Q t.1.1 t.1.2 - (t.2 : ℝ) / L); let N0o := ∏ t ∈ T_off, Q t.1.1 t.1.2
    let N1d := ∏ t ∈ T_diag, (Q t.1 t.1 - 2 * (t.2 : ℝ) / L); let N0d := ∏ t ∈ T_diag, Q t.1 t.1
    let N1 := N1o * N1d; let N0 := N0o * N0d
    let D1 := ∏ t ∈ T_den, (ρ t.1 - (t.2 : ℝ) / L); let D0 := ∏ t ∈ T_den, ρ t.1
    have hN0_eq : N0 = ∏ r : Fin e, Q (a r) (b r) := by
      rw [prod_symm_eq_grouped a b Q fun x y ↦ by simp [Q, hfeas.2.1 x y]]
      simp [N0, N0o, N0d, T_off, T_diag, Finset.prod_sigma]
    have hD0_eq : D0 = ∏ r : Fin e, ρ (a r) * ρ (b r) := by
      rw [prod_endpoints_eq_grouped a b ρ]; simp [D0, T_den, Finset.prod_sigma]
    have hprob_div : L ^ e * prob = N1 / D1 := by
      have h1 := prod_sigma_scale (strictUpperPairs m) (fun p ↦ pairSpinOffCount a b p.1 p.2)
        (fun p ↦ Q p.1 p.2) 1 L (ne_of_gt hdn_pos)
      have h2 := prod_sigma_scale Finset.univ (pairSpinDiagCount a b) (fun x ↦ Q x x) 2 L
        (ne_of_gt hdn_pos)
      have h3 := prod_sigma_scale Finset.univ (pairSpinEndpointCount a b) ρ 1 L (ne_of_gt hdn_pos)
      have hLQ (x y : Fin m) : L * Q x y = (E x y : ℝ) := mul_div_cancel₀ _ (ne_of_gt hdn_pos)
      have hLρ (x : Fin m) : L * ρ x = ((d * vertexSpinCount σ x : ℕ) : ℝ) := by
        dsimp [L, ρ]; push_cast; field_simp [ne_of_gt hn_pos]
      simp only [hLQ, hLρ, one_mul] at h1 h2 h3
      rw [show prob = _ from cond_edge_inclusion_prob_exact σ E hfeas h₁ h₂ hinj,
        h1, h2, h3, hcard_den, two_mul, pow_add,
        show L ^ e * ((L ^ (#T_off) * N1o * (L ^ (#T_diag) * N1d)) / (L ^ e * L ^ e * D1)) =
            (L ^ e * L ^ (#T_off + #T_diag) * N1) / (L ^ e * L ^ e * D1) by
          dsimp only [N1]; rw [pow_add]; ring, hcard_off_diag]
      exact mul_div_mul_left _ _ (mul_ne_zero (ne_of_gt hLe_pos) (ne_of_gt hLe_pos))
    have hden_mem_lb : ∀ t ∈ T_den, c₀ ≤ ρ t.1 ∧ (t.2 : ℝ) ≤ 2 * (e : ℝ) := fun ⟨x, j⟩ ht ↦ by
      have hj : j < pairSpinEndpointCount a b x := Finset.mem_range.mp (Finset.mem_sigma.mp ht).2
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hj)
      have hkle : pairSpinEndpointCount a b x ≤ 2 * e :=
        le_trans (Finset.card_le_univ _) (by simp [two_mul])
      exact ⟨by rcases s with r | r <;> [exact (Finset.mem_filter.mp hs).2 ▸ (hc_lb r).1;
          exact (Finset.mem_filter.mp hs).2 ▸ (hc_lb r).2],
        by exact_mod_cast le_trans (le_of_lt hj) hkle⟩
    have hD0_lb : c₀ ^ (2 * e) ≤ D0 := by
      rw [← hcard_den, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ le_of_lt hc₀) fun t ht ↦ (hden_mem_lb t ht).1
    have hD1_lb : (c₀ / 2) ^ (2 * e) ≤ D1 := by
      rw [← hcard_den, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun t ht ↦ ?_
      have ⟨hρx, hj⟩ := hden_mem_lb t ht
      linarith [(div_le_iff₀ hdn_pos).mpr (by linarith : (t.2 : ℝ) ≤ c₀ / 2 * L)]
    have hD0_pos : 0 < D0 := lt_of_lt_of_le (by positivity) hD0_lb
    have hD1_pos : 0 < D1 := lt_of_lt_of_le (by positivity) hD1_lb
    have hD_diff : |D1 - D0| ≤ (4 * (e : ℝ) ^ 2) / L := by
      have h1 := abs_prod_sub_shift_le T_den (fun t ↦ ρ t.1) (fun t ↦ (t.2 : ℝ) / L)
        hδ1 (fun t _ ↦ hρ_bounds t.1) fun t ht ↦
          ⟨by positivity, div_le_div_of_nonneg_right (hden_mem_lb t ht).2 (le_of_lt hdn_pos)⟩
      rw [hcard_den] at h1; exact le_trans h1 (le_of_eq (by dsimp [δ]; push_cast; ring))
    have hN0_le : |N0| ≤ 1 := hN0_eq.symm ▸ abs_prod_le_one _ _ fun _ _ ↦
      (abs_of_nonneg (hQ_bounds _ _).1).symm ▸ (hQ_bounds _ _).2
    have hN_diff : |N1 - N0| ≤ (2 * (e : ℝ) ^ 2) / L := by
      let q := Sum.elim (fun t : (_ : Fin m × Fin m) × ℕ ↦ Q t.1.1 t.1.2)
        (fun t : (_ : Fin m) × ℕ ↦ Q t.1 t.1)
      let r := Sum.elim (fun t : (_ : Fin m × Fin m) × ℕ ↦ (t.2 : ℝ) / L)
        (fun t : (_ : Fin m) × ℕ ↦ 2 * (t.2 : ℝ) / L)
      have h1 := abs_prod_sub_shift_le (T_off.disjSum T_diag) q r hδ1
        (fun t _ ↦ by rcases t with x | y <;> exact hQ_bounds _ _) fun t ht ↦ by
          rcases t with x | y
          · have hle : x.2 ≤ e := le_trans (le_of_lt (Finset.mem_range.mp (Finset.mem_sigma.mp
              (show x ∈ T_off by simpa using Finset.mem_disjSum.mp ht)).2))
              (le_trans (Finset.card_le_univ _) (by simp))
            exact ⟨by dsimp [r]; positivity, div_le_div_of_nonneg_right
              (by exact_mod_cast (by omega : x.2 ≤ 2 * e)) (le_of_lt hdn_pos)⟩
          · have hle : y.2 ≤ e := le_trans (le_of_lt (Finset.mem_range.mp (Finset.mem_sigma.mp
              (show y ∈ T_diag by simpa using Finset.mem_disjSum.mp ht)).2))
              (le_trans (Finset.card_le_univ _) (by simp))
            exact ⟨by dsimp [r]; positivity, div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) zero_le_two) (le_of_lt hdn_pos)⟩
      simp only [Finset.prod_disjSum, Finset.card_disjSum, q, r, Sum.elim_inl, Sum.elim_inr,
        hcard_off_diag] at h1
      exact le_trans h1 (le_of_eq (by dsimp [δ]; ring))
    rw [hprob_div, show lead = N0 / D0 by rw [hN0_eq, hD0_eq, ← Finset.prod_div_distrib],
      show N1 / D1 - N0 / D0 = (N1 - N0) / D1 + N0 * (D0 - D1) / (D1 * D0) by
        field_simp [ne_of_gt hD1_pos, ne_of_gt hD0_pos]; ring]
    refine le_trans (show |(N1 - N0) / D1 + N0 * (D0 - D1) / (D1 * D0)| ≤ C₂ / L from by
      calc _ ≤ |N1 - N0| / D1 + (|N0| * |D1 - D0|) / (D1 * D0) := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_div, abs_div, abs_mul, abs_sub_comm D0 D1, abs_of_pos hD1_pos,
              abs_of_pos (mul_pos hD1_pos hD0_pos)]
        _ ≤ ((2 * (e : ℝ) ^ 2) / L) / ((c₀ / 2) ^ (2 * e)) +
              (1 * ((4 * (e : ℝ) ^ 2) / L)) / ((c₀ / 2) ^ (2 * e) * c₀ ^ (2 * e)) := by gcongr
        _ = C₂ / L := by dsimp [C₂]; ring)
      (le_trans (div_le_div_of_nonneg_left (by positivity) hn_pos hdn_ge_n)
        (div_le_div_of_nonneg_right (le_max_right C₁ C₂) (le_of_lt hn_pos)))

end ConditionalEdgeInclusion

/-! ### 5. Polynomial Representation of the Fixed-Density Weight (Lemma C.4) -/

section PolynomialRepresentation

/-- The finite set of unordered half-edge pairs `{h, ℳ h}` of a pairing `ℳ`. -/
@[expose] def pairingEdgeFinset {α : Type*} [Fintype α] [DecidableEq α]
    (ℳ : Equiv.Perm α) : Finset (Sym2 α) :=
  Finset.univ.image fun h : α ↦ s(h, ℳ h)

/-- The complex edge-interaction weight `∏_{e ∈ pairingEdgeFinset ℳ} M_{c(e₁), c(e₂)}` of a pairing
`ℳ` under a spin map `c : α → Fin m` and symmetric interaction kernel `M`. -/
@[expose] def pairingEdgeWeight {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (c : α → Fin m) (M : Fin m → Fin m → ℂ) (hM : ∀ i j, M i j = M j i)
    (ℳ : Equiv.Perm α) : ℂ :=
  ∏ e ∈ pairingEdgeFinset ℳ,
    Sym2.lift ⟨fun h₁ h₂ ↦ M (c h₁) (c h₂), fun h₁ h₂ ↦ hM (c h₁) (c h₂)⟩ e

/-- The fixed-density configuration-model weight `W_n(ρ, ζ)` for vertex spin counts `vCount`,
vertex weights `π`, and symmetric interaction kernel `M`. -/
@[expose] noncomputable def fixedDensityWeight {m : ℕ} (n d : ℕ)
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (vCount : Fin m → ℕ) (π : Fin m → ℂ)
    (M : Fin m → Fin m → ℂ) (hM : ∀ i j, M i j = M j i) : ℂ :=
  ∫ ℳ,
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ vertexSpinCount σ = vCount),
      (∏ v : Fin n, π (σ v)) * pairingEdgeWeight (fun h ↦ σ h.1) M hM ℳ
    ∂(SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ d))

/-- The quadratic form polynomial `Xᵀ P X = ∑_{i,j} P_{ij} X_i X_j` in `MvPolynomial (Fin m) ℂ`. -/
@[expose] noncomputable def quadraticFormPoly {m : ℕ} (P : Fin m → Fin m → ℂ) :
    MvPolynomial (Fin m) ℂ :=
  ∑ i : Fin m, ∑ j : Fin m, MvPolynomial.C (P i j) * MvPolynomial.X i * MvPolynomial.X j

private lemma preserves_pair {H : Type*} [DecidableEq H] {ℳ : Equiv.Perm H}
    (hℳ : SimpleGraph.IsPairing ℳ) {h₀ h₁ : H} (hpair : ℳ h₀ = h₁) (x : H) :
    ℳ x ∈ ({h₀, h₁} : Finset H) ↔ x ∈ ({h₀, h₁} : Finset H) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inr (by rw [← hpair, ← hx, hℳ.apply_apply]))
      (fun hx ↦ Or.inl (ℳ.injective (hx.trans hpair.symm))),
    fun h ↦ h.elim (fun hx ↦ Or.inr (hx ▸ hpair))
      (fun hx ↦ Or.inl (by rw [hx, ← hpair, hℳ.apply_apply]))⟩

private lemma pairingEdgeWeight_peel {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}
    (c : H → Fin m) (P : Fin m → Fin m → ℂ) (hP : ∀ i j, P i j = P j i)
    {ℳ : Equiv.Perm H} (hℳ : SimpleGraph.IsPairing ℳ) {h₀ h₁ : H} (hpair : ℳ h₀ = h₁) :
    let S : Finset H := {h₀, h₁}
    pairingEdgeWeight c P hP ℳ = P (c h₀) (c h₁) *
        pairingEdgeWeight (fun x : {x : H // x ∉ S} ↦ c x.1) P hP
          (SimpleGraph.restrictPairingOnCompl S ℳ) := by
  intro S; let ℳ' := SimpleGraph.restrictPairingOnCompl S ℳ
  have hres : ∀ x : {x : H // x ∉ S}, (ℳ' x).1 = ℳ x.1 :=
    SimpleGraph.restrictPairingOnCompl_apply (preserves_pair hℳ hpair)
  let emb : Sym2 {x : H // x ∉ S} ↪ Sym2 H :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hnotmem : s(h₀, h₁) ∉ (pairingEdgeFinset ℳ').map emb := fun hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨_, he, hEq⟩; rcases Finset.mem_image.mp he with ⟨x, -, rfl⟩
    have hmem : h₀ ∈ s(x.1, (ℳ' x).1) := by change h₀ ∈ emb s(x, ℳ' x); rw [hEq]; simp
    rcases Sym2.mem_iff.mp hmem with h0 | h1 <;> [exact x.2 (by simp [S, h0]);
      exact (ℳ' x).2 (by simp [S, ← h1])]
  have hedges : pairingEdgeFinset ℳ = insert s(h₀, h₁) ((pairingEdgeFinset ℳ').map emb) := by
    ext e; simp only [pairingEdgeFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ?_, by
      rintro (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨h₀, by rw [hpair]⟩
      · exact ⟨x.1, by change s(x.1, ℳ x.1) = s(x.1, (ℳ' x).1); rw [hres]⟩⟩
    by_cases hxS : x ∈ S
    · left; rcases (by simpa [S] using hxS : x = h₀ ∨ x = h₁) with rfl | rfl <;>
        [rw [hpair]; rw [← hpair, hℳ.apply_apply, Sym2.eq_swap]]
    · right; exact ⟨_, ⟨⟨x, hxS⟩, rfl⟩, by change s(x, (ℳ' ⟨x, hxS⟩).1) = s(x, ℳ x); rw [hres]⟩
  unfold pairingEdgeWeight; rw [hedges, Finset.prod_insert hnotmem, Finset.prod_map]
  simp only [Sym2.lift_mk]; congr 1
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ _ _ => rfl

private lemma pairingEdgeWeight_div_pi :
    ∀ {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H] (_ : Fintype.card H = 2 * k) {m : ℕ}
      (c : H → Fin m) (π : Fin m → ℂ) (_ : ∀ i, π i ≠ 0)
      (P : Fin m → Fin m → ℂ) (hP : ∀ i j, P i j = P j i)
      {ℳ : Equiv.Perm H} (_ : SimpleGraph.IsPairing ℳ),
      pairingEdgeWeight c (fun i j ↦ P i j / (π i * π j))
          (fun i j ↦ by simp [hP i j, mul_comm]) ℳ * (∏ h : H, π (c h)) =
        pairingEdgeWeight c P hP ℳ
  | 0, H, _, _, hcard, _, _, _, _, _, _, ℳ, _ => by
      have : IsEmpty H := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
      simp [pairingEdgeWeight, show pairingEdgeFinset ℳ = ∅ by ext; simp [pairingEdgeFinset]]
  | k + 1, H, _, _, hcard, _, c, π, hπ, P, hP, ℳ, hℳ => by
      have : Nonempty H := Fintype.card_pos_iff.mp (by omega)
      let h₀ : H := Classical.arbitrary H; let h₁ : H := ℳ h₀; let S : Finset H := {h₀, h₁}
      have hne : h₀ ≠ h₁ := (hℳ.apply_ne h₀).symm
      have hres : ∀ x : {x : H // x ∉ S}, (SimpleGraph.restrictPairingOnCompl S ℳ x).1 = ℳ x.1 :=
        SimpleGraph.restrictPairingOnCompl_apply (preserves_pair hℳ rfl)
      have hℳ' : SimpleGraph.IsPairing (SimpleGraph.restrictPairingOnCompl S ℳ) :=
        ⟨fun x ↦ Subtype.ext (by rw [hres, hres, hℳ.apply_apply]),
         fun x hx ↦ hℳ.apply_ne x.1 (by simpa [hres] using congrArg Subtype.val hx)⟩
      have hcard' : Fintype.card {x : H // x ∉ S} = 2 * k := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hne, hcard]; omega
      rw [pairingEdgeWeight_peel c _ _ hℳ (rfl : ℳ h₀ = h₁),
        pairingEdgeWeight_peel c P hP hℳ (rfl : ℳ h₀ = h₁),
        show (∏ h : H, π (c h)) = (π (c h₀) * π (c h₁)) * ∏ x : {x : H // x ∉ S}, π (c x.1) by
          rw [← Finset.prod_mul_prod_compl S (fun h : H ↦ π (c h)), Finset.prod_pair hne,
            Finset.prod_subtype Sᶜ (p := fun x ↦ x ∉ S) (fun _ ↦ by simp)],
        mul_mul_mul_comm, div_mul_cancel₀ _ (mul_ne_zero (hπ _) (hπ _)),
        pairingEdgeWeight_div_pi hcard' (fun x : {x : H // x ∉ S} ↦ c x.1) π hπ P hP hℳ']

private lemma sum_pairingEdgeWeight_eq_coeff :
    ∀ {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H] (_ : Fintype.card H = 2 * k) {m : ℕ}
      (c : H → Fin m) (P : Fin m → Fin m → ℂ) (hP : ∀ i j, P i j = P j i),
      (2 ^ k * k ! : ℂ) *
          (∑ ℳ ∈ SimpleGraph.pairingFinset H, pairingEdgeWeight c P hP ℳ) =
        (∏ i : Fin m, ((#(Finset.univ.filter fun h : H ↦ c h = i))! : ℂ)) *
          ((quadraticFormPoly P) ^ k).coeff
            (Finsupp.equivFunOnFinite.symm fun i ↦ #(Finset.univ.filter fun h : H ↦ c h = i))
  | 0, H, _, _, hcard, m, c, P, _ => by
      have : IsEmpty H := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
      rw [show SimpleGraph.pairingFinset H = {1} by
            ext ℳ; simp only [SimpleGraph.mem_pairingFinset, Finset.mem_singleton]
            exact ⟨fun _ ↦ Equiv.ext isEmptyElim, fun _ ↦ SimpleGraph.IsPairing.of_isEmpty _⟩,
        show (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦
            #(Finset.univ.filter fun h : H ↦ c h = i)) = 0 by
            ext i; simp [Finset.eq_empty_of_isEmpty],
        Finset.sum_singleton, pow_zero, pow_zero, MvPolynomial.coeff_one]
      simp [pairingEdgeWeight, Finset.eq_empty_of_isEmpty]
  | k + 1, H, _, _, hcard, m, c, P, hP => by
      let A (i : Fin m) : Finset H := Finset.univ.filter fun h : H ↦ c h = i
      let S : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ #(A i)
      let e1 (i : Fin m) : Fin m →₀ ℕ := Finsupp.single i 1
      let δ (i j : Fin m) : Fin m →₀ ℕ := e1 i + e1 j
      let W : ℂ := ∑ ℳ ∈ SimpleGraph.pairingFinset H, pairingEdgeWeight c P hP ℳ
      let F (i j : Fin m) : ℂ := P i j * (∏ r : Fin m, (((S - δ i j) r)! : ℂ)) *
        ((quadraticFormPoly P) ^ k).coeff (S - δ i j)
      have hcount_rem (h₀ h₁ : H) (hne : h₀ ≠ h₁) (r : Fin m) :
          #(Finset.univ.filter fun x : {x : H // x ∉ ({h₀, h₁} : Finset H)} ↦ c x.1 = r) =
            (S - δ (c h₀) (c h₁)) r := by
        have hpart := card_compl_filter_add ({h₀, h₁} : Finset H) (fun h : H ↦ c h = r)
        have hpair : #(Finset.filter (fun h : H ↦ c h = r) {h₀, h₁}) = δ (c h₀) (c h₁) r := by
          simp only [δ, e1, Finset.filter_insert, Finset.filter_singleton, Finsupp.add_apply,
            Finsupp.single_apply]
          by_cases h0 : c h₀ = r <;> by_cases h1 : c h₁ = r <;>
            simp [h0, h1, Finset.card_pair hne]
        rw [Finsupp.tsub_apply]; change _ = #(Finset.univ.filter fun h : H ↦ c h = r) - _; omega
      have hpeel_sum (h₀ : H) :
          (2 ^ k * k ! : ℂ) * W = ∑ h₁ ∈ Finset.univ.erase h₀, F (c h₀) (c h₁) := by
        dsimp only [W]
        rw [← Finset.sum_fiberwise_of_maps_to (fun ℳ hℳ ↦ Finset.mem_erase.mpr
          ⟨(SimpleGraph.mem_pairingFinset.mp hℳ).apply_ne h₀, Finset.mem_univ _⟩), Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
        have hne : h₀ ≠ h₁ := (Finset.mem_erase.mp hh₁).1.symm
        let Pair : Finset H := {h₀, h₁}; let a₀ : {x : H // x ∈ Pair} := ⟨h₀, by simp [Pair]⟩
        let a₁ : {x : H // x ∈ Pair} := ⟨h₁, by simp [Pair]⟩; let ρ := Equiv.swap a₀ a₁
        have hρ : SimpleGraph.IsPairing ρ :=
          ⟨Equiv.swap_apply_self a₀ a₁, fun ⟨x, hx⟩ heq ↦ by
            have ha01 : a₀ ≠ a₁ := fun h ↦ hne (congrArg Subtype.val h)
            rcases (by simpa [Pair] using hx : x = h₀ ∨ x = h₁) with rfl | rfl <;>
              [exact ha01 (by simpa [ρ, a₀, a₁] using heq.symm);
               exact ha01 (by simpa [ρ, a₀, a₁] using heq)]⟩
        have hbij := SimpleGraph.bijOn_restrictPairingOnCompl (S := Pair) hρ
        have hmem_pair {ℳ : Equiv.Perm H}
            (hℳ : ℳ ∈ (SimpleGraph.pairingFinset H).filter fun ℳ ↦ ℳ h₀ = h₁) :
            SimpleGraph.IsPairing ℳ ∧ ∀ x : {x : H // x ∈ Pair}, ℳ x.1 = (ρ x).1 := by
          have hP := SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hℳ).1
          have h0 := (Finset.mem_filter.mp hℳ).2; refine ⟨hP, fun ⟨x, hx⟩ ↦ ?_⟩
          rcases (by simpa [Pair] using hx : x = h₀ ∨ x = h₁) with rfl | rfl <;>
            [simp [ρ, a₀, a₁, h0]; simp [ρ, a₀, a₁, ← h0, hP.apply_apply]]
        have hbij_sum : ∑ ℳ ∈ (SimpleGraph.pairingFinset H).filter (fun ℳ ↦ ℳ h₀ = h₁),
              pairingEdgeWeight c P hP ℳ = P (c h₀) (c h₁) *
                ∑ ℳ' ∈ SimpleGraph.pairingFinset {x : H // x ∉ Pair},
                  pairingEdgeWeight (fun x : {x : H // x ∉ Pair} ↦ c x.1) P hP ℳ' := by
          rw [Finset.mul_sum]
          exact Finset.sum_bij (fun ℳ _ ↦ SimpleGraph.restrictPairingOnCompl Pair ℳ)
            (fun _ hℳ ↦ SimpleGraph.mem_pairingFinset.mpr (hbij.mapsTo (hmem_pair hℳ)))
            (fun _ h₁m _ h₂m heq ↦ hbij.injOn (hmem_pair h₁m) (hmem_pair h₂m) heq)
            (fun ℳ' hℳ' ↦ ⟨SimpleGraph.extendPairing Pair ρ ℳ', Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_pairingFinset.mpr ((SimpleGraph.isPairing_extendPairing_iff ρ ℳ').mpr
                ⟨hρ, SimpleGraph.mem_pairingFinset.mp hℳ'⟩),
                by rw [SimpleGraph.extendPairing_apply_of_mem ρ ℳ' a₀.2]; simp [ρ, a₀, a₁]⟩,
              SimpleGraph.restrictPairingOnCompl_extendPairing Pair ρ ℳ'⟩)
            (fun _ hℳ ↦ pairingEdgeWeight_peel c P hP (hmem_pair hℳ).1 (Finset.mem_filter.mp hℳ).2)
        have hcard' : Fintype.card {x : H // x ∉ Pair} = 2 * k := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hne, hcard]; omega
        rw [hbij_sum, ← mul_assoc, mul_comm (2 ^ k * k ! : ℂ) (P (c h₀) (c h₁)), mul_assoc,
          sum_pairingEdgeWeight_eq_coeff hcard' (fun x : {x : H // x ∉ Pair} ↦ c x.1) P hP,
          ← mul_assoc]
        dsimp only [Pair, F]; simp_rw [hcount_rem h₀ h₁ hne]
        exact congrArg _ (congrArg _ (Finsupp.ext fun _ ↦ rfl))
      have hpeel1 (U : Fin m →₀ ℕ) (i : Fin m) :
          U i * (∏ r : Fin m, ((U - e1 i) r)!) = if e1 i ≤ U then ∏ r : Fin m, (U r)! else 0 := by
        have hle : e1 i ≤ U ↔ 1 ≤ U i :=
          ⟨fun h ↦ by simpa [e1] using h i, fun h r ↦ by
            rcases eq_or_ne r i with rfl | hr <;>
              [simpa [e1] using h; simp [e1, Finsupp.single_eq_of_ne hr]]⟩
        by_cases h : e1 i ≤ U
        · have hi : 1 ≤ U i := hle.mp h; simp only [h, ↓reduceIte]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun r ↦ (U r)!) (Finset.mem_univ i), ← mul_assoc,
            show (U - e1 i) i = U i - 1 by simp [e1],
            show U i * (U i - 1)! = (U i)! by
              cases hU : U i with | zero => omega | succ n => exact (Nat.factorial_succ n).symm]
          exact congrArg _ (Finset.prod_congr rfl fun r hr ↦ by
            simp [e1, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hr).1])
        · simp [h, show U i = 0 by have := mt hle.mpr h; omega]
      have hRHS_coeff : ((quadraticFormPoly P) ^ (k + 1)).coeff S = ∑ i : Fin m, ∑ j : Fin m,
            if δ i j ≤ S then P i j * ((quadraticFormPoly P) ^ k).coeff (S - δ i j) else 0 := by
        rw [pow_succ', show quadraticFormPoly P = ∑ i : Fin m, ∑ j : Fin m,
            MvPolynomial.monomial (δ i j) (P i j) from
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.monomial_mul_monomial, mul_one],
          Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul, MvPolynomial.coeff_sum]
          exact Finset.sum_congr rfl fun j _ ↦ MvPolynomial.coeff_monomial_mul' S _ (P i j) _
      change (2 ^ (k + 1) * (k + 1)! : ℂ) * W =
        (∏ r : Fin m, ((S r)! : ℂ)) * ((quadraticFormPoly P) ^ (k + 1)).coeff S
      rw [show (2 ^ (k + 1) * (k + 1)! : ℂ) * W = ∑ _h₀ : H, (2 ^ k * k ! : ℂ) * W by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          push_cast [pow_succ, Nat.factorial_succ]; ring,
        Finset.sum_congr rfl fun h₀ _ ↦ hpeel_sum h₀,
        show (∑ h₀ : H, ∑ h₁ ∈ Finset.univ.erase h₀, F (c h₀) (c h₁)) =
            ∑ p ∈ (Finset.univ : Finset (H × H)).filter (fun p ↦ p.1 ≠ p.2), F (c p.1) (c p.2) by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun h₀ _ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext h₁; simp [ne_comm],
        ← Finset.sum_fiberwise_of_maps_to (g := fun p : H × H ↦ (c p.1, c p.2))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type,
        hRHS_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ((Finset.univ : Finset (H × H)).filter fun p ↦ p.1 ≠ p.2).filter
            (fun p ↦ (c p.1, c p.2) = (i, j)) =
            (Finset.univ : Finset (H × H)).filter fun p ↦ p.1 ≠ p.2 ∧ c p.1 = i ∧ c p.2 = j by
          ext ⟨_, _⟩; simp,
        Finset.sum_congr rfl fun p hp ↦ by
          rcases (Finset.mem_filter.mp hp).2 with ⟨_, h1, h2⟩; rw [h1, h2],
        Finset.sum_const, nsmul_eq_mul]
      have hcnt : #((Finset.univ : Finset (H × H)).filter
          fun p ↦ p.1 ≠ p.2 ∧ c p.1 = i ∧ c p.2 = j) = S i * (S - e1 i) j := by
        by_cases hij : i = j
        · subst hij; simp only [e1, Finsupp.tsub_apply, Finsupp.single_eq_same]
          rw [show (Finset.univ.filter fun p : H × H ↦ p.1 ≠ p.2 ∧ c p.1 = i ∧ c p.2 = i) =
              (A i).offDiag by ext ⟨_, _⟩; simp only [A, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_offDiag]; tauto,
            Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]; rfl
        · simp only [e1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]
          rw [show (Finset.univ.filter fun p : H × H ↦ p.1 ≠ p.2 ∧ c p.1 = i ∧ c p.2 = j) =
              A i ×ˢ A j by ext ⟨_, _⟩; simp only [A, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_product]; exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨fun he ↦ hij (h1.symm.trans (he ▸ h2)), h1, h2⟩⟩,
            Finset.card_product]; rfl
      have hfac_nat : S i * (S - e1 i) j * (∏ r : Fin m, ((S - δ i j) r)!) =
          if δ i j ≤ S then ∏ r : Fin m, (S r)! else 0 := by
        rw [show S - δ i j = (S - e1 i) - e1 j by
              ext r; simp only [δ, Finsupp.tsub_apply, Finsupp.add_apply]; omega,
          mul_assoc, hpeel1 (S - e1 i) j, mul_ite, mul_zero, hpeel1 S i]
        have hle_iff : δ i j ≤ S ↔ e1 j ≤ S - e1 i ∧ e1 i ≤ S := by
          simp only [Finsupp.le_def, δ, Finsupp.add_apply, Finsupp.tsub_apply]
          exact ⟨fun h ↦ ⟨fun r ↦ by have := h r; omega, fun r ↦ by have := h r; omega⟩,
            fun ⟨h1, h2⟩ r ↦ by have := h1 r; have := h2 r; omega⟩
        by_cases h1 : e1 j ≤ S - e1 i <;> by_cases h2 : e1 i ≤ S <;> simp [hle_iff, h1, h2]
      rw [hcnt]; dsimp only [F]
      rw [show ((S i * (S - e1 i) j : ℕ) : ℂ) * (P i j * (∏ r : Fin m, (((S - δ i j) r)! : ℂ)) *
            ((quadraticFormPoly P) ^ k).coeff (S - δ i j)) =
          (((S i * (S - e1 i) j * ∏ r : Fin m, ((S - δ i j) r)! : ℕ) : ℂ)) *
            (P i j * ((quadraticFormPoly P) ^ k).coeff (S - δ i j)) by push_cast; ring, hfac_nat]
      split_ifs <;> push_cast <;> ring

/-- **Lemma C.4 (`lem:polynomial-representation`)**: for even `S = d * n`, integer vertex counts
`vCount` summing to `n`, nonzero vertex weights `π : Fin m → ℂ`, symmetric edge matrix
`P : Fin m → Fin m → ℂ`, and normalized interaction kernel `M i j = P i j / (π i * π j)`, the
fixed-density configuration-model weight equals
`(n! / S!) * (∏_i (S_i)! / (vCount i)!) * (∏_i (π i)^(-(S_i - vCount i))) *`
`[X^{S_i}] (Xᵀ P X)^{S/2}`. -/
theorem polynomial_representation_fixed_density {n d m : ℕ}
    [MeasurableSpace (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    [MeasurableSingletonClass (Equiv.Perm (SimpleGraph.HalfEdge (fun _ : Fin n ↦ d)))]
    (hS : Even (d * n)) (vCount : Fin m → ℕ) (hv : ∑ i : Fin m, vCount i = n)
    (π : Fin m → ℂ) (hπ : ∀ i, π i ≠ 0)
    (P : Fin m → Fin m → ℂ) (hP : ∀ i j, P i j = P j i) :
    let M : Fin m → Fin m → ℂ := fun i j ↦ P i j / (π i * π j)
    let hM : ∀ i j, M i j = M j i := fun i j ↦ by simp [M, hP i j, mul_comm]
    let S : ℕ := d * n
    let S_i : Fin m → ℕ := fun i ↦ d * vCount i
    fixedDensityWeight n d vCount π M hM =
      ((n ! : ℂ) / (S ! : ℂ)) *
        (∏ i : Fin m, ((S_i i)! : ℂ) / ((vCount i)! : ℂ)) *
        (∏ i : Fin m, (π i) ^ (-((S_i i : ℤ) - (vCount i : ℤ)))) *
        ((quadraticFormPoly P) ^ (S / 2)).coeff (Finsupp.equivFunOnFinite.symm S_i) := by
  intro M hM S S_i
  let H := SimpleGraph.HalfEdge (fun _ : Fin n ↦ d); let P_all := SimpleGraph.pairingFinset H
  let S_σ := Finset.univ.filter fun σ : Fin n → Fin m ↦ vertexSpinCount σ = vCount
  unfold fixedDensityWeight
  rw [SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset, Complex.real_smul,
    Finset.sum_comm]
  have hcard_H : Fintype.card H = 2 * (S / 2) := card_halfEdge_even hS
  have hne_2k : (2 ^ (S / 2) * (S / 2)! : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hterm_σ : ∀ σ ∈ S_σ,
      ∑ ℳ ∈ P_all, (∏ v : Fin n, π (σ v)) * pairingEdgeWeight (fun h ↦ σ h.1) M hM ℳ =
        (∏ i : Fin m, (π i) ^ (-((S_i i : ℤ) - (vCount i : ℤ)))) *
        ((∏ i : Fin m, ((S_i i)! : ℂ)) / (2 ^ (S / 2) * (S / 2)! : ℂ)) *
        ((quadraticFormPoly P) ^ (S / 2)).coeff (Finsupp.equivFunOnFinite.symm S_i) := fun σ hσ ↦ by
    let c : H → Fin m := fun h ↦ σ h.1; have hσv := (Finset.mem_filter.mp hσ).2
    have hspin (i : Fin m) : #(Finset.univ.filter fun h : H ↦ c h = i) = S_i i :=
      (card_halfEdge_spin σ i).trans (congrArg (d * ·) (congrFun hσv i))
    have hcoeff := sum_pairingEdgeWeight_eq_coeff hcard_H c P hP; simp_rw [hspin] at hcoeff
    rw [← Finset.mul_sum,
      show (∏ v : Fin n, π (σ v)) = ∏ i : Fin m, (π i) ^ (vCount i) by
        simpa [← hσv, vertexSpinCount] using prod_comp_eq_prod_pow σ π,
      show ∑ ℳ ∈ P_all, pairingEdgeWeight c M hM ℳ =
          (∏ i : Fin m, (π i) ^ (S_i i))⁻¹ * ∑ ℳ ∈ P_all, pairingEdgeWeight c P hP ℳ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℳ hℳ ↦ ?_
        have hdiv := pairingEdgeWeight_div_pi hcard_H c π hπ P hP
          (SimpleGraph.mem_pairingFinset.mp hℳ)
        rw [show (∏ h : H, π (c h)) = ∏ i : Fin m, (π i) ^ (S_i i) by
          simpa [hspin] using prod_comp_eq_prod_pow c π] at hdiv
        rw [← hdiv, mul_comm (pairingEdgeWeight _ _ _ _),
          inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hπ i))],
      show ∑ ℳ ∈ P_all, pairingEdgeWeight c P hP ℳ =
          ((∏ i : Fin m, ((S_i i)! : ℂ)) / (2 ^ (S / 2) * (S / 2)! : ℂ)) *
            ((quadraticFormPoly P) ^ (S / 2)).coeff (Finsupp.equivFunOnFinite.symm S_i) by
        rw [eq_div_of_mul_eq hne_2k ((mul_comm _ _).trans hcoeff)]; ring,
      ← mul_assoc, ← mul_assoc,
      show (∏ i : Fin m, (π i) ^ (vCount i)) * (∏ i : Fin m, (π i) ^ (S_i i))⁻¹ =
          ∏ i : Fin m, (π i) ^ (-((S_i i : ℤ) - (vCount i : ℤ))) by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hπ i)]
          congr 1; omega]
  rw [Finset.sum_congr rfl hterm_σ, Finset.sum_const, nsmul_eq_mul,
    card_pairingFinset_halfEdge hS, Finset.prod_div_distrib]
  have hS_fact : ((d * n - 1)‼ : ℂ) * (2 ^ (S / 2) * (S / 2)! : ℂ) = (S ! : ℂ) := by
    have h2 : 2 * (S / 2) = S := by obtain ⟨t, ht⟩ := hS; omega
    exact_mod_cast (by rw [← Nat.doubleFactorial_two_mul, h2, mul_comm,
      ← factorial_eq_doubleFactorial_mul_pred hS] : (d * n - 1)‼ * (2 ^ (S / 2) * (S / 2)!) = S !)
  push_cast
  rw [show (#S_σ : ℂ) = (n ! : ℂ) / (∏ i : Fin m, ((vCount i)! : ℂ)) from
        eq_div_of_mul_eq (prod_fact_ne_zero Finset.univ vCount)
          (by exact_mod_cast card_spinAssignments_mul vCount hv),
    ← hS_fact]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos (d * n - 1))),
    hne_2k, prod_fact_ne_zero (𝕜 := ℂ) Finset.univ vCount]

end PolynomialRepresentation

end Papers.arxiv_2610_40510
