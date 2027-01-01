/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace Papers.other_five_squarings

@[expose] public section

namespace BoxContraction

theorem abs_sum_le_sum_abs_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ j ∈ s, f j| ≤ ∑ j ∈ s, |f j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri : |f a + ∑ j ∈ s, f j| ≤ |f a| + |∑ j ∈ s, f j| := by
      simpa only [Real.norm_eq_abs] using norm_add_le (f a) (∑ j ∈ s, f j)
    linarith

theorem abs_sum_mul_le_rowSum_mul_norm {n : ℕ} (row v : Fin n → ℝ) :
    |∑ j : Fin n, row j * v j| ≤ (∑ j : Fin n, |row j|) * ‖v‖ := by
  calc
    |∑ j : Fin n, row j * v j|
        ≤ ∑ j : Fin n, |row j * v j| := abs_sum_le_sum_abs_aux Finset.univ _
    _ = ∑ j : Fin n, |row j| * |v j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul (row j) (v j)
    _ ≤ ∑ j : Fin n, |row j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hvj : |v j| ≤ ‖v‖ := by
          have h := (pi_norm_le_iff_of_nonneg (norm_nonneg v)).1 le_rfl j
          rwa [Real.norm_eq_abs] at h
        exact mul_le_mul_of_nonneg_left hvj (abs_nonneg (row j))
    _ = (∑ j : Fin n, |row j|) * ‖v‖ := by rw [Finset.sum_mul]

private def coordLinear {n : ℕ} (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordCLM {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (coordLinear i).mkContinuous 1 fun v => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).1 le_rfl i

private def scaleLinear (c : ℝ) : ℝ →ₗ[ℝ] ℝ where
  toFun t := c * t
  map_add' a b := mul_add c a b
  map_smul' a b := by
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

private def scaleCLM (c : ℝ) : ℝ →L[ℝ] ℝ :=
  (scaleLinear c).mkContinuous |c| fun t => by
    change ‖c * t‖ ≤ |c| * ‖t‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- Linear functional given by taking the dot product with one row. -/
def rowLinear {n : ℕ} (row : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j : Fin n, row j * v j
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Continuous linear functional given by the inner product with `row` on `Fin n → ℝ`. -/
def rowCLM {n : ℕ} (row : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (rowLinear row).mkContinuous (∑ j : Fin n, |row j|) fun v => by
    rw [Real.norm_eq_abs]
    exact abs_sum_mul_le_rowSum_mul_norm row v

theorem rowCLM_apply {n : ℕ} (row v : Fin n → ℝ) :
    rowCLM row v = ∑ j : Fin n, row j * v j :=
  rfl

/-- Linear map that sends a vector to its matrix product with M. -/
def mulVecLinear {n : ℕ} (M : Fin n → Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ∑ j : Fin n, M i j * v j
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  map_smul' c v := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Max-norm bound for matrix-vector multiplication from a uniform row-sum bound. -/
theorem norm_mulVec_le_of_rowSum_le {n : ℕ} {M : Fin n → Fin n → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hrow : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ q) (v : Fin n → ℝ) :
    ‖fun i : Fin n => ∑ j : Fin n, M i j * v j‖ ≤ q * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg v))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  calc
    |∑ j : Fin n, M i j * v j|
        ≤ (∑ j : Fin n, |M i j|) * ‖v‖ := abs_sum_mul_le_rowSum_mul_norm (M i) v
    _ ≤ q * ‖v‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v)

/-- Continuous linear map on `Fin n → ℝ` induced by an `n × n` real matrix. -/
def mulVecCLM {n : ℕ} (M : Fin n → Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (mulVecLinear M).mkContinuous (∑ i : Fin n, ∑ j : Fin n, |M i j|) fun v => by
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (M i j)
    have hrow : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ ∑ k : Fin n, ∑ j : Fin n, |M k j| :=
      fun i => Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (M k j))
        (Finset.mem_univ i)
    exact norm_mulVec_le_of_rowSum_le hnonneg hrow v

theorem mulVecCLM_apply {n : ℕ} (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    mulVecCLM M v i = ∑ j : Fin n, M i j * v j :=
  rfl

/-- Operator norm bound for `mulVecCLM M` under the max norm on `Fin n → ℝ`. -/
theorem opNorm_mulVecCLM_le {n : ℕ} {M : Fin n → Fin n → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hrow : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ q) :
    ‖mulVecCLM M‖ ≤ q :=
  ContinuousLinearMap.opNorm_le_bound (mulVecCLM M) hq fun v =>
    norm_mulVec_le_of_rowSum_le hq hrow v

/-- Preconditioned Newton-like map `z ↦ z - R * F(z)`. -/
def precondMap {n : ℕ} (R : Fin n → Fin n → ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => z i - ∑ j : Fin n, R i j * F z j

/-- Defect matrix `I - R * J`. -/
def defectMatrix {n : ℕ} (R J : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, R i k * J k j

/-- Componentwise absolute-value characterization of `Metric.closedBall` in the max norm. -/
theorem mem_closedBall_iff_abs {n : ℕ} {z₀ z : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.closedBall z₀ r ↔ ∀ i : Fin n, |z i - z₀ i| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- Componentwise lower/upper interval characterization of `Metric.closedBall` in the max norm. -/
theorem mem_closedBall_iff_bounds {n : ℕ} {z₀ z : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.closedBall z₀ r ↔ ∀ i : Fin n, z₀ i - r ≤ z i ∧ z i ≤ z₀ i + r := by
  rw [mem_closedBall_iff_abs hr]
  constructor <;> intro h i
  · have hi := abs_le.1 (h i)
    constructor <;> linarith
  · refine abs_le.2 ?_
    have hi := h i
    constructor <;> linarith

/-- Bridge from `Metric.closedBall z₀ r` membership to scaled componentwise enclosures
`lo i ≤ D * z i ≤ hi i`. -/
theorem scaled_bounds_of_mem_closedBall {n : ℕ} {z₀ z lo hi : Fin n → ℝ} {r D : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hlo : ∀ i : Fin n, lo i ≤ D * (z₀ i - r))
    (hhi : ∀ i : Fin n, D * (z₀ i + r) ≤ hi i)
    (hz : z ∈ Metric.closedBall z₀ r) :
    ∀ i : Fin n, lo i ≤ D * z i ∧ D * z i ≤ hi i := by
  intro i
  have hbounds := (mem_closedBall_iff_bounds hr).1 hz i
  constructor
  · exact le_trans (hlo i) (mul_le_mul_of_nonneg_left hbounds.1 hD)
  · exact le_trans (mul_le_mul_of_nonneg_left hbounds.2 hD) (hhi i)

/-- Magnitude bound for a real value enclosed in `[lo, hi]`. -/
theorem abs_le_max_abs_of_mem_Icc {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x| ≤ max |lo| |hi| := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 : -lo ≤ |lo| := by
      rw [← abs_neg]
      exact le_abs_self (-lo)
    have h2 : |lo| ≤ max |lo| |hi| := le_max_left |lo| |hi|
    linarith
  · have h1 : hi ≤ |hi| := le_abs_self hi
    have h2 : |hi| ≤ max |lo| |hi| := le_max_right |lo| |hi|
    linarith

private theorem clm_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (L : ι → (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    (∑ j ∈ s, L j) v = ∑ j ∈ s, L j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change L a v + (∑ j ∈ s, L j) v = _
    rw [ih]

private theorem hasFDerivWithinAt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} {f' : ι → (Fin n → ℝ) →L[ℝ] ℝ}
    {B : Set (Fin n → ℝ)} {z : Fin n → ℝ}
    (hf : ∀ j ∈ s, HasFDerivWithinAt (f j) (f' j) B z) :
    HasFDerivWithinAt (fun x => ∑ j ∈ s, f j x) (∑ j ∈ s, f' j) B z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using hasFDerivWithinAt_const (0 : ℝ) z B
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ j ∈ insert a s, f j x) = fun x => f a x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem hasFDerivWithinAt_precondMap_coord {n : ℕ}
    {R : Fin n → Fin n → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {B : Set (Fin n → ℝ)} {z : Fin n → ℝ}
    (hF : ∀ j : Fin n, HasFDerivWithinAt (fun x => F x j) (rowCLM (JF z j)) B z)
    (i : Fin n) :
    HasFDerivWithinAt (fun x => precondMap R F x i)
      (rowCLM (defectMatrix R (JF z) i)) B z := by
  have hid : HasFDerivWithinAt (fun x : Fin n → ℝ => x i) (coordCLM i) B z :=
    (coordCLM i).hasFDerivAt.hasFDerivWithinAt
  have hterm : ∀ j : Fin n,
      HasFDerivWithinAt (fun x => R i j * F x j)
        ((scaleCLM (R i j)).comp (rowCLM (JF z j))) B z :=
    fun j => HasFDerivAt.comp_hasFDerivWithinAt (x := z) (scaleCLM (R i j)).hasFDerivAt (hF j)
  have hsum : HasFDerivWithinAt (fun x => ∑ j : Fin n, R i j * F x j)
      (∑ j : Fin n, (scaleCLM (R i j)).comp (rowCLM (JF z j))) B z :=
    hasFDerivWithinAt_finset_sum Finset.univ fun j _ => hterm j
  have hsub := hid.sub hsum
  have hclm : coordCLM i - ∑ j : Fin n, (scaleCLM (R i j)).comp (rowCLM (JF z j)) =
      rowCLM (defectMatrix R (JF z) i) := by
    apply ContinuousLinearMap.ext
    intro v
    change coordCLM i v - (∑ j : Fin n, (scaleCLM (R i j)).comp (rowCLM (JF z j))) v = _
    rw [clm_sum_apply]
    change v i - ∑ k : Fin n, R i k * (∑ j : Fin n, JF z k j * v j) =
      ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, R i k * JF z k j) * v j
    have hdiag : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j = v i := by
      have hcongr : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j =
          ∑ j : Fin n, if i = j then v j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    have hdouble : ∑ k : Fin n, R i k * (∑ j : Fin n, JF z k j * v j) =
        ∑ j : Fin n, (∑ k : Fin n, R i k * JF z k j) * v j := by
      calc
        ∑ k : Fin n, R i k * (∑ j : Fin n, JF z k j * v j)
            = ∑ k : Fin n, ∑ j : Fin n, R i k * (JF z k j * v j) := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ k : Fin n, R i k * (JF z k j * v j) := Finset.sum_comm
        _ = ∑ j : Fin n, (∑ k : Fin n, R i k * JF z k j) * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
    calc
      v i - ∑ k : Fin n, R i k * (∑ j : Fin n, JF z k j * v j)
          = (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j) -
              ∑ j : Fin n, (∑ k : Fin n, R i k * JF z k j) * v j := by
            rw [hdiag, hdouble]
      _ = ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) * v j -
            (∑ k : Fin n, R i k * JF z k j) * v j) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, R i k * JF z k j) * v j := by
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hclm] at hsub
  exact hsub

private theorem convex_closedBall_pi {n : ℕ} (z₀ : Fin n → ℝ) (r : ℝ) :
    Convex ℝ (Metric.closedBall z₀ r) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hsub : a • x + b • y - z₀ = a • (x - z₀) + b • (y - z₀) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * x i + b * y i - z₀ i
          = a * x i + b * y i - (a + b) * z₀ i := by rw [hab, one_mul]
      _ = a * (x i - z₀ i) + b * (y i - z₀ i) := by ring
  rw [hsub]
  have h1 : ‖a • (x - z₀) + b • (y - z₀)‖ ≤ ‖a • (x - z₀)‖ + ‖b • (y - z₀)‖ :=
    norm_add_le _ _
  have h2 : ‖a • (x - z₀)‖ = a * ‖x - z₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have h3 : ‖b • (y - z₀)‖ = b * ‖y - z₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have h4 : a * ‖x - z₀‖ ≤ a * r := mul_le_mul_of_nonneg_left hx ha
  have h5 : b * ‖y - z₀‖ ≤ b * r := mul_le_mul_of_nonneg_left hy hb
  have h6 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

private theorem exists_coord_mean_value {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hderiv : ∀ z ∈ s, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => G x i) (rowCLM (DG z i)) s z)
    {x y : Fin n → ℝ} (hx : x ∈ s) (hy : y ∈ s) (i : Fin n) :
    ∃ ξ ∈ s, G y i - G x i = ∑ j : Fin n, DG ξ i j * (y j - x j) := by
  let γ : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x)
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) s := by
    intro t ht
    have hcomb : γ t = (1 - t) • x + t • y := by
      ext j
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hcomb]
    exact hs hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel (1 : ℝ) t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun _ : ℝ => x) (0 : Fin n → ℝ) t := hasDerivAt_const t x
    have h2 : HasDerivAt (fun u : ℝ => u • (y - x)) ((1 : ℝ) • (y - x)) t :=
      (hasDerivAt_id t).smul_const (y - x)
    have h3 : HasDerivAt γ ((0 : Fin n → ℝ) + (1 : ℝ) • (y - x)) t := h1.add h2
    rw [zero_add, one_smul] at h3
    exact h3
  let g : ℝ → ℝ := fun t => G (γ t) i
  have hg_derivWithin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (∑ j : Fin n, DG (γ t) i j * (y j - x j)) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have h1 : HasFDerivWithinAt (fun z => G z i) (rowCLM (DG (γ t) i)) s (γ t) :=
      hderiv (γ t) (hγ_maps ht) i
    have h2 : HasDerivWithinAt γ (y - x) (Set.Icc (0 : ℝ) 1) t :=
      (hγ_deriv t).hasDerivWithinAt
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (x := t) h1 h2 hγ_maps
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hg_derivWithin t ht).continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (∑ j : Fin n, DG (γ t) i j * (y j - x j)) t :=
    fun t ht =>
      (hg_derivWithin t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) :=
    fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f := g) zero_lt_one hg_cont hg_diff
  refine ⟨γ c, hγ_maps ⟨le_of_lt hc.1, le_of_lt hc.2⟩, ?_⟩
  have hdc : deriv g c = ∑ j : Fin n, DG (γ c) i j * (y j - x j) := (hg_deriv c hc).deriv
  have hγ0 : γ 0 = x := by
    ext j
    simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hγ1 : γ 1 = y := by
    ext j
    simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hdc] at hslope
  dsimp only [g] at hslope
  rw [hγ1, hγ0, sub_zero, div_one] at hslope
  exact hslope.symm

/-- Lipschitz estimate in the max norm on a convex set from coordinatewise Fréchet derivatives
and a uniform row-sum bound. -/
theorem lipschitz_of_coordDeriv_rowSum_le {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {q : ℝ} (hq : 0 ≤ q)
    (hderiv : ∀ z ∈ s, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => G x i) (rowCLM (DG z i)) s z)
    (hrow : ∀ z ∈ s, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q) :
    ∀ x ∈ s, ∀ y ∈ s, ‖G x - G y‖ ≤ q * ‖x - y‖ := by
  intro x hx y hy
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg (x - y)))).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  obtain ⟨ξ, hξ, hval⟩ := exists_coord_mean_value hs hderiv hy hx i
  rw [hval]
  calc
    |∑ j : Fin n, DG ξ i j * (x j - y j)|
        ≤ (∑ j : Fin n, |DG ξ i j|) * ‖x - y‖ :=
          abs_sum_mul_le_rowSum_mul_norm (DG ξ i) (x - y)
    _ ≤ q * ‖x - y‖ := mul_le_mul_of_nonneg_right (hrow ξ hξ i) (norm_nonneg (x - y))

private theorem one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_mul_le_pow hδ k
    have h1 : 0 ≤ 1 + δ := by linarith
    have h2 : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (k : ℝ) * δ * δ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ) hδ
    have hexp : (1 + (k : ℝ) * δ) * (1 + δ) =
        1 + ((k : ℝ) + 1) * δ + (k : ℝ) * δ * δ := by ring
    rw [pow_succ, Nat.cast_succ]
    linarith

private theorem exists_pow_mul_lt {q C ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → q ^ k * C < ε := by
  by_cases hq : q = 0
  · refine ⟨1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by omega
    rw [hq, zero_pow hk0, zero_mul]
    exact hε
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    set δ : ℝ := (1 - q) / q
    have hδ : 0 < δ := div_pos (by linarith) hqpos
    have h1δ : 1 + δ = 1 / q := by
      dsimp only [δ]
      calc
        1 + (1 - q) / q = q / q + (1 - q) / q := by rw [div_self (ne_of_gt hqpos)]
        _ = (q + (1 - q)) / q := (add_div q (1 - q) q).symm
        _ = 1 / q := by congr 1; ring
    obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε * δ))
    refine ⟨N, fun k hk => ?_⟩
    have hk_cast : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
    have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
      one_add_mul_le_pow (le_of_lt hδ) k
    have hmul_inv : q ^ k * (1 + δ) ^ k = 1 := by
      rw [← mul_pow, h1δ, mul_one_div, div_self (ne_of_gt hqpos), one_pow]
    have hq_le : q ^ k * (1 + (k : ℝ) * δ) ≤ 1 := by
      calc
        q ^ k * (1 + (k : ℝ) * δ)
            ≤ q ^ k * (1 + δ) ^ k := mul_le_mul_of_nonneg_left hbern (pow_nonneg hq0 k)
        _ = 1 := hmul_inv
    have hC_lt : C < ε * (1 + (k : ℝ) * δ) := by
      have hmul := mul_lt_mul_of_pos_right hN (mul_pos hε hδ)
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self (ne_of_gt (mul_pos hε hδ)), mul_one] at hmul
      have h2 : (N : ℝ) * (ε * δ) ≤ (k : ℝ) * (ε * δ) :=
        mul_le_mul_of_nonneg_right hk_cast (le_of_lt (mul_pos hε hδ))
      have h3 : (k : ℝ) * (ε * δ) = ε * ((k : ℝ) * δ) := by ring
      have h4 : ε * (1 + (k : ℝ) * δ) = ε + ε * ((k : ℝ) * δ) := by ring
      linarith
    have hden_pos : 0 < 1 + (k : ℝ) * δ := by
      have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hδ)
      linarith
    have hstep1 : q ^ k * C * (1 + (k : ℝ) * δ) ≤ C := by
      calc
        q ^ k * C * (1 + (k : ℝ) * δ)
            = (q ^ k * (1 + (k : ℝ) * δ)) * C := by ring
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right hq_le hC
        _ = C := one_mul C
    have hstep2 : q ^ k * C * (1 + (k : ℝ) * δ) < ε * (1 + (k : ℝ) * δ) :=
      lt_of_le_of_lt hstep1 hC_lt
    exact lt_of_mul_lt_mul_right hstep2 (le_of_lt hden_pos)

private theorem bounded_cauchy_real_converges {u : ℕ → ℝ} {a b : ℝ}
    (hbdd : ∀ k : ℕ, a ≤ u k ∧ u k ≤ b)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l → |u m - u l| < ε) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → |u k - L| < ε := by
  let S : ℕ → Set ℝ := fun M => Set.range (fun k : ℕ => u (M + k))
  let infTail : ℕ → ℝ := fun M => sInf (S M)
  let L : ℝ := sSup (Set.range infTail)
  have hS_ne : ∀ M : ℕ, (S M).Nonempty := fun M => ⟨u (M + 0), 0, rfl⟩
  have hS_bdd : ∀ M : ℕ, BddBelow (S M) := fun M =>
    ⟨a, by rintro _ ⟨k, rfl⟩; exact (hbdd (M + k)).1⟩
  have hinf_le : ∀ M k : ℕ, infTail M ≤ u (M + k) := fun M k =>
    csInf_le (hS_bdd M) ⟨k, rfl⟩
  have hle_inf : ∀ M : ℕ, ∀ c : ℝ, (∀ k : ℕ, c ≤ u (M + k)) → c ≤ infTail M := fun M c hc =>
    le_csInf (hS_ne M) (by rintro _ ⟨k, rfl⟩; exact hc k)
  have hT_ne : (Set.range infTail).Nonempty := ⟨infTail 0, 0, rfl⟩
  have hT_bdd : BddAbove (Set.range infTail) :=
    ⟨b, by rintro _ ⟨M, rfl⟩; exact le_trans (hinf_le M 0) (hbdd (M + 0)).2⟩
  have hle_L : ∀ M : ℕ, infTail M ≤ L := fun M => le_csSup hT_bdd ⟨M, rfl⟩
  have hL_le : ∀ c : ℝ, (∀ M : ℕ, infTail M ≤ c) → L ≤ c := fun c hc =>
    csSup_le hT_ne (by rintro _ ⟨M, rfl⟩; exact hc M)
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hcauchy (ε / 3) (by linarith)
  have hlow : u N - ε / 3 ≤ L := by
    refine le_trans (hle_inf N (u N - ε / 3) fun k => ?_) (hle_L N)
    have hk := hN (N + k) (Nat.le_add_right N k) N le_rfl
    rw [abs_lt] at hk
    linarith
  have hhigh : L ≤ u N + ε / 3 := by
    refine hL_le (u N + ε / 3) fun M => ?_
    by_cases hMN : M ≤ N
    · have h1 : infTail M ≤ u (M + (N - M)) := hinf_le M (N - M)
      rw [Nat.add_sub_of_le hMN] at h1
      linarith
    · have hNM : N ≤ M := Nat.le_of_not_le hMN
      have h1 : infTail M ≤ u (M + 0) := hinf_le M 0
      rw [Nat.add_zero] at h1
      have h2 := hN M hNM N le_rfl
      rw [abs_lt] at h2
      linarith
  refine ⟨N, fun k hk => ?_⟩
  have h3 := hN k hk N le_rfl
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith

private def picard {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (z₀ : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => z₀
  | k + 1 => G (picard G z₀ k)

private theorem existsUnique_fixedPoint_closedBall_of_lipschitz {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hcenter : ‖G z₀ - z₀‖ ≤ η)
    (hlip : ∀ x ∈ Metric.closedBall z₀ r, ∀ y ∈ Metric.closedBall z₀ r,
      ‖G x - G y‖ ≤ q * ‖x - y‖) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_self]
    exact hr
  have hmaps : ∀ x ∈ Metric.closedBall z₀ r, G x ∈ Metric.closedBall z₀ r := by
    intro x hx
    have hx_norm : ‖x - z₀‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖G x - z₀‖ ≤ ‖G x - G z₀‖ + ‖G z₀ - z₀‖ := by
      calc
        ‖G x - z₀‖ = ‖(G x - G z₀) + (G z₀ - z₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖G x - G z₀‖ + ‖G z₀ - z₀‖ := norm_add_le _ _
    have h2 : ‖G x - G z₀‖ ≤ q * ‖x - z₀‖ := hlip x hx z₀ hz₀
    have h3 : q * ‖x - z₀‖ ≤ q * r := mul_le_mul_of_nonneg_left hx_norm hq0
    linarith
  have hu_mem : ∀ k : ℕ, picard G z₀ k ∈ Metric.closedBall z₀ r := by
    intro k
    induction k with
    | zero => exact hz₀
    | succ k ih => exact hmaps (picard G z₀ k) ih
  have hu_step : ∀ k : ℕ, ‖picard G z₀ (k + 1) - picard G z₀ k‖ ≤ q ^ k * η := by
    intro k
    induction k with
    | zero =>
      simpa only [picard, pow_zero, one_mul] using hcenter
    | succ k ih =>
      calc
        ‖picard G z₀ (k + 2) - picard G z₀ (k + 1)‖
            = ‖G (picard G z₀ (k + 1)) - G (picard G z₀ k)‖ := rfl
        _ ≤ q * ‖picard G z₀ (k + 1) - picard G z₀ k‖ :=
          hlip _ (hu_mem (k + 1)) _ (hu_mem k)
        _ ≤ q * (q ^ k * η) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * η := by rw [pow_succ]; ring
  have hu_tele : ∀ k m : ℕ,
      ‖picard G z₀ (k + m) - picard G z₀ k‖ * (1 - q) ≤ (q ^ k - q ^ (k + m)) * η := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      have htri : ‖picard G z₀ (k + (m + 1)) - picard G z₀ k‖ ≤
          ‖picard G z₀ (k + m + 1) - picard G z₀ (k + m)‖ +
            ‖picard G z₀ (k + m) - picard G z₀ k‖ := by
        have heq : k + (m + 1) = k + m + 1 := Nat.add_assoc k m 1
        rw [heq]
        calc
          ‖picard G z₀ (k + m + 1) - picard G z₀ k‖
              = ‖(picard G z₀ (k + m + 1) - picard G z₀ (k + m)) +
                  (picard G z₀ (k + m) - picard G z₀ k)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖picard G z₀ (k + m + 1) - picard G z₀ (k + m)‖ +
                ‖picard G z₀ (k + m) - picard G z₀ k‖ := norm_add_le _ _
      have h1q : 0 ≤ 1 - q := by linarith
      have hstep_m : ‖picard G z₀ (k + m + 1) - picard G z₀ (k + m)‖ * (1 - q) ≤
          q ^ (k + m) * η * (1 - q) :=
        mul_le_mul_of_nonneg_right (hu_step (k + m)) h1q
      have hcomb : ‖picard G z₀ (k + (m + 1)) - picard G z₀ k‖ * (1 - q) ≤
          ‖picard G z₀ (k + m + 1) - picard G z₀ (k + m)‖ * (1 - q) +
            ‖picard G z₀ (k + m) - picard G z₀ k‖ * (1 - q) := by
        calc
          ‖picard G z₀ (k + (m + 1)) - picard G z₀ k‖ * (1 - q)
              ≤ (‖picard G z₀ (k + m + 1) - picard G z₀ (k + m)‖ +
                  ‖picard G z₀ (k + m) - picard G z₀ k‖) * (1 - q) :=
                mul_le_mul_of_nonneg_right htri h1q
          _ = ‖picard G z₀ (k + m + 1) - picard G z₀ (k + m)‖ * (1 - q) +
                ‖picard G z₀ (k + m) - picard G z₀ k‖ * (1 - q) := add_mul _ _ _
      have halg : q ^ (k + m) * η * (1 - q) + (q ^ k - q ^ (k + m)) * η =
          (q ^ k - q ^ (k + (m + 1))) * η := by
        have heq : k + (m + 1) = k + m + 1 := Nat.add_assoc k m 1
        rw [heq, pow_succ]
        ring
      linarith
  have hu_dist_le : ∀ k l : ℕ, k ≤ l →
      ‖picard G z₀ l - picard G z₀ k‖ * (1 - q) ≤ q ^ k * η := by
    intro k l hkl
    have h1 := hu_tele k (l - k)
    rw [Nat.add_sub_of_le hkl] at h1
    have hnonneg : 0 ≤ q ^ l * η := mul_nonneg (pow_nonneg hq0 l) hη
    have hexp : (q ^ k - q ^ l) * η = q ^ k * η - q ^ l * η := sub_mul _ _ _
    linarith
  have hu_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l → ‖picard G z₀ m - picard G z₀ l‖ < ε := by
    intro ε hε
    have h1q : 0 < 1 - q := by linarith
    obtain ⟨N, hN⟩ := exists_pow_mul_lt hq0 hq1 hη (mul_pos hε h1q)
    refine ⟨N, fun m hm l hl => ?_⟩
    have hmul_lt : ‖picard G z₀ m - picard G z₀ l‖ * (1 - q) < ε * (1 - q) := by
      by_cases hml : m ≤ l
      · have h1 := hu_dist_le m l hml
        rw [norm_sub_rev] at h1
        exact lt_of_le_of_lt h1 (hN m hm)
      · have hlm : l ≤ m := Nat.le_of_not_le hml
        have h1 := hu_dist_le l m hlm
        exact lt_of_le_of_lt h1 (hN l hl)
    exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt h1q)
  have hcoord : ∀ i : Fin n, ∃ L : ℝ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → |picard G z₀ k i - L| < ε := by
    intro i
    refine bounded_cauchy_real_converges (a := z₀ i - r) (b := z₀ i + r) ?_ ?_
    · intro k
      exact (mem_closedBall_iff_bounds hr).1 (hu_mem k) i
    · intro ε hε
      obtain ⟨N, hN⟩ := hu_cauchy ε hε
      refine ⟨N, fun m hm l hl => ?_⟩
      have h1 : |picard G z₀ m i - picard G z₀ l i| ≤ ‖picard G z₀ m - picard G z₀ l‖ := by
        have h :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg (picard G z₀ m - picard G z₀ l))).1 le_rfl i
        rwa [Pi.sub_apply, Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h1 (hN m hm l hl)
  let z : Fin n → ℝ := fun i => Classical.choose (hcoord i)
  have hz_coord : ∀ i : Fin n, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → |picard G z₀ k i - z i| < ε :=
    fun i => Classical.choose_spec (hcoord i)
  have hz_lim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ‖picard G z₀ k - z‖ ≤ ε := by
    intro ε hε
    let Ni : Fin n → ℕ := fun i => Classical.choose (hz_coord i ε hε)
    have hNi : ∀ i : Fin n, ∀ k : ℕ, Ni i ≤ k → |picard G z₀ k i - z i| < ε :=
      fun i => Classical.choose_spec (hz_coord i ε hε)
    refine ⟨Finset.univ.sup Ni, fun k hk => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (le_of_lt hε)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hsup : Ni i ≤ Finset.univ.sup Ni := Finset.le_sup (Finset.mem_univ i)
    exact le_of_lt (hNi i k (le_trans hsup hk))
  have hz_mem : z ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    have hpos : 0 < ‖z - z₀‖ - r := by linarith
    obtain ⟨N, hN⟩ := hz_lim ((‖z - z₀‖ - r) / 2) (by linarith)
    have h1 : ‖picard G z₀ N - z‖ ≤ (‖z - z₀‖ - r) / 2 := hN N le_rfl
    have h2 : ‖picard G z₀ N - z₀‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hu_mem N
    have htri : ‖z - z₀‖ ≤ ‖z - picard G z₀ N‖ + ‖picard G z₀ N - z₀‖ := by
      calc
        ‖z - z₀‖ = ‖(z - picard G z₀ N) + (picard G z₀ N - z₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - picard G z₀ N‖ + ‖picard G z₀ N - z₀‖ := norm_add_le _ _
    rw [norm_sub_rev] at h1
    linarith
  have hz_fix : G z = z := by
    by_contra hne
    have hpos : 0 < ‖G z - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := hz_lim (‖G z - z‖ / 4) (by linarith)
    have h1 : ‖picard G z₀ N - z‖ ≤ ‖G z - z‖ / 4 := hN N le_rfl
    have h2 : ‖picard G z₀ (N + 1) - z‖ ≤ ‖G z - z‖ / 4 := hN (N + 1) (Nat.le_succ N)
    have hlipN : ‖G z - G (picard G z₀ N)‖ ≤ q * ‖z - picard G z₀ N‖ :=
      hlip z hz_mem (picard G z₀ N) (hu_mem N)
    have hq_le : q * ‖z - picard G z₀ N‖ ≤ 1 * ‖z - picard G z₀ N‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hq1) (norm_nonneg _)
    have htri : ‖G z - z‖ ≤ ‖G z - G (picard G z₀ N)‖ + ‖picard G z₀ (N + 1) - z‖ := by
      calc
        ‖G z - z‖ = ‖(G z - G (picard G z₀ N)) + (picard G z₀ (N + 1) - z)‖ := by
          change ‖G z - z‖ = ‖(G z - G (picard G z₀ N)) + (G (picard G z₀ N) - z)‖
          rw [sub_add_sub_cancel]
        _ ≤ ‖G z - G (picard G z₀ N)‖ + ‖picard G z₀ (N + 1) - z‖ := norm_add_le _ _
    rw [norm_sub_rev] at h1
    linarith
  refine ⟨z, ⟨hz_mem, hz_fix⟩, ?_⟩
  rintro w ⟨hw_mem, hw_fix⟩
  have h1 : ‖w - z‖ ≤ q * ‖w - z‖ := by
    calc
      ‖w - z‖ = ‖G w - G z‖ := by rw [hw_fix, hz_fix]
      _ ≤ q * ‖w - z‖ := hlip w hw_mem z hz_mem
  have h2 : (1 - q) * ‖w - z‖ ≤ 0 := by
    have : (1 - q) * ‖w - z‖ = ‖w - z‖ - q * ‖w - z‖ := by ring
    linarith
  have h3 : ‖w - z‖ ≤ 0 := by
    by_contra hpos
    have hlt : 0 < (1 - q) * ‖w - z‖ := mul_pos (by linarith) (by linarith)
    linarith
  have h4 : ‖w - z‖ = 0 := le_antisymm h3 (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- Existence and uniqueness of a fixed point of `G` in `Metric.closedBall z₀ r` from
pointwise center enclosure and a uniform row-sum bound on coordinatewise Fréchet derivatives. -/
theorem existsUnique_fixedPoint_closedBall_of_coordDeriv {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η)
    (hderiv : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => G x i) (rowCLM (DG z i)) (Metric.closedBall z₀ r) z)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  have hcenter_norm : ‖G z₀ - z₀‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hcenter i
  have hlip := lipschitz_of_coordDeriv_rowSum_le (convex_closedBall_pi z₀ r) hq0 hderiv hrow
  exact existsUnique_fixedPoint_closedBall_of_lipschitz hr hη hq0 hq1 hstep hcenter_norm hlip

/-- Existence and uniqueness of a fixed point of `G` in `Metric.closedBall z₀ r` from
pointwise center enclosure and a uniform row-sum bound on the Fréchet derivative matrix. -/
theorem existsUnique_fixedPoint_closedBall {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η)
    (hderiv : ∀ z ∈ Metric.closedBall z₀ r,
      HasFDerivWithinAt G (mulVecCLM (DG z)) (Metric.closedBall z₀ r) z)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  refine existsUnique_fixedPoint_closedBall_of_coordDeriv hr hη hq0 hq1 hstep hcenter ?_ hrow
  intro z hz i
  have hcomp : HasFDerivWithinAt ((coordCLM i) ∘ G)
      ((coordCLM i).comp (mulVecCLM (DG z))) (Metric.closedBall z₀ r) z :=
    HasFDerivAt.comp_hasFDerivWithinAt (x := z) (coordCLM i).hasFDerivAt (hderiv z hz)
  have hclm : (coordCLM i).comp (mulVecCLM (DG z)) = rowCLM (DG z i) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [hclm] at hcomp
  exact hcomp

/-- Interval-enclosure version of `existsUnique_fixedPoint_closedBall_of_coordDeriv`: takes
explicit lower/upper bounds enclosing `G z₀` and enclosing `DG z` uniformly over the box. -/
theorem existsUnique_fixedPoint_closedBall_of_intervalEnclosure {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ gLo gHi : Fin n → ℝ}
    {dLo dHi : Fin n → Fin n → ℝ}
    {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hg_enc : ∀ i : Fin n, gLo i ≤ G z₀ i ∧ G z₀ i ≤ gHi i)
    (hg_bound : ∀ i : Fin n, z₀ i - η ≤ gLo i ∧ gHi i ≤ z₀ i + η)
    (hderiv : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => G x i) (rowCLM (DG z i)) (Metric.closedBall z₀ r) z)
    (hd_enc : ∀ z ∈ Metric.closedBall z₀ r, ∀ i j : Fin n,
      dLo i j ≤ DG z i j ∧ DG z i j ≤ dHi i j)
    (hd_row : ∀ i : Fin n, ∑ j : Fin n, max |dLo i j| |dHi i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ G z = z := by
  have hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η := by
    intro i
    have h1 := hg_enc i
    have h2 := hg_bound i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG z i j| ≤ q := by
    intro z hz i
    calc
      ∑ j : Fin n, |DG z i j|
          ≤ ∑ j : Fin n, max |dLo i j| |dHi i j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hij := hd_enc z hz i j
            exact abs_le_max_abs_of_mem_Icc hij.1 hij.2
      _ ≤ q := hd_row i
  exact existsUnique_fixedPoint_closedBall_of_coordDeriv hr hη hq0 hq1 hstep hcenter hderiv hrow

/-- A posteriori sharpened radius bound `‖z - z₀‖ ≤ η / (1 - q)` for any fixed point in the box. -/
theorem fixedPoint_norm_sub_center_le {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {DG : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {z₀ z : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : ∀ i : Fin n, |G z₀ i - z₀ i| ≤ η)
    (hderiv : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun y => G y i) (rowCLM (DG x i)) (Metric.closedBall z₀ r) x)
    (hrow : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n, ∑ j : Fin n, |DG x i j| ≤ q)
    (hz_mem : z ∈ Metric.closedBall z₀ r) (hz_fix : G z = z) :
    ‖z - z₀‖ ≤ η / (1 - q) := by
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_self]
    exact hr
  have hlip := lipschitz_of_coordDeriv_rowSum_le (convex_closedBall_pi z₀ r) hq0 hderiv hrow
  have hG0 : ‖G z₀ - z₀‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hcenter i
  have htri : ‖z - z₀‖ ≤ ‖G z - G z₀‖ + ‖G z₀ - z₀‖ := by
    calc
      ‖z - z₀‖ = ‖(G z - G z₀) + (G z₀ - z₀)‖ := by rw [hz_fix, sub_add_sub_cancel]
      _ ≤ ‖G z - G z₀‖ + ‖G z₀ - z₀‖ := norm_add_le _ _
  have hq_bound : ‖G z - G z₀‖ ≤ q * ‖z - z₀‖ := hlip z hz_mem z₀ hz₀
  have h1q : 0 < 1 - q := by linarith
  have hmul : ‖z - z₀‖ * (1 - q) ≤ (η / (1 - q)) * (1 - q) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (ne_of_gt h1q), mul_one]
    have hexp : ‖z - z₀‖ * (1 - q) = ‖z - z₀‖ - q * ‖z - z₀‖ := by ring
    linarith
  exact le_of_mul_le_mul_right hmul h1q

/-- If `‖I - R * J‖_∞ ≤ q < 1`, then `R` acts injectively on `Fin n → ℝ`. -/
theorem mulVec_injective_of_defect_rowSum_lt_one {n : ℕ}
    {R J : Fin n → Fin n → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |defectMatrix R J i j| ≤ q) :
    ∀ v : Fin n → ℝ, (∀ i : Fin n, ∑ j : Fin n, R i j * v j = 0) → v = 0 := by
  let E : Fin n → Fin n → ℝ := defectMatrix R J
  have h1q : 0 < 1 - q := by linarith
  let rad : ℝ := 1 / (1 - q)
  have hrad : 0 ≤ rad := div_nonneg zero_le_one (le_of_lt h1q)
  have hstep : 1 + q * rad ≤ rad := by
    have heq : 1 + q * rad = rad := by
      dsimp only [rad]
      calc
        1 + q * (1 / (1 - q)) = (1 - q) / (1 - q) + q / (1 - q) := by
          rw [div_self (ne_of_gt h1q), mul_one_div]
        _ = (1 - q + q) / (1 - q) := (add_div (1 - q) q (1 - q)).symm
        _ = 1 / (1 - q) := by congr 1; ring
    exact le_of_eq heq
  have hcol : ∀ j₀ : Fin n,
      ∃ b : Fin n → ℝ, ∀ i : Fin n,
        ∑ j : Fin n, (∑ k : Fin n, R i k * J k j) * b j = if i = j₀ then 1 else 0 := by
    intro j₀
    let ej : Fin n → ℝ := fun i => if i = j₀ then 1 else 0
    let T : (Fin n → ℝ) → (Fin n → ℝ) := fun v i => ej i + ∑ j : Fin n, E i j * v j
    have hcenter : ‖T 0 - 0‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
      have hTi : T 0 i = ej i := by
        simp only [T, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hTi]
      by_cases hi : i = j₀ <;> simp [ej, hi]
    have hlip : ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) rad,
        ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) rad, ‖T x - T y‖ ≤ q * ‖x - y‖ := by
      intro x _ y _
      have hdiff : T x - T y = fun i => ∑ j : Fin n, E i j * (x - y) j := by
        ext i
        simp only [T, Pi.sub_apply]
        have hcancel : ej i + (∑ j : Fin n, E i j * x j) - (ej i + ∑ j : Fin n, E i j * y j) =
            (∑ j : Fin n, E i j * x j) - ∑ j : Fin n, E i j * y j := by ring
        rw [hcancel, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff]
      exact norm_mulVec_le_of_rowSum_le hq0 hrow (x - y)
    obtain ⟨b, ⟨_, hb_fix⟩, _⟩ :=
      existsUnique_fixedPoint_closedBall_of_lipschitz hrad zero_le_one hq0 hq1 hstep hcenter hlip
    refine ⟨b, fun i => ?_⟩
    have hi := congrFun hb_fix i
    dsimp only [T, E, defectMatrix] at hi
    have hdiag : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * b j = b i := by
      have hcongr : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * b j =
          ∑ j : Fin n, if i = j then b j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    have hsplit :
        ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, R i k * J k j) * b j =
          (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * b j) -
            ∑ j : Fin n, (∑ k : Fin n, R i k * J k j) * b j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hdiag] at hi
    dsimp only [ej] at hi
    linarith
  let Rmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of R
  let Jmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of J
  let Bmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Classical.choose (hcol j) i
  have hmul : Rmat * (Jmat * Bmat) = 1 := by
    rw [← mul_assoc]
    apply Matrix.ext
    intro i j₀
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hspec := Classical.choose_spec (hcol j₀) i
    calc
      ∑ j : Fin n, (Rmat * Jmat) i j * Bmat j j₀
          = ∑ j : Fin n, (∑ k : Fin n, R i k * J k j) * Classical.choose (hcol j₀) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_apply]
            rfl
      _ = if i = j₀ then 1 else 0 := hspec
  have hleft : (Jmat * Bmat) * Rmat = 1 := by
    rw [mul_eq_one_comm] at hmul
    exact hmul
  let S : Fin n → Fin n → ℝ := fun i j => (Jmat * Bmat) i j
  have hS : ∀ i j : Fin n, ∑ k : Fin n, S i k * R k j = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hleft
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  intro v hv
  ext i
  calc
    v i = ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j := by
      have hcongr : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j =
          ∑ j : Fin n, if i = j then v j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    _ = ∑ j : Fin n, (∑ k : Fin n, S i k * R k j) * v j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hS i j]
    _ = ∑ j : Fin n, ∑ k : Fin n, S i k * (R k j * v j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ j : Fin n, S i k * (R k j * v j) := Finset.sum_comm
    _ = ∑ k : Fin n, S i k * (∑ j : Fin n, R k j * v j) := by
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ k : Fin n, S i k * 0 := by
      refine Finset.sum_congr rfl fun k _ => by rw [hv k]
    _ = 0 := by simp

/-- Existence and uniqueness of a zero of `F` in `Metric.closedBall z₀ r` via the preconditioned
map `z ↦ z - R * F(z)` using coordinatewise Fréchet derivatives. Invertibility of `R` is deduced
from the defect row-sum bound `q < 1`. -/
theorem existsUnique_zero_closedBall_preconditioned_of_coordDeriv {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η)
    (hFderiv : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => F x i) (rowCLM (JF z i)) (Metric.closedBall z₀ r) z)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |defectMatrix R (JF z) i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ F z = 0 := by
  have hcenter : ∀ i : Fin n, |precondMap R F z₀ i - z₀ i| ≤ η := by
    intro i
    have hsub : precondMap R F z₀ i - z₀ i = -(∑ j : Fin n, R i j * F z₀ j) := by
      dsimp only [precondMap]
      ring
    rw [hsub, abs_neg]
    exact hres i
  have hGderiv : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => precondMap R F x i)
        (rowCLM (defectMatrix R (JF z) i)) (Metric.closedBall z₀ r) z :=
    fun z hz i => hasFDerivWithinAt_precondMap_coord (hFderiv z hz) i
  obtain ⟨z, ⟨hz_mem, hz_fix⟩, hz_uniq⟩ :=
    existsUnique_fixedPoint_closedBall_of_coordDeriv hr hη hq0 hq1 hstep hcenter hGderiv hrow
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_self]
    exact hr
  have hRFz : ∀ i : Fin n, ∑ j : Fin n, R i j * F z j = 0 := by
    intro i
    have hi := congrFun hz_fix i
    dsimp only [precondMap] at hi
    linarith
  have hFz : F z = 0 :=
    mulVec_injective_of_defect_rowSum_lt_one hq0 hq1 (hrow z₀ hz₀) (F z) hRFz
  refine ⟨z, ⟨hz_mem, hFz⟩, ?_⟩
  rintro w ⟨hw_mem, hw0⟩
  have hw_fix : precondMap R F w = w := by
    ext i
    dsimp only [precondMap]
    simp [hw0]
  exact hz_uniq w ⟨hw_mem, hw_fix⟩

/-- Existence and uniqueness of a zero of `F` in `Metric.closedBall z₀ r` via the preconditioned
map `z ↦ z - R * F(z)` using vector-valued Fréchet derivatives. -/
theorem existsUnique_zero_closedBall_preconditioned {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η)
    (hFderiv : ∀ z ∈ Metric.closedBall z₀ r,
      HasFDerivWithinAt F (mulVecCLM (JF z)) (Metric.closedBall z₀ r) z)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |defectMatrix R (JF z) i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ F z = 0 := by
  refine existsUnique_zero_closedBall_preconditioned_of_coordDeriv
    hr hη hq0 hq1 hstep hres ?_ hrow
  intro z hz i
  have hcomp : HasFDerivWithinAt ((coordCLM i) ∘ F)
      ((coordCLM i).comp (mulVecCLM (JF z))) (Metric.closedBall z₀ r) z :=
    HasFDerivAt.comp_hasFDerivWithinAt (x := z) (coordCLM i).hasFDerivAt (hFderiv z hz)
  have hclm : (coordCLM i).comp (mulVecCLM (JF z)) = rowCLM (JF z i) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [hclm] at hcomp
  exact hcomp

/-- Concrete interval-enclosure version of
`existsUnique_zero_closedBall_preconditioned_of_coordDeriv`: takes explicit lower/upper bounds
enclosing `R * F(z₀)` and enclosing `I - R * J_F(z)` uniformly on `Metric.closedBall z₀ r`. -/
theorem existsUnique_zero_closedBall_preconditioned_of_intervalEnclosure {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ resLo resHi : Fin n → ℝ}
    {defLo defHi : Fin n → Fin n → ℝ}
    {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres_enc : ∀ i : Fin n,
      resLo i ≤ (∑ j : Fin n, R i j * F z₀ j) ∧ (∑ j : Fin n, R i j * F z₀ j) ≤ resHi i)
    (hres_bound : ∀ i : Fin n, max |resLo i| |resHi i| ≤ η)
    (hFderiv : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun x => F x i) (rowCLM (JF z i)) (Metric.closedBall z₀ r) z)
    (hdef_enc : ∀ z ∈ Metric.closedBall z₀ r, ∀ i j : Fin n,
      defLo i j ≤ defectMatrix R (JF z) i j ∧ defectMatrix R (JF z) i j ≤ defHi i j)
    (hdef_row : ∀ i : Fin n, ∑ j : Fin n, max |defLo i j| |defHi i j| ≤ q) :
    ∃! z : Fin n → ℝ, z ∈ Metric.closedBall z₀ r ∧ F z = 0 := by
  have hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η := by
    intro i
    have h1 := hres_enc i
    exact le_trans (abs_le_max_abs_of_mem_Icc h1.1 h1.2) (hres_bound i)
  have hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |defectMatrix R (JF z) i j| ≤ q := by
    intro z hz i
    calc
      ∑ j : Fin n, |defectMatrix R (JF z) i j|
          ≤ ∑ j : Fin n, max |defLo i j| |defHi i j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hij := hdef_enc z hz i j
            exact abs_le_max_abs_of_mem_Icc hij.1 hij.2
      _ ≤ q := hdef_row i
  exact existsUnique_zero_closedBall_preconditioned_of_coordDeriv
    hr hη hq0 hq1 hstep hres hFderiv hrow

/-- A posteriori sharpened radius bound `‖z - z₀‖ ≤ η / (1 - q)` for any root of `F` in the box. -/
theorem zero_norm_sub_center_le_preconditioned {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {JF : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {R : Fin n → Fin n → ℝ}
    {z₀ z : Fin n → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hres : ∀ i : Fin n, |∑ j : Fin n, R i j * F z₀ j| ≤ η)
    (hFderiv : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun y => F y i) (rowCLM (JF x i)) (Metric.closedBall z₀ r) x)
    (hrow : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      ∑ j : Fin n, |defectMatrix R (JF x) i j| ≤ q)
    (hz_mem : z ∈ Metric.closedBall z₀ r) (hz0 : F z = 0) :
    ‖z - z₀‖ ≤ η / (1 - q) := by
  have hcenter : ∀ i : Fin n, |precondMap R F z₀ i - z₀ i| ≤ η := by
    intro i
    have hsub : precondMap R F z₀ i - z₀ i = -(∑ j : Fin n, R i j * F z₀ j) := by
      dsimp only [precondMap]
      ring
    rw [hsub, abs_neg]
    exact hres i
  have hGderiv : ∀ x ∈ Metric.closedBall z₀ r, ∀ i : Fin n,
      HasFDerivWithinAt (fun y => precondMap R F y i)
        (rowCLM (defectMatrix R (JF x) i)) (Metric.closedBall z₀ r) x :=
    fun x hx i => hasFDerivWithinAt_precondMap_coord (hFderiv x hx) i
  have hz_fix : precondMap R F z = z := by
    ext i
    dsimp only [precondMap]
    simp [hz0]
  exact fixedPoint_norm_sub_center_le hr hη hq0 hq1 hcenter hGderiv hrow hz_mem hz_fix

end BoxContraction

end

end Papers.other_five_squarings
