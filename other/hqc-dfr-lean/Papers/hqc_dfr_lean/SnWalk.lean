module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.hqc_dfr_lean.CodeGeometry
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SnWalk: Exact `S_n`-Symmetric Correlated-Weight Model & Hypergeometric XOR Transition

Formalizes the exact `S_n`-symmetric correlated-weight model `Z = U_1 + ... + U_S + E` via
exact finite uniform expectations (`unifSphereExp`, `snWalkExp`, `snWalkProb`), proving
`S_n`-invariance, exact weight conditioning (`snWalkExp_eq_weight_decomp`), and exact
Hypergeometric XOR step transition (`unifSphereExp_xor_weight`).
-/

@[expose] public section

namespace Papers.hqc_dfr_lean

open scoped BigOperators

/-! ### Part 1: Uniform Weight Spheres & Exact `S_n`-Symmetric Correlated-Weight Model -/

/-- Binary vectors of length `n`. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- Support of a binary vector `v : Vec n` as a `Finset (Fin n)`. -/
def vecSupp {n : ℕ} (v : Vec n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Indicator vector of a subset `S ⊆ Fin n`. -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ S then 1 else 0

lemma vecSupp_card {n : ℕ} (v : Vec n) : (vecSupp v).card = hammingWeight v := rfl

lemma vecSupp_indVec {n : ℕ} (S : Finset (Fin n)) : vecSupp (indVec S) = S := by
  ext i
  rw [vecSupp, Finset.mem_filter]
  by_cases hi : i ∈ S <;> simp [indVec, hi]

lemma indVec_vecSupp {n : ℕ} (v : Vec n) : indVec (vecSupp v) = v := by
  funext i
  simp only [indVec, vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (v i) with h | h <;> simp [h]

/-- Exact sphere of binary vectors of length `n` and Hamming weight `k`. -/
def weightSphere (n k : ℕ) : Finset (Vec n) :=
  Finset.univ.filter (fun v => hammingWeight v = k)

lemma weightSphere_card (n k : ℕ) : (weightSphere n k).card = Nat.choose n k := by
  have hbij : (weightSphere n k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun v _ => vecSupp v) ?_ ?_ ?_
    · intro v hv
      simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro v₁ _ v₂ _ h
      rw [← indVec_vecSupp v₁, ← indVec_vecSupp v₂, h]
    · intro S hS
      refine ⟨indVec S, ?_, vecSupp_indVec S⟩
      rw [weightSphere, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← vecSupp_card, vecSupp_indVec]
      exact (Finset.mem_powersetCard.mp hS).2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact uniform expectation over `weightSphere n k`. -/
noncomputable def unifSphereExp (n k : ℕ) (f : Vec n → ℝ) : ℝ :=
  (∑ v ∈ weightSphere n k, f v) / (Nat.choose n k : ℝ)

lemma unifSphereExp_nonneg {n k : ℕ} {f : Vec n → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ unifSphereExp n k f :=
  div_nonneg (Finset.sum_nonneg fun v _ => hf v) (Nat.cast_nonneg _)

lemma unifSphereExp_mono {n k : ℕ} {f g : Vec n → ℝ} (hfg : ∀ v, f v ≤ g v) :
    unifSphereExp n k f ≤ unifSphereExp n k g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hfg v) (Nat.cast_nonneg _)

lemma unifSphereExp_const {n k : ℕ} (hk : k ≤ n) (c : ℝ) :
    unifSphereExp n k (fun _ => c) = c := by
  unfold unifSphereExp
  rw [Finset.sum_const, weightSphere_card, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  exact mul_div_cancel_left₀ c hpos.ne'

lemma unifSphereExp_const_mul (n k : ℕ) (c : ℝ) (f : Vec n → ℝ) :
    unifSphereExp n k (fun v => c * f v) = c * unifSphereExp n k f := by
  unfold unifSphereExp
  rw [← Finset.mul_sum, mul_div_assoc]

lemma unifSphereExp_add (n k : ℕ) (f g : Vec n → ℝ) :
    unifSphereExp n k (fun v => f v + g v) = unifSphereExp n k f + unifSphereExp n k g := by
  unfold unifSphereExp
  rw [Finset.sum_add_distrib, add_div]

lemma unifSphereExp_sum {ι : Type*} (n k : ℕ) (s : Finset ι) (f : ι → Vec n → ℝ) :
    unifSphereExp n k (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, unifSphereExp n k (f i) := by
  unfold unifSphereExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma hammingWeight_comp_perm {n : ℕ} (v : Vec n) (π : Equiv.Perm (Fin n)) :
    hammingWeight (v ∘ π) = hammingWeight v := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

lemma unifSphereExp_perm_inv (n k : ℕ) (π : Equiv.Perm (Fin n)) (f : Vec n → ℝ) :
    unifSphereExp n k (fun v => f (v ∘ π)) = unifSphereExp n k f := by
  unfold unifSphereExp
  congr 1
  refine Finset.sum_bij (fun v _ => v ∘ π) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hammingWeight_comp_perm, hv]
  · intro v₁ _ v₂ _ h
    funext i
    have := congrFun h (π.symm i)
    simpa [Function.comp_apply] using this
  · intro w hw
    refine ⟨w ∘ π.symm, ?_, by funext i; simp⟩
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hammingWeight_comp_perm, hw]

/-- Exact expectation of `f(E + U_1 + ... + U_s)` in the `S_n`-symmetric correlated-weight
model where `E ~ Unif(S_we)` and `U_1, ..., U_s ~ i.i.d. Unif(S_w)`. -/
noncomputable def snWalkExp (n w we : ℕ) : ℕ → (Vec n → ℝ) → ℝ
  | 0, f => unifSphereExp n we f
  | s + 1, f => snWalkExp n w we s (fun z => unifSphereExp n w (fun u => f (z + u)))

/-- Exact probability mass function of the `s`-step `S_n`-symmetric correlated-weight walk. -/
noncomputable def snWalkProb (n w we s : ℕ) (v : Vec n) : ℝ :=
  snWalkExp n w we s (fun z => if z = v then 1 else 0)

/-- Exact total-weight distribution `Pr[wt(Z_s) = T]` of the `S_n`-symmetric walk. -/
noncomputable def snWalkWeightProb (n w we s T : ℕ) : ℝ :=
  snWalkExp n w we s (fun z => if hammingWeight z = T then 1 else 0)

/-- Exact upper tail probability `Pr[wt(Z_s) >= T]` of the `S_n`-symmetric walk. -/
noncomputable def snWalkTailProb (n w we s T : ℕ) : ℝ :=
  snWalkExp n w we s (fun z => if T ≤ hammingWeight z then 1 else 0)

lemma snWalkExp_nonneg {n w we : ℕ} : ∀ (s : ℕ) {f : Vec n → ℝ}, (∀ v, 0 ≤ f v) →
    0 ≤ snWalkExp n w we s f
  | 0, _, hf => unifSphereExp_nonneg hf
  | s + 1, _, hf => snWalkExp_nonneg s (fun _ => unifSphereExp_nonneg fun _ => hf _)

lemma snWalkExp_mono {n w we : ℕ} : ∀ (s : ℕ) {f g : Vec n → ℝ}, (∀ v, f v ≤ g v) →
    snWalkExp n w we s f ≤ snWalkExp n w we s g
  | 0, _, _, hfg => unifSphereExp_mono hfg
  | s + 1, _, _, hfg => snWalkExp_mono s (fun _ => unifSphereExp_mono fun _ => hfg _)

lemma snWalkExp_const_mul {n w we : ℕ} : ∀ (s : ℕ) (c : ℝ) (f : Vec n → ℝ),
    snWalkExp n w we s (fun v => c * f v) = c * snWalkExp n w we s f
  | 0, c, f => unifSphereExp_const_mul n we c f
  | s + 1, c, f => by
    unfold snWalkExp
    have h : (fun z => unifSphereExp n w (fun u => c * f (z + u))) =
        fun z => c * unifSphereExp n w (fun u => f (z + u)) :=
      funext fun z => unifSphereExp_const_mul n w c (fun u => f (z + u))
    rw [h, snWalkExp_const_mul s]

lemma snWalkExp_sum {ι : Type*} {n w we : ℕ} : ∀ (s : ℕ) (t : Finset ι) (f : ι → Vec n → ℝ),
    snWalkExp n w we s (fun v => ∑ i ∈ t, f i v) = ∑ i ∈ t, snWalkExp n w we s (f i)
  | 0, t, f => unifSphereExp_sum n we t f
  | s + 1, t, f => by
    unfold snWalkExp
    have h : (fun z => unifSphereExp n w (fun u => ∑ i ∈ t, f i (z + u))) =
        fun z => ∑ i ∈ t, unifSphereExp n w (fun u => f i (z + u)) :=
      funext fun z => unifSphereExp_sum n w t (fun i u => f i (z + u))
    rw [h, snWalkExp_sum s]

lemma snWalkProb_nonneg (n w we s : ℕ) (v : Vec n) : 0 ≤ snWalkProb n w we s v :=
  snWalkExp_nonneg s (fun _ => by split_ifs <;> norm_num)

lemma snWalkExp_eq_sum_prob (n w we s : ℕ) (f : Vec n → ℝ) :
    snWalkExp n w we s f = ∑ v : Vec n, snWalkProb n w we s v * f v := by
  have hrep : f = fun z => ∑ v : Vec n, f v * (if z = v then (1 : ℝ) else 0) := by
    funext z
    rw [Finset.sum_eq_single z]
    · simp
    · intro v _ hvz; simp [Ne.symm hvz]
    · intro h; exact absurd (Finset.mem_univ z) h
  conv_lhs => rw [hrep]
  rw [snWalkExp_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [snWalkExp_const_mul, mul_comm]; rfl

lemma snWalkExp_perm_inv (n w we : ℕ) (π : Equiv.Perm (Fin n)) : ∀ (s : ℕ) (f : Vec n → ℝ),
    snWalkExp n w we s (fun v => f (v ∘ π)) = snWalkExp n w we s f
  | 0, f => unifSphereExp_perm_inv n we π f
  | s + 1, f => by
    unfold snWalkExp
    have h1 : (fun z : Vec n => unifSphereExp n w (fun u => f ((z + u) ∘ π))) =
        fun z : Vec n => unifSphereExp n w (fun u => f (z ∘ π + u)) := by
      funext z
      have hcomp : (fun u : Vec n => f ((z + u) ∘ π)) = fun u => f (z ∘ π + u ∘ π) := by
        funext u; congr 1
      rw [hcomp]
      exact unifSphereExp_perm_inv n w π (fun u => f (z ∘ π + u))
    rw [h1]
    exact snWalkExp_perm_inv n w we π s (fun z => unifSphereExp n w (fun u => f (z + u)))

/-- Orbit-stabilizer averaging: averaging `f(z ∘ π)` over `π ∈ S_n` yields
`unifSphereExp n (wt z) f`. -/
lemma avg_perm_eq_unifSphereExp {n : ℕ} (z : Vec n) (f : Vec n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ) =
      unifSphereExp n (hammingWeight z) f := by
  set T := hammingWeight z
  have hmaps : ∀ π : Equiv.Perm (Fin n), z ∘ π ∈ weightSphere n T := fun π => by
    simp only [weightSphere, Finset.mem_filter, Finset.mem_univ, true_and,
      hammingWeight_comp_perm, T]
  let stab : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => z ∘ σ = z)
  have hfiber_eq : ∀ v ∈ weightSphere n T,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => z ∘ π = v)).card = stab.card := by
    intro v hv
    have hv_wt : (vecSupp v).card = (vecSupp z).card := by
      simpa [weightSphere, vecSupp_card, T] using hv
    have hcompl_wt : (vecSupp v)ᶜ.card = (vecSupp z)ᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hv_wt]
    let e1 : vecSupp v ≃ vecSupp z := Fintype.equivOfCardEq (by simp [hv_wt])
    let e2 : ↥((vecSupp v)ᶜ) ≃ ↥((vecSupp z)ᶜ) := Fintype.equivOfCardEq (by simp [hv_wt])
    let π0 : Equiv.Perm (Fin n) :=
      Equiv.ofBijective
        (fun i =>
          if hi : i ∈ vecSupp v then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1)
        (by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
          intro i j hij
          dsimp only at hij
          split_ifs at hij with hi hj hj
          · have : (⟨i, hi⟩ : vecSupp v) = ⟨j, hj⟩ := e1.injective (Subtype.ext hij)
            exact congrArg Subtype.val this
          · exfalso
            have hm1 : (e1 ⟨i, hi⟩).1 ∈ vecSupp z := (e1 ⟨i, hi⟩).2
            have hm2 : (e2 ⟨j, Finset.mem_compl.mpr hj⟩).1 ∈ (vecSupp z)ᶜ :=
              (e2 ⟨j, Finset.mem_compl.mpr hj⟩).2
            rw [hij] at hm1
            exact (Finset.mem_compl.mp hm2) hm1
          · exfalso
            have hm1 : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∈ (vecSupp z)ᶜ :=
              (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
            have hm2 : (e1 ⟨j, hj⟩).1 ∈ vecSupp z := (e1 ⟨j, hj⟩).2
            rw [hij] at hm1
            exact (Finset.mem_compl.mp hm1) hm2
          · have : (⟨i, Finset.mem_compl.mpr hi⟩ : ↥((vecSupp v)ᶜ)) =
                ⟨j, Finset.mem_compl.mpr hj⟩ := e2.injective (Subtype.ext hij)
            exact congrArg Subtype.val this)
    have hπ0 : z ∘ π0 = v := by
      funext i
      change z (if hi : i ∈ vecSupp v then (e1 ⟨i, hi⟩).1
        else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1) = v i
      split_ifs with hi
      · have hz1 : z (e1 ⟨i, hi⟩).1 ≠ 0 := (Finset.mem_filter.mp (e1 ⟨i, hi⟩).2).2
        have hv1 : v i ≠ 0 := (Finset.mem_filter.mp hi).2
        rcases zmod2_cases (z (e1 ⟨i, hi⟩).1) with h1 | h1 <;>
          rcases zmod2_cases (v i) with h2 | h2 <;> simp_all
      · have hz0 : ¬ z (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ≠ 0 := by
          have := Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
          simpa [vecSupp] using this
        have hv0 : ¬ v i ≠ 0 := by simpa [vecSupp] using hi
        push Not at hz0 hv0
        rw [hz0, hv0]
    refine Finset.card_bij (fun π _ => π * π0⁻¹) ?_ ?_ ?_
    · intro π hπ
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext i
      have h1 : z (π (π0.symm i)) = v (π0.symm i) := congrFun hπ (π0.symm i)
      have h2 : z (π0 (π0.symm i)) = v (π0.symm i) := congrFun hπ0 (π0.symm i)
      simpa [Equiv.Perm.mul_apply, Function.comp_apply] using h1.trans h2.symm
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * π0, ?_, by simp⟩
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      have h1 : z (σ (π0 i)) = z (π0 i) := congrFun hσ (π0 i)
      have h2 : z (π0 i) = v i := congrFun hπ0 i
      simpa [Equiv.Perm.mul_apply, Function.comp_apply] using h1.trans h2
  have hsum_perm : (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) =
      (stab.card : ℝ) * ∑ v ∈ weightSphere n T, f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => z ∘ π)
      (fun π _ => hmaps π)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => z ∘ π = v),
        f (z ∘ π) = f v := fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq v hv]
  have hcard_eq : (Nat.factorial n : ℝ) = (stab.card : ℝ) * (Nat.choose n T : ℝ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => z ∘ π)
      (s := Finset.univ) (t := weightSphere n T) (fun π _ => hmaps π) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin] at h1
    rw [Finset.sum_congr rfl (fun v hv => hfiber_eq v hv), Finset.sum_const, smul_eq_mul,
      weightSphere_card, mul_comm] at h1
    exact_mod_cast h1.symm
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hstab_ne : (stab.card : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcard_eq; linarith
  rw [hsum_perm, hcard_eq, mul_div_mul_left _ _ hstab_ne]
  rfl

/-- **Exact Weight Conditioning Theorem for `S_n`-Symmetric Walk:**
Conditioned on `wt(Z_s) = T`, `Z_s` is EXACTLY uniform on `weightSphere n T`! -/
theorem snWalkExp_eq_weight_decomp (n w we s : ℕ) (f : Vec n → ℝ) :
    snWalkExp n w we s f =
      ∑ T ∈ Finset.range (n + 1), snWalkWeightProb n w we s T * unifSphereExp n T f := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have havg : snWalkExp n w we s f =
      snWalkExp n w we s
        (fun z => (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ)) := by
    have h1 : (∑ π : Equiv.Perm (Fin n), snWalkExp n w we s (fun z => f (z ∘ π))) =
        (Nat.factorial n : ℝ) * snWalkExp n w we s f := by
      simp_rw [snWalkExp_perm_inv]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_cancel_left₀ (snWalkExp n w we s f) hfac_pos.ne', ← h1, ← snWalkExp_sum]
    have hdiv : (fun z => (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ)) =
        fun z => (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f (z ∘ π) := by
      funext z; ring
    rw [hdiv, snWalkExp_const_mul, div_eq_inv_mul]
  rw [havg]
  have hstep : (fun z : Vec n => (∑ π : Equiv.Perm (Fin n), f (z ∘ π)) / (Nat.factorial n : ℝ)) =
      fun z : Vec n => ∑ T ∈ Finset.range (n + 1),
        unifSphereExp n T f * (if hammingWeight z = T then (1 : ℝ) else 0) := by
    funext z
    rw [avg_perm_eq_unifSphereExp]
    have hwt_lt : hammingWeight z < n + 1 := by
      have : hammingWeight z ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      simpa using Nat.lt_succ_of_le this
    rw [Finset.sum_eq_single (hammingWeight z)]
    · simp
    · intro T _ hT; simp [Ne.symm hT]
    · intro h; exact absurd (Finset.mem_range.mpr hwt_lt) h
  rw [hstep, snWalkExp_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [snWalkExp_const_mul, mul_comm]; rfl

/-! ### Part 2: Exact Hypergeometric Distribution & XOR Transition -/

/-- Exact Hypergeometric expectation `E[g(Hyp(n, k, w))]`. -/
noncomputable def hypExp (n k w : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (w + 1),
    ((Nat.choose k j * Nat.choose (n - k) (w - j) : ℕ) : ℝ) * g j) / (Nat.choose n w : ℝ)

/-- Exact Binomial PMF `C(w, j) * p^j * (1 - p)^(w - j)`. -/
noncomputable def binomPMF (w : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose w j : ℝ) * p ^ j * (1 - p) ^ (w - j)

/-- Exact Binomial expectation `E[g(Bin(w, p))]`. -/
noncomputable def binomExp (w : ℕ) (p : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (w + 1), binomPMF w p j * g j

lemma card_sphere_restrictedWeight {n k w j : ℕ} {z : Vec n} (hz : hammingWeight z = k)
    (hj : j ≤ w) :
    ((weightSphere n w).filter (fun u => restrictedWeight z u = j)).card =
      Nat.choose k j * Nat.choose (n - k) (w - j) := by
  have hbij : ((weightSphere n w).filter (fun u => restrictedWeight z u = j)).card =
      ((Finset.powersetCard j (vecSupp z)) ×ˢ (Finset.powersetCard (w - j) (vecSupp z)ᶜ)).card := by
    refine Finset.card_bij (fun u _ => (vecSupp u ∩ vecSupp z, vecSupp u \ vecSupp z)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, weightSphere, Finset.mem_univ, true_and] at hu
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hinter : (vecSupp u ∩ vecSupp z).card = j := by
        have : vecSupp u ∩ vecSupp z = Finset.univ.filter (fun i => z i ≠ 0 ∧ u i ≠ 0) := by
          ext i; simp only [Finset.mem_inter, vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [this]; exact hu.2
      have hsdiff : (vecSupp u \ vecSupp z).card = w - j := by
        have hadd := Finset.card_sdiff_add_card_inter (vecSupp u) (vecSupp z)
        have hwu : (vecSupp u).card = w := hu.1
        omega
      refine ⟨⟨Finset.inter_subset_right, hinter⟩, ⟨?_, hsdiff⟩⟩
      intro i hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · intro u₁ _ u₂ _ h
      simp only [Prod.mk.injEq] at h
      have hsupp : vecSupp u₁ = vecSupp u₂ := by
        rw [← Finset.sdiff_union_inter (vecSupp u₁) (vecSupp z),
          ← Finset.sdiff_union_inter (vecSupp u₂) (vecSupp z), h.1, h.2]
      rw [← indVec_vecSupp u₁, ← indVec_vecSupp u₂, hsupp]
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      obtain ⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩ := hAB
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB; exact (Finset.mem_compl.mp (hBsub hiB)) (hAsub hiA)
      refine ⟨indVec (A ∪ B), ?_, ?_⟩
      · simp only [Finset.mem_filter, weightSphere, Finset.mem_univ, true_and]
        constructor
        · rw [← vecSupp_card, vecSupp_indVec, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
          omega
        · have hinter : Finset.univ.filter (fun i => z i ≠ 0 ∧ indVec (A ∪ B) i ≠ 0) = A := by
            ext i
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, indVec]
            constructor
            · rintro ⟨hzi, hABi⟩
              have hmem : i ∈ A ∪ B := by by_contra hc; simp [hc] at hABi
              rcases Finset.mem_union.mp hmem with hiA | hiB
              · exact hiA
              · exfalso
                have hiz : i ∈ vecSupp z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
                exact (Finset.mem_compl.mp (hBsub hiB)) hiz
            · intro hiA
              exact ⟨(Finset.mem_filter.mp (hAsub hiA)).2, by simp [Finset.mem_union_left B hiA]⟩
          unfold restrictedWeight; rw [hinter, hAcard]
      · rw [vecSupp_indVec]
        ext i <;> simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        · constructor
          · rintro ⟨hiA | hiB, hiz⟩
            · exact hiA
            · exact absurd hiz (Finset.mem_compl.mp (hBsub hiB))
          · intro hiA; exact ⟨Or.inl hiA, hAsub hiA⟩
        · constructor
          · rintro ⟨hiA | hiB, hniz⟩
            · exact absurd (hAsub hiA) hniz
            · exact hiB
          · intro hiB; exact ⟨Or.inr hiB, Finset.mem_compl.mp (hBsub hiB)⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    vecSupp_card, hz, Finset.card_compl, vecSupp_card, hz, Fintype.card_fin]

/-- Exact Hypergeometric XOR step identity: for fixed `z` of weight `k`,
`E_{u ~ Unif(S_w)}[φ(wt(z + u))] = E_{K ~ Hyp(n, k, w)}[φ(k + w - 2*K)]`. -/
theorem unifSphereExp_xor_weight {n k w : ℕ} {z : Vec n} (hz : hammingWeight z = k)
    (φ : ℕ → ℝ) :
    unifSphereExp n w (fun u => φ (hammingWeight (z + u))) =
      hypExp n k w (fun j => φ (k + w - 2 * j)) := by
  unfold unifSphereExp hypExp
  congr 1
  have hmaps : ∀ u ∈ weightSphere n w, restrictedWeight z u ∈ Finset.range (w + 1) := by
    intro u hu
    have hwu : hammingWeight u = w := (Finset.mem_filter.mp hu).2
    have hle : restrictedWeight z u ≤ hammingWeight u :=
      Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => restrictedWeight z u) hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∀ u ∈ (weightSphere n w).filter (fun u => restrictedWeight z u = j),
      φ (hammingWeight (z + u)) = φ (k + w - 2 * j) := by
    intro u hu
    have hu1 := Finset.mem_filter.mp hu
    have hwu : hammingWeight u = w := (Finset.mem_filter.mp hu1.1).2
    have heq := hammingWeight_add_eq z u
    rw [hz, hwu, hu1.2] at heq
    congr 1; omega
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_sphere_restrictedWeight hz hj_le


end Papers.hqc_dfr_lean
