/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierMatrixConcentrationSites
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite coupling of all revelation stages. A site draws a censored
geometric first-arrival time independently of its permanent color tuple. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierMatrixConcentrationHistory
open Finset RandomColorOpenPath RandomColorVariance

variable {I Ω Γ : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

open Classical in
/-- Sitewise images of finite tuple laws. -/
@[expose] def imageLaw (P : Law I Ω) (f : I → Ω → Γ) : Law I Γ where
  p i y := ∑ x, if f i x=y then P.p i x else 0
  nonneg i y := sum_nonneg fun x _ => by split <;> simp [P.nonneg]
  total i := by rw [sum_comm]; simpa using P.total i

open Classical in
/-- The probability of an atom in a sitewise observation. -/
@[expose] def preimageMass (P : Law I Ω) (f : I → Ω → Γ) (σ : I → Γ) : ℝ :=
  ∑ τ : I → Ω, if (fun i => f i (τ i)) = σ then mass P τ else 0

open Classical in
/-- A sitewise observation of independent site tuples has the product of
the image laws, as an exact identity for the probability of each sample. -/
theorem image_mass (P : Law I Ω) (f : I → Ω → Γ) (σ : I → Γ) :
    preimageMass P f σ = mass (imageLaw P f) σ := by
  unfold preimageMass
  have fact (τ : I → Ω) :
      (∏ i, if f i (τ i)=σ i then P.p i (τ i) else 0) =
        if (fun i => f i (τ i))=σ then mass P τ else 0 := by
    by_cases h : ∀ i, f i (τ i)=σ i
    · simp [h,mass]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [ite_eq_right (show (fun i => f i (τ i)) ≠ σ from fun he => hi (congrFun he i))]
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp_rw [←fact]
  exact (prod_univ_sum (fun _ : I => (univ:Finset Ω))
    (fun i x => if f i x=σ i then P.p i x else 0)).symm

/-- Stages are numbered from zero. The final clock value J records a site
which has not arrived in the first J batches. -/
def clockWeight (θ : ℝ) (J : ℕ) (k : Fin (J + 1)) : ℝ :=
  if k.val=J then (1-θ)^J else θ*(1-θ)^k.val

private theorem early_mass (θ : ℝ) (J j : ℕ) (hj : j ≤ J) :
    (∑ k : Fin (J+1), if k.val<j then clockWeight θ J k else 0) = 1-(1-θ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let k₀ : Fin (J+1) := ⟨j,by omega⟩
    have plus (k : Fin (J+1)) :
        (if k.val<j+1 then clockWeight θ J k else 0) =
          (if k.val<j then clockWeight θ J k else 0) +
          (if k=k₀ then θ*(1-θ)^j else 0) := by
      by_cases less : k.val<j
      · have ne : k ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
        simp [less,show k.val<j+1 by omega,ne]
      · by_cases eq : k=k₀
        · subst k
          simp [k₀,clockWeight,show j ≠ J by omega]
        · have ne : k.val ≠ j := by intro h; exact eq (Fin.ext h)
          simp [less,show ¬k.val<j+1 by omega,eq]
    simp_rw [plus]
    rw [sum_add_distrib,ih (by omega)]
    simp [pow_succ]
    ring

theorem clock_total (θ : ℝ) (J : ℕ) : ∑ k : Fin (J+1),clockWeight θ J k = 1 := by
  let last := Fin.last J
  have split (k : Fin (J+1)) : clockWeight θ J k =
      (if k.val<J then clockWeight θ J k else 0) +
      (if k=last then (1-θ)^J else 0) := by
    by_cases h : k.val<J
    · have ne : k ≠ last := by rintro rfl; simp [last] at h
      simp [h,ne]
    · have e : k=last := Fin.ext (by have := k.isLt; change k.val=J; omega)
      subst k
      simp [last,clockWeight]
  conv_lhs => arg 2; ext k; rw [split k]
  rw [sum_add_distrib,early_mass θ J J le_rfl]
  simp

/-- The permanent tuple and its first-revelation time are independent at
each site, with arbitrary dependence among the components of the tuple. -/
@[expose] def clockLaw (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) (J : ℕ) :
    Law I (Fin (J+1) × Ω) where
  p i z := clockWeight θ J z.1 * P.p i z.2
  nonneg i z := by
    apply mul_nonneg _ (P.nonneg i _)
    unfold clockWeight
    have hz := sub_nonneg.mpr hi
    split <;> positivity
  total i := by
    simp only [Fintype.sum_prod_type,←mul_sum,P.total,mul_one,clock_total]

/-- Return the site value when its clock rang strictly before stage j. -/
@[expose] def observed {J : ℕ} (j : ℕ) (z : Fin (J + 1) × Ω) : Option Ω :=
  if z.1.val<j then some z.2 else none

omit [Fintype I] in
open Classical in
/-- Exact masked marginal at an arbitrary stage on the common clock space. -/
theorem observed_atom (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J j : ℕ} (hj : j ≤ J)
    (i : I) (x : Option Ω) :
    (imageLaw (clockLaw P lo hi J) (fun _ => observed j)).p i x =
      match x with
      | none => (1-θ)^j
      | some a => (1-(1-θ)^j)*P.p i a := by
  cases x with
  | none =>
    simp only [imageLaw,clockLaw,Fintype.sum_prod_type,observed]
    have term (k : Fin (J+1)) : (∑ a : Ω,
        if (if k.val<j then some a else none)=none then clockWeight θ J k*P.p i a else 0) =
        clockWeight θ J k - (if k.val<j then clockWeight θ J k else 0) := by
      by_cases e : k.val<j <;> simp [e,←mul_sum,P.total]
    simp_rw [term]
    rw [sum_sub_distrib,clock_total,early_mass θ J j hj]
    ring
  | some a =>
    simp only [imageLaw,clockLaw,Fintype.sum_prod_type,observed]
    have term (k : Fin (J+1)) : (∑ b : Ω,
        if (if k.val<j then some b else none)=some a then clockWeight θ J k * P.p i b else 0) =
        (if k.val<j then clockWeight θ J k else 0)*P.p i a := by
      by_cases e : k.val<j <;> simp [e]
    simp_rw [term]
    rw [←sum_mul,early_mass θ J j hj]

/-- Realized samples on a grid share the same underlying arrival times and
tuples. At each fixed stage their law is the independent masked tuple law. -/
theorem observed_sample_mass (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1)
    {J j : ℕ} (hj : j ≤ J) (σ : I → Option Ω) :
    preimageMass (clockLaw P lo hi J) (fun _ => observed j) σ =
      mass (maskedLaw P (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hi)
        (show 1-θ≤1 by linarith))) (sub_le_self (1:ℝ) (pow_nonneg (sub_nonneg.mpr hi) j))) σ := by
  rw [image_mass (clockLaw P lo hi J) (fun _ => observed j) σ]
  apply prod_congr rfl
  intro i _
  rw [observed_atom P lo hi hj]
  cases σ i <;> simp [maskedLaw]

/-- A full previous site history records its exact arrival time and tuple if
it has already appeared. No previous observation carries further information. -/
@[expose] def record {J : ℕ} (j : ℕ) (z : Fin (J + 1) × Ω) : Option (Fin (J+1) × Ω) :=
  if z.1.val<j then some z else none

/-- The new reveal at stage j. -/
@[expose] def newTuple {J : ℕ} (j : ℕ) (z : Fin (J + 1) × Ω) : Option Ω :=
  if z.1.val=j then some z.2 else none

open Classical in
/-- Conditional one-site law after an admissible previous record. An already
revealed site has the certain inactive outcome. -/
@[expose] def nextLaw (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J : ℕ}
    (r : I → Option (Fin (J + 1) × Ω)) : Law I (Option Ω) where
  p i x := if (r i).isNone then (maskedLaw P lo hi).p i x else if x.isNone then 1 else 0
  nonneg i x := by
    split
    · exact (maskedLaw P lo hi).nonneg i x
    · split <;> norm_num
  total i := by
    cases e : r i <;> simp [maskedLaw,Fintype.sum_option,←mul_sum,P.total]

omit [Fintype I] in
private theorem record_none_prob (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J j : ℕ}
    (hj : j ≤ J) (i : I) :
    (imageLaw (clockLaw P lo hi J) (fun _ => record j)).p i none = (1-θ)^j := by
  trans (imageLaw (clockLaw P lo hi J) (fun _ => observed j)).p i none
  swap
  · exact observed_atom P lo hi hj i none
  unfold imageLaw
  apply sum_congr rfl
  intro z _
  by_cases e : z.1.val<j <;> simp [e,observed,record]

omit [Fintype I] in
open Classical in
/-- A single-site conditional transition, including zero-probability paths.
The formula avoids conditioning by division and therefore includes θ=0 and θ=1. -/
theorem transition_atom (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J j : ℕ}
    (hj : j < J) (r : I → Option (Fin (J + 1) × Ω)) (i : I) (x : Option Ω) :
    (imageLaw (clockLaw P lo hi J) (fun _ z => (record j z,newTuple j z))).p i (r i,x) =
      (imageLaw (clockLaw P lo hi J) (fun _ => record j)).p i (r i) *
      (nextLaw P lo hi r).p i x := by
  cases er : r i with
  | none =>
    rw [record_none_prob P lo hi hj.le]
    cases x with
    | none =>
      have eq : (imageLaw (clockLaw P lo hi J) (fun _ z => (record j z,newTuple j z))).p i
          (none,none) = (imageLaw (clockLaw P lo hi J) (fun _ => observed (j+1))).p i none := by
        apply sum_congr rfl
        intro z _
        by_cases early : z.1.val<j
        · simp [record,newTuple,observed,early,show z.1.val<j+1 by omega]
        · by_cases now : z.1.val=j
          · simp [record,newTuple,observed,now]
          · simp [record,newTuple,observed,early,now, show ¬ z.1.val<j+1 by omega]
      rw [eq,observed_atom P lo hi hj i none]
      simp [nextLaw,er,maskedLaw,pow_succ]
    | some a =>
      let k₀ : Fin (J+1) := ⟨j,by omega⟩
      let z₀ : Fin (J+1) × Ω := (k₀,a)
      have test (z : Fin (J+1) × Ω) :
          (record j z,newTuple j z)=(none,some a) ↔ z=z₀ := by
        rcases z with ⟨k,b⟩
        by_cases now : k.val=j
        · have hk : k=k₀ := Fin.ext now
          subst k
          simp [k₀,z₀,record,newTuple]
        · have hk : k≠k₀ := fun e => now (congrArg Fin.val e)
          simp [record,newTuple,now,hk,z₀]
      unfold imageLaw
      dsimp only
      simp_rw [test]
      simp [nextLaw,er,maskedLaw,clockLaw,z₀,k₀,clockWeight,show j≠J by omega]
      ring
  | some old =>
    cases x with
    | none =>
      simp only [nextLaw,er,Option.isNone_some,Bool.false_eq_true,ite_false,
        Option.isNone_none,ite_true,mul_one]
      apply sum_congr rfl
      intro z _
      by_cases early : z.1.val<j
      · simp [record,newTuple,early,show z.1.val≠j by omega]
      · simp [record,early]
    | some a =>
      simp only [nextLaw,er,Option.isNone_some,Bool.false_eq_true,ite_false,mul_zero]
      apply sum_eq_zero
      intro z _
      by_cases early : z.1.val<j
      · simp [record,newTuple,early,show z.1.val≠j by omega]
      · simp [record,early]

/-- Given the exact old record at every site, the new tuples have the product
transition law. The equality also covers histories of mass zero. -/
theorem joint_transition_mass (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J j : ℕ}
    (hj : j < J) (r : I → Option (Fin (J + 1) × Ω)) (x : I → Option Ω) :
    preimageMass (clockLaw P lo hi J) (fun _ z => (record j z,newTuple j z)) (fun i => (r i,x i)) =
      mass (imageLaw (clockLaw P lo hi J) (fun _ => record j)) r * mass (nextLaw P lo hi r) x := by
  rw [image_mass (clockLaw P lo hi J) (fun _ z => (record j z,newTuple j z)) (fun i => (r i,x i))]
  unfold mass
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun i _ => transition_atom P lo hi hj r i (x i)


open Classical in
private theorem expectation_image (P : Law I Ω) (f : I → Ω → Γ) (g : (I → Γ) → ℝ) :
    (∑ τ : I → Ω, mass P τ * g (fun i => f i (τ i))) =
      ∑ σ : I → Γ,preimageMass P f σ * g σ := by
  simp only [preimageMass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  simp

open Classical in
/-- Integrating a fresh-stage bound over every prior record on the common clock
space. The bound may be a function of the complete past and of the grid point. -/
theorem integrate_transition (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J j : ℕ}
    (hj : j < J) (g : (I → Option (Fin (J + 1) × Ω)) → (I → Option Ω) → ℝ)
    (b : (I → Option (Fin (J + 1) × Ω)) → ℝ)
    (bound : ∀ r, (∑ x, mass (nextLaw P lo hi r) x * g r x) ≤ b r) :
    (∑ τ : I → Fin (J+1) × Ω,mass (clockLaw P lo hi J) τ *
      g (fun i => record j (τ i)) (fun i => newTuple j (τ i))) ≤
      ∑ r,mass (imageLaw (clockLaw P lo hi J) (fun _ => record j)) r * b r := by
  let f (_ : I) (z : Fin (J+1) × Ω) := (record j z,newTuple j z)
  let Q := clockLaw P lo hi J
  let R := imageLaw Q (fun _ => record j)
  let F := Equiv.arrowProdEquivProdArrow I (fun _ => Option (Fin (J+1) × Ω)) (fun _ => Option Ω)
  calc
    _ = ∑ z,preimageMass Q f z * g (F z).1 (F z).2 :=
      expectation_image Q f (fun z => g (F z).1 (F z).2)
    _ = ∑ z : (I → Option (Fin (J+1) × Ω)) × (I → Option Ω),
        mass R z.1 * (mass (nextLaw P lo hi z.1) z.2 * g z.1 z.2) := by
      apply Fintype.sum_equiv F
      intro z
      rw [show preimageMass Q f z = mass R (F z).1 * mass (nextLaw P lo hi (F z).1) (F z).2
        from joint_transition_mass P lo hi hj (F z).1 (F z).2]
      ring
    _ = ∑ r,mass R r * ∑ x,mass (nextLaw P lo hi r) x * g r x := by
      simp only [Fintype.sum_prod_type,mul_sum]
    _ ≤ _ := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (bound r) (mass_nonneg R r)

open Classical in
/-- The chance that at least one site still has no color after j batches. -/
theorem missing_site_bound (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J j : ℕ} (hj : j ≤ J) :
    (∑ τ : I → Fin (J+1) × Ω, if ∃ i, observed j (τ i) = none
      then mass (clockLaw P lo hi J) τ else 0) ≤ (Fintype.card I:ℝ)*(1-θ)^j := by
  let Q := clockLaw P lo hi J
  let v := (1-θ)^j
  let q i (z : Fin (J+1) × Ω) := if z.1.val<j then Q.p i z else 0
  have qsum (i : I) : ∑ z,q i z = 1-v := by
    simp only [q,Q,clockLaw,Fintype.sum_prod_type]
    have per (k : Fin (J+1)) :
        (∑ a : Ω,if k.val<j then clockWeight θ J k*P.p i a else 0) =
          if k.val<j then clockWeight θ J k else 0 := by
            by_cases h : k.val<j <;> simp [h,←mul_sum,P.total]
    simpa only [per] using (show (∑ k : Fin (J+1),if k.val<j then clockWeight θ J k else 0)=1-v
      from early_mass θ J j hj)
  have split (τ : I → Fin (J+1) × Ω) :
      (if ∃ i,observed j (τ i)=none then mass Q τ else 0) =
        mass Q τ - ∏ i,q i (τ i) := by
    by_cases missing : ∃ i,observed j (τ i)=none
    · obtain ⟨i, h⟩ := missing
      have late : ¬(τ i).1.val<j := by intro e; simp [observed,e] at h
      have z : (∏ s,q s (τ s))=0 := prod_eq_zero (mem_univ i) (by simp [q,late])
      simp [show ∃ i,observed j (τ i)=none from ⟨i,h⟩,z]
    · have early (i : I) : (τ i).1.val<j := by
        by_cases e : (τ i).1.val<j
        · exact e
        · exact False.elim (missing ⟨i,by simp [observed,e]⟩)
      simp [missing,q,early,mass]
  change (∑ τ,if ∃ i,observed j (τ i)=none then mass Q τ else 0) ≤ _
  simp_rw [split]
  rw [sum_sub_distrib,mass_one]
  have prodSum : (∑ τ : I → Fin (J+1) × Ω, ∏ i,q i (τ i)) = ∏ i,∑ z,q i z :=
    (prod_univ_sum (fun _ : I => (univ:Finset (Fin (J+1) × Ω))) q).symm
  rw [prodSum]
  simp only [qsum,prod_const,card_univ]
  have hv : v ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hi) (by linarith)
  have b := one_add_mul_le_pow (show -2 ≤ -v by linarith) (Fintype.card I)
  change 1-(1-v)^Fintype.card I ≤ (Fintype.card I:ℝ)*v
  rw [←sub_eq_add_neg] at b
  linarith

end FourierMatrixConcentrationHistory

end

end Papers.fourier_ten_percent
