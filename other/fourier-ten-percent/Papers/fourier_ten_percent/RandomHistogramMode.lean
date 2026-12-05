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

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multinomial conditioning for a finite joint alphabet, including zero counts.
The integer weight of a histogram is maximal at the histogram used to set the
sampling probabilities. Comparing this maximum to the total probability gives
a polynomial lower bound independent of the smallest positive cell count. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomHistogramMode
open Finset

/-- Each factor of a product of Poisson weights achieves its maximum at its integer mean. -/
theorem factorial_ratio_mode (k m : ℕ) : k^m * k.factorial ≤ k^k * m.factorial := by
  rcases le_total k m with h | h
  · have hh := Nat.factorial_mul_pow_sub_le_factorial h
    calc
      _ = (k^k * k^(m-k)) * k.factorial := by rw [← pow_add, Nat.add_sub_of_le h]
      _ = k^k * (k.factorial * k^(m-k)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  · have hh := Nat.mul_le_mul_left m.factorial (Nat.descFactorial_le_pow k (k-m))
    have hf := Nat.factorial_mul_descFactorial (n := k) (k := k-m) (by omega)
    rw [Nat.sub_sub_self h] at hf
    rw [hf] at hh
    calc
      _ ≤ k^m * (m.factorial * k^(k-m)) := Nat.mul_le_mul_left _ hh
      _ = (k^m * k^(k-m)) * m.factorial := by ac_rfl
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Integer numerator of the probability of histogram `m` when the label probabilities
are proportional to the entries of `k`. -/
def weight (k m : A → ℕ) : ℕ := Nat.multinomial univ m * ∏ a, k a ^ m a

omit [DecidableEq A] in
theorem weight_mode (k m : A → ℕ) (total : ∑ a, m a = ∑ a, k a) : weight k m ≤ weight k k := by
  let factorialK := ∏ a, (k a).factorial
  let factorialM := ∏ a, (m a).factorial
  let powerK := ∏ a, k a ^ k a
  let powerM := ∏ a, k a ^ m a
  let multiK := Nat.multinomial univ k
  let multiM := Nat.multinomial univ m
  have a : powerM * factorialK ≤ powerK * factorialM := by
    simpa only [powerM,factorialK,powerK,factorialM,←prod_mul_distrib] using
      Finset.prod_le_prod (s := (univ : Finset A)) (fun i _ => factorial_ratio_mode (k i) (m i))
  have b : factorialK*multiK=factorialM*multiM := by
    simp only [factorialK,multiK,factorialM,multiM,Nat.multinomial_spec,total]
  have cf : 0 < factorialK := Nat.prod_factorial_pos _ _
  change multiM * powerM ≤ multiK * powerK
  exact Nat.le_of_mul_le_mul_left (by
    calc
      factorialK * (multiM * powerM) = multiM * (powerM * factorialK) := by ac_rfl
      _ ≤ multiM * (powerK * factorialM) := Nat.mul_le_mul_left _ a
      _ = factorialM * multiM * powerK := by ac_rfl
      _ = factorialK * (multiK * powerK) := by rw [←b, Nat.mul_assoc]) cf

/-- A finite histogram is determined by coordinates between zero and `n`. -/
theorem number_of_histograms_le (n : ℕ) : (univ.piAntidiag n : Finset (A → ℕ)).card ≤
    (n+1) ^ Fintype.card A := by
  let hist := (univ.piAntidiag n : Finset (A → ℕ))
  let code (m : hist) (i : A) : Fin (n+1) := ⟨m.1 i, by
    have hi : m.1 i ≤ ∑ a, m.1 a :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m.1 j)) (mem_univ i)
    have hn : ∑ a, m.1 a = n := (mem_piAntidiag.mp m.2).1
    omega⟩
  have inj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  simpa [hist, Fintype.card_fun] using Fintype.card_le_of_injective code inj

omit [DecidableEq A] in
/-- An integer version of the method-of-types lower bound, before dividing by `n^n`. -/
theorem integer_mass_bound (k : A → ℕ) (n : ℕ) (total : ∑ a, k a = n) :
    n^n ≤ (n+1)^(Fintype.card A) * weight k k := by
  classical
  calc
    n^n = ∑ m ∈ univ.piAntidiag n, weight k m := by
      simpa only [weight, total, Nat.cast_id] using Finset.sum_pow_eq_sum_piAntidiag univ k n
    _ ≤ ∑ _m ∈ univ.piAntidiag n, weight k k := by
      exact Finset.sum_le_sum fun m hm =>
        weight_mode k m ((mem_piAntidiag.mp hm).1.trans total.symm)
    _ = (univ.piAntidiag n : Finset (A → ℕ)).card * weight k k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (number_of_histograms_le (A := A) n)

/-- Probability mass of a histogram from `n` independent draws at empirical probabilities `kᵢ/n`. -/
def mass (n : ℕ) (k m : A → ℕ) : ℝ :=
  (Nat.multinomial univ m : ℝ) * ∏ a, ((k a : ℝ) / n) ^ m a

omit [DecidableEq A] in
theorem mass_eq_weight_div (n : ℕ) (k m : A → ℕ) (total : ∑ a, m a = n) :
    mass n k m = (weight k m : ℝ) / (n : ℝ)^n := by
  simp only [mass, weight, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, total, mul_div_assoc]

omit [DecidableEq A] in
/-- At the empirical sampling probabilities the observed tuple histogram is a mode,
with no positivity conditions on individual cell counts. -/
theorem empirical_histogram_mode (n : ℕ) (k m : A → ℕ) (hk : ∑ a, k a = n) (hm : ∑ a, m a = n) :
    mass n k m ≤ mass n k k := by
  rw [mass_eq_weight_div n k m hm, mass_eq_weight_div n k k hk]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast weight_mode k m (hm.trans hk.symm)

omit [DecidableEq A] in
/-- Conditioning on the observed joint histogram of a nonempty sample costs at most
`(n+1)^(card A)`, including histograms with zero or small cell proportions. -/
theorem histogram_conditioning_lower (n : ℕ) (hn : 0 < n) (k : A → ℕ) (total : ∑ a, k a = n) :
    1 / ((n+1 : ℕ) : ℝ) ^ (Fintype.card A) ≤ mass n k k := by
  rw [mass_eq_weight_div n k k total]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast integer_mass_bound k n total

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The joint histogram of a labeled sample. -/
def counts (x : I → A) (a : A) := Fintype.card {i // x i = a}

/-- The arrangements of a fixed deterministic sample with its full joint histogram. -/
def arrangements (x : I → A) := univ.filter fun y : I → A => counts y = counts x

omit [DecidableEq I] in
theorem counts_sum (x : I → A) : ∑ a, counts x a = Fintype.card I := by
  simpa [counts, Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv x)

omit [Fintype A] [DecidableEq I] in
theorem counts_comp_perm (x : I → A) (e : Equiv.Perm I) : counts (x ∘ e) = counts x := by
  funext a
  exact Fintype.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

omit [Fintype A] [DecidableEq I] in
theorem equal_counts_iff_permutation (x y : I → A) : counts y = counts x ↔
    ∃ e : Equiv.Perm I, x ∘ e = y := by
  constructor
  · intro h
    let e (a : A) : {i // y i = a} ≃ {i // x i = a} := Fintype.equivOfCardEq (congrFun h a)
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  · rintro ⟨p, rfl⟩
    exact counts_comp_perm x p

private def permutationFiberEquiv (x : I → A) (p : Equiv.Perm I) :
    {σ : Equiv.Perm I // x ∘ σ = x} ≃ {σ : Equiv.Perm I // x ∘ σ = x ∘ p} where
  toFun σ := ⟨p.trans σ.val, funext fun i => congrFun σ.property (p i)⟩
  invFun σ := ⟨p.symm.trans σ.val, funext fun i => by simpa using congrFun σ.property (p.symm i)⟩
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

/-- Every rearrangement occurs with exactly the order of the stabilizer many permutations. -/
theorem permutation_fiber_card (x y : I → A) (h : counts y = counts x) :
    Fintype.card {σ : Equiv.Perm I // x ∘ σ = y} = ∏ a, (counts x a).factorial := by
  obtain ⟨p,rfl⟩ := (equal_counts_iff_permutation x y).mp h
  rw [← Fintype.card_congr (permutationFiberEquiv x p)]
  exact DomMulAct.stabilizer_card x

/-- The explicit cardinality of the finite space on which the conditional law is uniform. -/
theorem arrangements_card (x : I → A) :
    (arrangements x).card = Nat.multinomial univ (counts x) := by
  let f (σ : Equiv.Perm I) : arrangements x := ⟨x ∘ σ, by simp [arrangements, counts_comp_perm]⟩
  have fiber (y : arrangements x) : Fintype.card {σ // f σ = y} = ∏ a, (counts x a).factorial := by
    have hy := (mem_filter.mp y.2).2
    have e : {σ // f σ = y} ≃ {σ : Equiv.Perm I // x ∘ σ = y.val} :=
      Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
    exact (Fintype.card_congr e).trans (permutation_fiber_card x y.val hy)
  have perm := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma, Fintype.card_perm] at perm
  simp only [fiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at perm
  have spec := Nat.multinomial_spec univ (counts x)
  rw [counts_sum] at spec
  apply Nat.eq_of_mul_eq_mul_right (Nat.prod_factorial_pos univ (counts x))
  exact perm.trans (by simpa [Nat.mul_comm] using spec.symm)

/-- Product probability of one labeled output for an independent sample. -/
def iidWeight (p : A → ℝ) (y : I → A) := ∏ i, p (y i)

omit [DecidableEq I] in
/-- Grouping by joint label makes the iid product weight constant on each histogram. -/
theorem iidWeight_by_counts (p : A → ℝ) (y : I → A) : iidWeight p y = ∏ a, p a ^ counts y a := by
  simpa [counts,iidWeight,Fintype.card_subtype] using (univ.prod_fiberwise' y p).symm

/-- Total iid mass of any subevent contained in one histogram class. -/
theorem iid_sum_on_histogram (p : A → ℝ) (x : I → A) (E : Finset (I → A))
    (hE : E ⊆ arrangements x) :
    ∑ y ∈ E, iidWeight p y = (E.card : ℝ) * ∏ a, p a ^ counts x a := by
  calc
    _ = ∑ _y ∈ E, ∏ a, p a ^ counts x a := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [iidWeight_by_counts, (Finset.mem_filter.mp (hE hy)).2]
    _ = _ := by simp

/-- The elementary multinomial mass is exactly the sum of product probabilities over the
whole histogram event, including in the presence of empty joint-label cells. -/
theorem histogram_event_iid_mass (x : I → A) :
    ∑ y ∈ arrangements x, iidWeight (fun a => (counts x a : ℝ)/Fintype.card I) y =
      mass (Fintype.card I) (counts x) (counts x) := by
  rw [iid_sum_on_histogram _ x _ (subset_refl _), arrangements_card]
  rfl

theorem iid_event_lower_bound (x : I → A) (hn : 0 < Fintype.card I) :
    1/((Fintype.card I+1 : ℕ) : ℝ)^(Fintype.card A) ≤
      ∑ y ∈ arrangements x, iidWeight (fun a => (counts x a : ℝ)/Fintype.card I) y := by
  rw [histogram_event_iid_mass]
  exact histogram_conditioning_lower _ hn _ (counts_sum x)

/-- The uniform permutation measure assigns the same number of preimages to each
output with the prescribed histogram. -/
theorem permutation_event_card (x : I → A) (E : Finset (I → A)) :
    (univ.filter (fun σ : Equiv.Perm I => x ∘ σ ∈ E)).card =
      (E ∩ arrangements x).card * ∏ a, (counts x a).factorial := by
  have image_in (σ : Equiv.Perm I) : x ∘ σ ∈ arrangements x := by
    simp [arrangements, counts_comp_perm]
  have ee : (univ.filter fun σ : Equiv.Perm I => x ∘ σ ∈ E) =
      univ.filter fun σ : Equiv.Perm I => x ∘ σ ∈ E ∩ arrangements x := by
    ext σ
    simp [image_in]
  rw [ee, ← Finset.sum_card_fiberwise_eq_card_filter univ (E ∩ arrangements x)
    (fun σ : Equiv.Perm I => x ∘ σ)]
  apply Finset.sum_const_nat
  intro y hy
  have hc := permutation_fiber_card x y ((Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2)
  simpa [Fintype.card_subtype] using hc

/-- Uniform random permutation equals uniform counting measure on arrangements. -/
theorem uniform_permutation_event (x : I → A) (E : Finset (I → A)) :
    ((univ.filter (fun σ : Equiv.Perm I => x ∘ σ ∈ E)).card : ℝ)/Fintype.card (Equiv.Perm I) =
      ((E ∩ arrangements x).card : ℝ)/(arrangements x).card := by
  have denom := permutation_event_card x (univ : Finset (I → A))
  have hd : Fintype.card (Equiv.Perm I) = (arrangements x).card * ∏ a, (counts x a).factorial := by
    simpa using denom
  rw [permutation_event_card, hd, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.prod_factorial_pos univ (counts x)).ne')

/-- Conditioning the iid site tuple on its full deterministic histogram is exactly a
single common uniform permutation, for every finite event. -/
theorem condition_iid_equals_permutation (x : I → A) (E : Finset (I → A))
    (hn : 0 < Fintype.card I) :
    (∑ y ∈ E ∩ arrangements x, iidWeight (fun a => (counts x a : ℝ)/Fintype.card I) y) /
      (∑ y ∈ arrangements x, iidWeight (fun a => (counts x a : ℝ)/Fintype.card I) y) =
    ((univ.filter (fun σ : Equiv.Perm I => x ∘ σ ∈ E)).card : ℝ)/Fintype.card (Equiv.Perm I) := by
  rw [uniform_permutation_event, iid_sum_on_histogram _ x _ inter_subset_right,
    iid_sum_on_histogram _ x _ (subset_refl _)]
  apply mul_div_mul_right
  apply ne_of_gt
  apply Finset.prod_pos
  intro a _
  by_cases h : counts x a = 0
  · simp [h]
  · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (Nat.cast_pos.mpr hn)) _

omit [DecidableEq A] in
/-- The elementary product law on complete labeled samples has mass one. -/
theorem iid_total_mass (p : A → ℝ) (hp : ∑ a, p a = 1) : ∑ y : I → A, iidWeight p y = 1 := by
  classical
  have all := (prod_univ_sum (fun _ : I => (univ : Finset A)) (fun _ a => p a)).symm
  simpa [iidWeight,hp] using all

omit [DecidableEq I] in
/-- The empirical tuple weights add to one for every nonempty array. -/
theorem empirical_weights_sum (x : I → A) (hn : 0 < Fintype.card I) :
    ∑ a, (counts x a : ℝ) / Fintype.card I = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, counts_sum]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- The complete finite product distribution in the conditioning identity has total mass one. -/
theorem empirical_sample_total_mass (x : I → A) (hn : 0 < Fintype.card I) :
    ∑ y : I → A, iidWeight (fun a => (counts x a : ℝ) / Fintype.card I) y = 1 :=
  iid_total_mass _ (empirical_weights_sum x hn)

/-- Finite-sample transfer of failure probabilities from iid tuple sampling to a
common uniform permutation of any deterministic joint tuple array. -/
theorem permutation_failure_le (x : I → A) (E : Finset (I → A)) (hn : 0 < Fintype.card I) :
    ((univ.filter (fun σ : Equiv.Perm I => x ∘ σ ∈ E)).card : ℝ)/Fintype.card (Equiv.Perm I) ≤
      ((Fintype.card I+1 : ℕ) : ℝ)^(Fintype.card A) *
      ∑ y ∈ E, iidWeight (fun a => (counts x a : ℝ)/Fintype.card I) y := by
  let p (a : A) := (counts x a : ℝ)/Fintype.card I
  let bound := ((Fintype.card I+1 : ℕ) : ℝ) ^ Fintype.card A
  have bp : 0 < bound := by dsimp [bound]; positivity
  have low : (1:ℝ)/bound ≤ ∑ y ∈ arrangements x, iidWeight p y := iid_event_lower_bound x hn
  have dp : 0 < ∑ y ∈ arrangements x,iidWeight p y := lt_of_lt_of_le (one_div_pos.mpr bp) low
  have prod_bound := (div_le_iff₀ bp).mp low
  have posY (y : I → A) : 0 ≤ iidWeight p y := by
    apply Finset.prod_nonneg
    intro i _
    dsimp [p]
    positivity
  have posE : 0≤∑ y ∈ E, iidWeight p y := Finset.sum_nonneg fun y _ => posY y
  rw [←condition_iid_equals_permutation x E hn]
  change (∑ y ∈ E ∩ arrangements x, iidWeight p y)/(∑ y ∈ arrangements x,iidWeight p y) ≤
    bound * ∑ y ∈ E, iidWeight p y
  apply (div_le_iff₀ dp).mpr
  calc
    _ ≤ ∑ y ∈ E, iidWeight p y :=
      Finset.sum_le_sum_of_subset_of_nonneg inter_subset_left (fun y _ _ => posY y)
    _ = (∑ y ∈ E, iidWeight p y)*1 := (mul_one _).symm
    _ ≤ (∑ y ∈ E, iidWeight p y)*((∑ y ∈ arrangements x,iidWeight p y)*bound) :=
      mul_le_mul_of_nonneg_left prod_bound posE
    _ = _ := by ring

end RandomHistogramMode

end

end Papers.fourier_ten_percent
