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

public import Papers.fourier_ten_percent.RandomSubframeRank
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite high-moment bounds for centered Bernoulli open paths. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomFrameOpenPath
open Finset

/-- Product probability of a Bernoulli selector with common mean `δ`. -/
@[expose] def probability {I : Type*} [Fintype I] (δ : ℝ) (σ : I → Bool) : ℝ :=
  ∏ i, if σ i then δ else 1 - δ

/-- The Bernoulli indicator minus its mean. -/
def centered (δ : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - δ

/-- Product of the centered indicators at the sites selected by `f`. -/
def monomial {A I : Type*} [Fintype A] (δ : ℝ) (σ : I → Bool) (f : A → I) : ℝ :=
  ∏ k, centered δ (σ (f k))

open Classical in
/-- Expected centered monomial for the assignment `f`. -/
def moment {A I : Type*} [Fintype A] [Fintype I] (δ : ℝ) (f : A → I) : ℝ :=
  ∑ σ : I → Bool, probability δ σ * monomial δ σ f

open Classical in
theorem mass_one {I : Type*} [Fintype I] (δ : ℝ) :
    ∑ σ : I → Bool, probability δ σ = 1 := by
  classical
  let p (_ : I) (b : Bool) := if b then δ else 1 - δ
  calc
    _ = ∏ i, ∑ b : Bool, p i b := (Fintype.prod_sum p).symm
    _ = _ := by simp [p]

open Classical in
theorem monomial_by_fibres {A I : Type*} [Fintype A] [Fintype I]
    (δ : ℝ) (f : A → I) (σ : I → Bool) :
    monomial δ σ f = ∏ i, (centered δ (σ i)) ^ ((univ.filter (f · = i)).card) := by
  classical
  simpa only [monomial, prod_const] using
    (univ.prod_fiberwise' f (fun i => centered δ (σ i))).symm

open Classical in
theorem singleton_cancel {A I : Type*} [Fintype A] [Fintype I]
    (δ : ℝ) (f : A → I) (i : I) (single : (univ.filter (f · = i)).card = 1) :
    moment δ f = 0 := by
  classical
  unfold moment
  simp_rw [monomial_by_fibres, probability, ← prod_mul_distrib]
  exact RandomSubframeRank.singleton_moment δ (fun j => (univ.filter (f · = j)).card) i single

theorem moment_abs_le {A I : Type*} [Fintype A] [Fintype I]
    (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) (f : A → I) : |moment δ f| ≤ 1 := by
  classical
  have pos (σ : I → Bool) : 0 ≤ probability δ σ := by
    apply prod_nonneg
    intro i _
    cases σ i <;> simp_all
  have cap (σ : I → Bool) : |monomial δ σ f| ≤ 1 := by
    rw [monomial, Finset.abs_prod]
    apply prod_le_one₀
    · intro k _; exact abs_nonneg _
    · intro k _
      unfold centered
      cases σ (f k)
      · change |0 - δ| ≤ 1
        simpa only [zero_sub, abs_neg, abs_of_nonneg lo] using hi
      · change |1 - δ| ≤ 1
        rw [abs_of_nonneg (sub_nonneg.mpr hi)]
        exact sub_le_self 1 lo
  calc
    _ ≤ ∑ σ : I → Bool, |probability δ σ * monomial δ σ f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : I → Bool, probability δ σ := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul, abs_of_nonneg (pos σ)]
      exact mul_le_of_le_one_right (pos σ) (cap σ)
    _ = _ := mass_one δ

open Classical in
private theorem repeated_range {A I : Type*} [Fintype A] (f : A → I)
    (hRepeat : ∀ i, (univ.filter (f · = i)).card ≠ 1) :
    2 * (univ.image f).card ≤ Fintype.card A := by
  classical
  calc
    _ = ∑ _ ∈ univ.image f, 2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ univ.image f, (univ.filter (f · = i)).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      have pos : 0 < (univ.filter (f · = f j)).card := card_pos.mpr ⟨j, by simp⟩
      have h := hRepeat (f j)
      omega
    _ = _ := by simpa using (card_eq_sum_card_image f univ).symm

open Classical in
/-- Each assignment whose labels repeat factors through a set of at most half
as many labels as positions. This gives a bound without enumerating partitions. -/
theorem repeated_count {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (h : ℕ) (size : Fintype.card A ≤ 2 * h) :
    (univ.filter (fun f : A → I => ∀ i, (univ.filter (f · = i)).card ≠ 1)).card ≤
      h ^ (Fintype.card A) * (Fintype.card I) ^ h := by
  classical
  let compose (u : (A → Fin h) × (Fin h → I)) := u.2 ∘ u.1
  have sub : (univ.filter (fun f : A → I => ∀ i, (univ.filter (f · = i)).card ≠ 1)) ⊆
      univ.image compose := by
    intro f hf
    have bound := repeated_range f (mem_filter.mp hf).2
    let T := univ.image f
    have card : Fintype.card T ≤ h := by
      rw [Fintype.card_coe]
      dsimp only [T]
      omega
    let embed : T ↪ Fin h := (Fintype.equivFin T).toEmbedding.trans (Fin.castLEEmb card)
    let order (i : A) : Fin h := embed ⟨f i, mem_image_of_mem f (mem_univ i)⟩
    let labels : Fin h → I := Function.extend embed (fun j : T => (j : I))
        (fun _ => Classical.choice inferInstance)
    refine mem_image.mpr ⟨(order, labels), mem_univ _, ?_⟩
    ext i
    let y : T := ⟨f i, mem_image_of_mem f (mem_univ i)⟩
    exact embed.injective.extend_apply (fun j : T => (j : I))
        (fun _ => Classical.choice inferInstance) y
  calc
    _ ≤ (univ.image compose).card := card_le_card sub
    _ ≤ _ := (card_image_le.trans_eq (by simp [Fintype.card_prod]))

/-- The open-path polynomial with arbitrary complex deterministic coefficients. -/
def pathSum {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (δ : ℝ)
    (c : (A → I) → ℂ) (σ : I → Bool) : ℂ :=
  ∑ f : A → I, c f * (monomial δ σ f : ℂ)

open Classical in
private theorem product_expand {T A I : Type*} [Fintype T] [Fintype A] [DecidableEq A] [Fintype I]
    (δ : ℝ) (c : T → (A → I) → ℂ) (σ : I → Bool) :
    (∏ t, pathSum δ (c t) σ) =
      ∑ f : T × A → I, (∏ t, c t (fun j => f (t, j))) * (monomial δ σ f : ℂ) := by
  classical
  calc
    _ = ∑ g : T → A → I, ∏ t, c t (g t) * (monomial δ σ (g t) : ℂ) := by
      simpa [pathSum] using prod_univ_sum (fun _ : T => (univ : Finset (A → I)))
        (fun t g => c t g * (monomial δ σ g : ℂ))
    _ = _ := by
      refine Fintype.sum_equiv (Equiv.curry T A I).symm _ _ (fun g => ?_)
      rw [prod_mul_distrib]
      simp [monomial, Fintype.prod_prod_type, Complex.ofReal_prod]

open Classical in
theorem mixed_expansion {T A I : Type*} [Fintype T] [Fintype A] [DecidableEq A] [Fintype I]
    (δ : ℝ) (c : T → (A → I) → ℂ) :
    (∑ σ : I → Bool, (probability δ σ : ℂ) * ∏ t, pathSum δ (c t) σ) =
      ∑ f : T × A → I, (∏ t, c t (fun j => f (t, j))) * (moment δ f : ℂ) := by
  classical
  simp_rw [product_expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [moment, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  apply sum_congr rfl
  intro σ _
  ring

open Classical in
/-- Bound a mixed product of open-path polynomials by counting only assignments
with repeated labels across all copies. -/
theorem mixed_moment_bound {T A I : Type*} [Fintype T] [Fintype A] [DecidableEq A]
    [Fintype I] [Nonempty I]
    (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) (c : T → (A → I) → ℂ) {M : ℝ} (pos : 0 ≤ M)
    (cap : ∀ t g, ‖c t g‖ ≤ M) (h : ℕ) (size : Fintype.card (T × A) ≤ 2 * h) :
    ‖∑ σ : I → Bool, (probability δ σ : ℂ) * ∏ t, pathSum δ (c t) σ‖ ≤
      ((h ^ (Fintype.card (T × A)) * (Fintype.card I) ^ h : ℕ) : ℝ) * M ^ (Fintype.card T) := by
  classical
  let good := (univ.filter (fun f : T × A → I => ∀ i, (univ.filter (f · = i)).card ≠ 1))
  let C (f : T × A → I) := ∏ t, c t (fun j => f (t, j))
  have red : ∑ f ∈ good, C f * (moment δ f : ℂ) = ∑ f : T × A → I, C f * (moment δ f : ℂ) := by
    apply sum_subset (subset_univ _)
    intro f _ bad
    simp only [good, mem_filter, mem_univ, true_and, not_forall, not_not] at bad
    obtain ⟨i, hit⟩ := bad
    rw [singleton_cancel δ f i hit, Complex.ofReal_zero, mul_zero]
  have ccap (f : T × A → I) : ‖C f‖ ≤ M ^ (Fintype.card T) := by
    unfold C
    rw [norm_prod]
    simpa using prod_le_prod₀
      (fun k (_ : k ∈ (univ : Finset T)) => norm_nonneg (c k (fun j => f (k, j))))
      (fun k _ => cap k (fun j => f (k, j)))
  rw [mixed_expansion]
  change ‖∑ f : T × A → I, C f * (moment δ f : ℂ)‖ ≤ _
  rw [← red]
  calc
    _ ≤ ∑ f ∈ good, ‖C f * (moment δ f : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ good, M ^ (Fintype.card T) := by
      apply sum_le_sum
      intro f _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (moment_abs_le δ lo hi f)).trans (ccap f)
    _ = (good.card : ℝ) * M ^ (Fintype.card T) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg pos _)
      dsimp only [good]
      exact_mod_cast repeated_count (A := T × A) (I := I) h size

open scoped ComplexConjugate

open Classical in
theorem absolute_moment {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
    (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) (c : (A → I) → ℂ) {M : ℝ} (pos : 0 ≤ M)
    (cap : ∀ g, ‖c g‖ ≤ M) (r : ℕ) :
    (∑ σ : I → Bool, probability δ σ * ‖pathSum δ c σ‖ ^ (2 * r)) ≤
      (((r * Fintype.card A) ^ (2 * r * Fintype.card A) *
          (Fintype.card I) ^ (r * Fintype.card A) : ℕ) : ℝ) * M ^ (2 * r) := by
  classical
  let C : (Fin r ⊕ Fin r) → (A → I) → ℂ := Sum.elim (fun _ => c) (fun _ f => conj (c f))
  have bounds (t : Fin r ⊕ Fin r) (g) : ‖C t g‖ ≤ M := by
    cases t <;> simpa [C] using cap g
  have conjPath (σ : I → Bool) : pathSum δ (fun f => conj (c f)) σ = conj (pathSum δ c σ) := by
    simp [pathSum, map_sum, map_mul]
  have copies (σ : I → Bool) : (∏ t, pathSum δ (C t) σ) = (‖pathSum δ c σ‖ ^ (2 * r) : ℝ) := by
    rw [Fintype.prod_sum_type]
    simp only [C, Sum.elim_inl, Sum.elim_inr, conjPath, prod_const, card_univ, Fintype.card_fin,
      ← mul_pow, Complex.mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq, pow_mul]
  have size : Fintype.card ((Fin r ⊕ Fin r) × A) = 2 * r * Fintype.card A := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, two_mul]
  have estimate := mixed_moment_bound δ lo hi C pos bounds (r * Fintype.card A)
      (by rw [size, Nat.mul_assoc])
  simp_rw [copies] at estimate
  have positivity' : 0 ≤ ∑ σ : I → Bool, probability δ σ * ‖pathSum δ c σ‖ ^ (2 * r) := by
    apply sum_nonneg
    intro σ _
    apply mul_nonneg _ (pow_nonneg (norm_nonneg _) _)
    apply prod_nonneg
    intro i _
    cases σ i <;> simp_all
  simp_rw [← Complex.ofReal_mul] at estimate
  rw [← Complex.ofReal_sum] at estimate
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg positivity'] at estimate
  simpa only [size, Fintype.card_sum, Fintype.card_fin, two_mul] using estimate

/-- The product of the deterministic edge entries along a path with k interior
positions and fixed initial and final labels. -/
def pathCoeff {I : Type*} (B : Matrix I I ℂ) (k : ℕ) (i j : I) (f : Fin k → I) : ℂ :=
  match k with
  | 0 => B i j
  | k + 1 => B i (f 0) * pathCoeff B k (f 0) j (fun l => f l.succ)

theorem pathCoeff_bound {I : Type*} (B : Matrix I I ℂ) {b : ℝ} (pos : 0 ≤ b)
    (flat : ∀ i j, ‖B i j‖ ≤ b) (k : ℕ) (i j : I) (f : Fin k → I) :
    ‖pathCoeff B k i j f‖ ≤ b ^ (k + 1) := by
  induction k generalizing i with
  | zero => simpa [pathCoeff] using flat i j
  | succ k ih =>
    rw [pathCoeff, norm_mul, pow_succ' b (k + 1)]
    exact mul_le_mul (flat i _) (ih _ _) (norm_nonneg _) pos

private theorem open_succ {I : Type*} [Fintype I] (B : Matrix I I ℂ) (δ : ℝ)
    (σ : I → Bool) (k : ℕ) (i j : I) :
    pathSum δ (pathCoeff B (k + 1) i j) σ =
      ∑ l, B i l * (centered δ (σ l) : ℂ) * pathSum δ (pathCoeff B k l j) σ := by
  classical
  unfold pathSum
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => I)).sum_comp
      (fun f => pathCoeff B (k + 1) i j f * (monomial δ σ f : ℂ))]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [pathCoeff, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, monomial,
    Fin.prod_univ_succ, Complex.ofReal_mul]
  ring

open Classical in
/-- The centered product with k independent-coordinate diagonal factors. -/
def openWord {I : Type*} [Fintype I] (B : Matrix I I ℂ) (δ : ℝ) (σ : I → Bool) (k : ℕ) :
    Matrix I I ℂ := (B * Matrix.diagonal (fun i => (centered δ (σ i) : ℂ))) ^ k * B

theorem open_entry {I : Type*} [Fintype I] (B : Matrix I I ℂ) (δ : ℝ)
    (σ : I → Bool) (k : ℕ) (i j : I) :
    openWord B δ σ k i j = pathSum δ (pathCoeff B k i j) σ := by
  classical
  induction k generalizing i with
  | zero => simp [openWord, pathSum, pathCoeff, monomial]
  | succ k ih =>
    have mul : openWord B δ σ (k + 1) =
        (B * Matrix.diagonal (fun i => (centered δ (σ i) : ℂ))) * openWord B δ σ k := by
      simp only [openWord, pow_succ', Matrix.mul_assoc]
    rw [mul, Matrix.mul_apply, open_succ]
    apply sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal, ih]

open Classical in
/-- Exact finite open-path moment bound for a complex matrix with bounded entries.
There are k random interior diagonal factors and k+1 deterministic edges. -/
theorem open_word_moment {I : Type*} [Fintype I] [Nonempty I]
    (B : Matrix I I ℂ) (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {b : ℝ} (pos : 0 ≤ b)
    (flat : ∀ i j, ‖B i j‖ ≤ b) (k r : ℕ) (i j : I) :
    (∑ σ : I → Bool, probability δ σ * ‖openWord B δ σ k i j‖ ^ (2 * r)) ≤
      (((r * k) ^ (2 * r * k) * (Fintype.card I) ^ (r * k) : ℕ) : ℝ) * (b ^ (k + 1)) ^ (2 * r) := by
  simp_rw [open_entry]
  simpa using absolute_moment δ lo hi (pathCoeff B k i j) (pow_nonneg pos _)
    (pathCoeff_bound B pos flat k i j) r

open Classical in
/-- At square-root incoherence the entire dimension dependence simplifies to
n^(−r), regardless of the number of interior coordinates. -/
theorem flat_open_moment {I : Type*} [Fintype I] [Nonempty I]
    (B : Matrix I I ℂ) (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {C : ℝ} (pos : 0 ≤ C)
    (flat : ∀ i j, ‖B i j‖ ≤ C / Real.sqrt (Fintype.card I)) (k r : ℕ) (i j : I) :
    (∑ σ : I → Bool, probability δ σ * ‖openWord B δ σ k i j‖ ^ (2 * r)) ≤
      ((r * k : ℕ) : ℝ) ^ (2 * r * k) * C ^ (2 * r * (k + 1)) / (Fintype.card I : ℝ) ^ r := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := I))
  have base : n * (C / Real.sqrt n) ^ 2 = C ^ 2 := by rw [div_pow, Real.sq_sqrt hn.le]; field_simp
  have step : n ^ r * n ^ (r * k) * ((C / Real.sqrt n) ^ (k + 1)) ^ (2 * r) =
      C ^ (2 * r * (k + 1)) := by
    calc
      _ = (n * (C / Real.sqrt n) ^ 2) ^ (r * (k + 1)) := by ring
      _ = _ := by rw [base]; ring
  have estimate := open_word_moment B δ lo hi (div_nonneg pos (Real.sqrt_nonneg _)) flat k r i j
  push_cast at estimate ⊢
  change _ ≤ _ * n ^ (r * k) * ((C / Real.sqrt n) ^ (k + 1)) ^ (2 * r) at estimate
  apply (le_div_iff₀ (pow_pos hn r)).mpr
  calc
    _ ≤ ((r : ℝ) * k) ^ (2 * r * k) * n ^ (r * k) *
          ((C / Real.sqrt n) ^ (k + 1)) ^ (2 * r) * n ^ r :=
      mul_le_mul_of_nonneg_right estimate (pow_nonneg hn.le _)
    _ = _ := by rw [← step]; ring

open Classical in
/-- Finite all-endpoint tail bound after raising the threshold to the 2r-th
power. Every probability is an exact sum on the finite product Bernoulli space. -/
theorem flat_open_tail {I : Type*} [Fintype I] [Nonempty I]
    (B : Matrix I I ℂ) (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {C : ℝ} (pos : 0 ≤ C)
    (flat : ∀ i j, ‖B i j‖ ≤ C / Real.sqrt (Fintype.card I)) (k r : ℕ) {η : ℝ} (threshold : 0 < η) :
    (∑ σ ∈ univ.filter (fun v : I → Bool => ∃ i j, η ≤ ‖openWord B δ v k i j‖), probability δ σ) ≤
      (Fintype.card I : ℝ) ^ 2 * (((r * k : ℕ) : ℝ) ^ (2 * r * k) * C ^ (2 * r * (k + 1)) /
        (Fintype.card I : ℝ) ^ r) / η ^ (2 * r) := by
  classical
  let bad := univ.filter (fun v : I → Bool => ∃ i j, η ≤ ‖openWord B δ v k i j‖)
  let power (σ : I → Bool) (i j : I) := ‖openWord B δ σ k i j‖ ^ (2 * r)
  have posP (σ : I → Bool) : 0 ≤ probability δ σ := by
    apply prod_nonneg
    intro i _
    cases σ i <;> simp_all
  have p0 (σ i j) : 0 ≤ power σ i j := pow_nonneg (norm_nonneg _) _
  have pointwise (σ : I → Bool) (mem : σ ∈ bad) : η ^ (2 * r) ≤ ∑ i, ∑ j, power σ i j := by
    obtain ⟨i, j, hit⟩ := (mem_filter.mp mem).2
    calc
      _ ≤ power σ i j := pow_le_pow_left₀ threshold.le hit _
      _ ≤ ∑ l, power σ i l := single_le_sum (fun l _ => p0 σ i l) (mem_univ j)
      _ ≤ _ := single_le_sum (fun i _ => sum_nonneg (fun j _ => p0 σ i j)) (mem_univ i)
  apply (le_div_iff₀ (pow_pos threshold _)).mpr
  change (∑ σ ∈ bad, probability δ σ) * η ^ (2 * r) ≤ _
  rw [sum_mul]
  calc
    _ ≤ ∑ σ ∈ bad, probability δ σ * ∑ i, ∑ j, power σ i j :=
      sum_le_sum (fun σ h => mul_le_mul_of_nonneg_left (pointwise σ h) (posP σ))
    _ ≤ ∑ σ, probability δ σ * ∑ i, ∑ j, power σ i j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun σ _ _ => mul_nonneg (posP σ)
        (sum_nonneg (fun i _ => sum_nonneg (fun j _ => p0 σ i j))))
    _ = ∑ i, ∑ j, ∑ σ, probability δ σ * power σ i j := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _ : I, ∑ _ : I, ((r * k : ℕ) : ℝ) ^ (2 * r * k) * C ^ (2 * r * (k + 1)) /
          (Fintype.card I : ℝ) ^ r :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => flat_open_moment B δ lo hi pos flat k r i j))
    _ = _ := by simp; ring


end RandomFrameOpenPath

end

end Papers.fourier_ten_percent
