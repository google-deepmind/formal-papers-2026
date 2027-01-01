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

public import Papers.HeineShephard.Five.Compression

/-!
# Positive combinations of the terms of (5.1)

Each addition of two comparison sums is followed by the conic reduction in
the relevant cone and monomial. The bound on the number of vectors is thus
maintained throughout the proof.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials Finset
open scoped Pointwise

variable {n d : ℕ} {Q : Fan d} {K : Fin n → Body d}

/-- A representation with the exact cone, degree and cardinality restrictions
of Lemma 5.1. The equality is required simultaneously for all tests. -/
def Generated (Q : Fan d) (K : Fin n → Body d)
    (f : (Fin n → ℝ) → Body d → ℝ) : Prop :=
  ∃ A : Atoms Q n, InCones Q A ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
    ∀ P : Body d, Q.IsTest P → f x P = comparisonSum Q K A x P

namespace Generated

variable {f g : (Fin n → ℝ) → Body d → ℝ}

theorem congr (h : Generated Q K f)
    (he : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      ∀ P : Body d, Q.IsTest P → f x P = g x P) :
    Generated Q K g := by
  obtain ⟨A, hA, hf⟩ := h
  exact ⟨A, hA, fun x hx P hP => (he x hx P hP).symm.trans (hf x hx P hP)⟩

theorem zero : Generated Q K (fun _ _ => 0) :=
  ⟨fun _ _ _ => 0, fun F _ _ => F.zero_mem, by simp [comparisonSum]⟩

theorem add (h : Generated Q K f) (h' : Generated Q K g) :
    Generated Q K (fun x P => f x P + g x P) := by
  obtain ⟨A, hA, hf⟩ := h
  obtain ⟨B, hB, hg⟩ := h'
  let u (F : Q.Face) (α : MultiIndex n (F.j - 1)) :=
    Sum.elim (A F α) (B F α)
  have hu (F : Q.Face) (α : MultiIndex n (F.j - 1)) : ∀ i, u F α i ∈ F.cone :=
    fun i => Sum.rec (hA F α) (hB F α) i
  choose C hC he using fun F α => compress_atoms K F (u F α) (hu F α)
  refine ⟨C, hC, fun x hx P hP => ?_⟩
  change f x P + g x P = _
  rw [hf x hx P hP, hg x hx P hP]
  unfold comparisonSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [he F α x hx P hP, Fintype.sum_sum_type, mul_add]
  rfl

theorem scale (h : Generated Q K f) {c : ℝ} (hc : 0 ≤ c) :
    Generated Q K (fun x P => c * f x P) := by
  obtain ⟨A, hA, hf⟩ := h
  refine ⟨fun F α i => c • A F α i, fun F α i => F.smul_mem (hA F α i) hc,
    fun x hx P hP => ?_⟩
  change c * f x P = _
  rw [hf x hx P hP]
  unfold comparisonSum
  rw [mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun α _ => ?_
  simp_rw [supportGap_smul _ _ _ hc, ← mul_sum]
  ring

theorem sum {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℝ) → Body d → ℝ)
    (h : ∀ i ∈ s, Generated Q K (f i)) :
    Generated Q K (fun x P => ∑ i ∈ s, f i x P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (Q := Q) (K := K))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem atom (F : Q.Face) (α : MultiIndex n (F.j - 1)) {u : Normal d} (hu : u ∈ F.cone) :
    Generated Q K
      (fun x P => weight x α * F.faceVolume P * supportGap (weightedSum K x) P u) := by
  classical
  let i₀ : Fin (n + F.j) := ⟨0, by have := F.j_pos; omega⟩
  let col := fun (β : MultiIndex n (F.j - 1)) (i : Fin (n + F.j)) =>
    if β = α ∧ i = i₀ then u else 0
  let A : Atoms Q n := Function.update (fun _ _ _ => 0) F col
  have he (G : Q.Face) (hg : G ≠ F) : A G = fun _ _ => 0 := Function.update_of_ne hg _ _
  have hf : A F = col := Function.update_self _ _ _
  refine ⟨A, ?_, fun x _ P _ => ?_⟩
  · intro G β i
    by_cases h : G = F
    · subst G
      rw [hf]
      unfold col
      split
      · exact hu
      · exact F.zero_mem
    · rw [he _ h]
      exact G.zero_mem
  · unfold comparisonSum
    rw [sum_eq_single F]
    · rw [hf, sum_eq_single α]
      · rw [sum_eq_single i₀]
        · simp [col]
        · intro i _ hi
          simp [col, hi]
        · simp
      · intro β _ hβ
        simp [col, hβ]
      · simp
    · intro G _ hg
      simp [he _ hg]
    · simp

end Generated

/-- Monomial exponents before the dimension of the last face is known. -/
def power (a : Fin n → ℕ) (x : Fin n → ℝ) : ℝ := ∏ i, x i ^ a i

theorem power_add_one (a : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) :
    power (a + Pi.single i 1) x = power a x * x i := by
  simp only [power, Pi.add_apply, pow_add, prod_mul_distrib]
  have he : ∏ j, x j ^ (Pi.single i (1 : ℕ)) j = x i := by
    rw [prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]

theorem power_sum_one (a : Fin n → ℕ) (i : Fin n) :
    (∑ j, (a + Pi.single i 1 : Fin n → ℕ) j) = (∑ j, a j) + 1 := by
  simp [Pi.single_apply, sum_add_distrib]

theorem Generated.monomial (F : Q.Face) {a : Fin n → ℕ} (ha : (∑ i, a i) = F.j - 1)
    {u : Normal d} (hu : u ∈ F.cone) :
    Generated Q K
      (fun x P => power a x * F.faceVolume P * supportGap (weightedSum K x) P u) := by
  have hb (i : Fin n) : a i ≤ F.j - 1 := ha ▸
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact Generated.atom F ⟨fun i => ⟨a i, Nat.lt_succ_of_le (hb i)⟩, ha⟩ hu

end Papers.HeineShephard.Comparison

end
