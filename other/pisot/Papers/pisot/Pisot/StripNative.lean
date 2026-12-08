/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Strip
public import Papers.pisot.Pisot.Native
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# Physical bands for the native finite-alphabet substitution operator

The label coordinates are the actual rational Laurent coordinates of
`Pisot.Native.Chain`. The whole-tile support bound follows from prefix occurrences
in the substitution words and holds for arbitrary signed chains.
-/

noncomputable section
open scoped BigOperators Pointwise
open Papers.pisot.Pisot.Native

namespace Papers.pisot.Pisot.Strip

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

/-- In native coordinates the norm is the sum of the real absolute values of
the rational coefficients at distinct positioned and labeled edges. -/
theorem native_chainL1_eq (P : Chain) :
    chainL1 P = ∑ i, ∑ u ∈ (P i).coeff.support, |((P i).coeff u : ℝ)| := rfl

/-- Extending a rational native Laurent polynomial to complex coefficients
preserves the coefficient norm. -/
theorem native_l1_complexification (P : Laurent) :
    l1 (AddMonoidAlgebra.mapRingHom Population (algebraMap ℚ ℂ) P) = l1 P := by
  change (P.coeff.mapRange (algebraMap ℚ ℂ) (map_zero _)).sum (fun _ z ↦ ‖z‖) = _
  rw [Finsupp.sum_mapRange_index (fun _ ↦ norm_zero)]
  exact Finset.sum_congr rfl fun u _ ↦ Complex.norm_ratCast (P.coeff u)

/-- Finite band division for arbitrary native chains, with an independent chain
and closed-band origin allowed at each inflation level. -/
theorem native_uniform_band_division (ell : Population →+ ℝ) (hinj : Function.Injective ell)
    (A : Laurent) (hA : A ≠ 0) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (σ : Substitution) (β : ℝ), 0 < β →
        (∀ u, ell (pushPopulation σ u) = β * ell u) →
      ∀ (n : ℕ) (a : ℝ) (P : Chain), (∀ i, InBand ell a (a + L * β ^ n) (P i)) →
        chainL1 P ≤ K * chainL1 (fun i ↦ (alpha σ)^[n] A * P i) := by
  obtain ⟨K, hK, h⟩ := uniform_chain_band_division (ι := Letter) ell hinj A hA L
  exact ⟨K, hK, fun σ ↦ h (pushPopulation σ)⟩

/-- Both the start and the right endpoint of every surviving labeled edge
lie between `a` and `b` when the letter lengths are nonnegative. -/
def WholeTileBand (ell : Population →+ ℝ) (a b : ℝ) (P : Chain) : Prop :=
  ∀ i u, u ∈ (P i).coeff.support → a ≤ ell u ∧ ell u + ell (step i) ≤ b

private theorem word_length_nonneg (ell : Population →+ ℝ) (hlen : ∀ i, 0 ≤ ell (step i))
    (w : Word) : 0 ≤ ell (population w) := by
  induction w with
  | nil => simp [population]
  | cons i w ih => simpa only [population, map_add] using add_nonneg (hlen i) ih

/-- The actual start and end of a letter occurrence lie inside its parent word. -/
theorem occurrence_inside_word (ell : Population →+ ℝ) (hlen : ∀ i, 0 ≤ ell (step i))
    {u v : Population} {i : Letter} {w : Word} (h : (v, i) ∈ occurrences u w) :
    ell u ≤ ell v ∧ ell v + ell (step i) ≤ ell u + ell (population w) := by
  induction w generalizing u with
  | nil => simp [occurrences] at h
  | cons j w ih =>
    rcases List.mem_cons.mp h with heq | htail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [population, map_add]
      exact ⟨le_rfl, by linarith only [word_length_nonneg ell hlen w]⟩
    · obtain ⟨hs, he⟩ := ih htail
      simp only [map_add] at hs he
      simp only [population, map_add]
      exact ⟨by linarith only [hs, hlen j], by linarith only [he]⟩

/-- Finite support gives a single closed interval containing all original whole
tiles, including in the zero-chain case. -/
theorem exists_wholeTileBand (ell : Population →+ ℝ) (P : Chain) :
    ∃ a b : ℝ, a ≤ b ∧ WholeTileBand ell a b P := by
  classical
  let points (i : Letter) :=
    (P i).coeff.support.image ell ∪ (P i).coeff.support.image (fun u ↦ ell u + ell (step i))
  let s : Finset ℝ := insert 0 (Finset.univ.biUnion points)
  have hs : s.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
  refine ⟨s.min' hs, s.max' hs, s.min'_le_max' hs, ?_⟩
  intro i u hu
  have hmem {x : ℝ} (hx : x ∈ points i) : x ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  exact ⟨s.min'_le _ (hmem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))),
    s.le_max' _ (hmem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))⟩

/-- Convolution with the prefix matrix only produces children of occupied
parents. Opposing signed coefficients can cancel during the convolution. -/
theorem WholeTileBand.edgeSubstitution {ell : Population →+ ℝ} {a b : ℝ} {P : Chain}
    (hP : WholeTileBand ell a b P) (σ : Substitution) {β : ℝ} (hβ : 0 ≤ β)
    (hscale : ∀ u, ell (pushPopulation σ u) = β * ell u) (hlen : ∀ i, 0 ≤ ell (step i)) :
    WholeTileBand ell (β * a) (β * b) (Native.edgeSubstitution σ P) := by
  classical
  intro i w hw
  rw [Native.edgeSubstitution, AddMonoidAlgebra.coeff_sum] at hw
  obtain ⟨j, _, hj⟩ := Finsupp.mem_support_finsetSum w hw
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset (prefixMatrix σ i j) (alpha σ (P j)) hj)
  change q ∈ ((P j).coeff.mapDomain (pushPopulation σ)).support at hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  have hocc := (wordChain_coeff_ne_zero_iff 0 p (σ j) i).mp (Finsupp.mem_support_iff.mp hp)
  obtain ⟨hpstart, hpend⟩ := occurrence_inside_word ell hlen hocc
  rw [map_zero] at hpstart
  rw [map_zero, zero_add, ← pushPopulation_step σ j, hscale] at hpend
  have hstart := mul_le_mul_of_nonneg_left (hP j v hv).1 hβ
  have hend := mul_le_mul_of_nonneg_left (hP j v hv).2 hβ
  rw [mul_add] at hend
  rw [map_add, hscale]
  exact ⟨by linarith only [hstart, hpstart], by linarith only [hend, hpend]⟩

theorem WholeTileBand.iterate {ell : Population →+ ℝ} {a b : ℝ} {P : Chain}
    (hP : WholeTileBand ell a b P) (σ : Substitution) {β : ℝ} (hβ : 0 ≤ β)
    (hscale : ∀ u, ell (pushPopulation σ u) = β * ell u) (hlen : ∀ i, 0 ≤ ell (step i))
    (n : ℕ) :
    WholeTileBand ell (β ^ n * a) (β ^ n * b) ((Native.edgeSubstitution σ)^[n] P) := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    simpa only [mul_assoc] using ih.edgeSubstitution σ hβ hscale hlen

/-- For every fixed native chain, all its actual inflation iterates satisfy
strip division. Its band is obtained internally from the finite parent chain. -/
theorem native_iterate_band_division (ell : Population →+ ℝ) (hinj : Function.Injective ell)
    (hlen : ∀ i, 0 ≤ ell (step i)) (A : Laurent) (hA : A ≠ 0) (C : Chain) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (σ : Substitution) (β : ℝ), 0 < β → (∀ u, ell (pushPopulation σ u) = β * ell u) →
      ∀ n : ℕ, chainL1 ((edgeSubstitution σ)^[n] C) ≤
        K * chainL1 (fun i ↦ (alpha σ)^[n] A * ((edgeSubstitution σ)^[n] C) i) := by
  obtain ⟨a, b, _, hC⟩ := exists_wholeTileBand ell C
  obtain ⟨K, hK, hbound⟩ := native_uniform_band_division ell hinj A hA (b - a)
  refine ⟨K, hK, ?_⟩
  intro σ β hβ hscale n
  apply hbound σ β hβ hscale n (β ^ n * a)
  intro i u hu
  obtain ⟨hs, he⟩ := WholeTileBand.iterate hC σ hβ.le hscale hlen n i u hu
  refine ⟨hs, ?_⟩
  rw [show β ^ n * a + (b - a) * β ^ n = β ^ n * b by ring]
  linarith only [he, hlen i]


end Papers.pisot.Pisot.Strip
