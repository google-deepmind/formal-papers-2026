/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ParitySensitivity
public import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Decoding across neighboring messages

Nearest-codeword decoding is the mechanism behind the distance estimate in Lemma 4.16.
This file applies that mechanism directly to the outputs of the four-variable parity instances.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory TauCeti
open scoped BigOperators

local instance {V : Type} [Finite V] : Finite (HammingAssignment V) :=
  Finite.of_equiv (V → Bool) Hamming.toHamming

private theorem integrable_on_finite {α : Type} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun x => ‖f x‖)).bddAbove
  exact (integrable_const B).mono' (measurable_of_countable f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hB ⟨x, rfl⟩)

/-- Integrate a pointwise transport lower bound with a separate penalty for each marginal. -/
theorem le_wasserstein_add_integrals {V : Type} [Fintype V] (μ ν : OutputLaw V)
    (d : ℝ) (p q : HammingAssignment V → ℝ)
    (h : ∀ x y,
      d ≤ (hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) : ℝ) + p x + q y) :
    d ≤ wasserstein μ ν + (∫ x, p x ∂μ.measure) + ∫ y, q y ∂ν.measure := by
  obtain ⟨π, hπ, hW⟩ := exists_wasserstein_optimal_coupling μ ν
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let c (z : HammingAssignment V × HammingAssignment V) : ℝ :=
    hammingDist (Hamming.ofHamming z.1) (Hamming.ofHamming z.2)
  have hc : Integrable c π := integrable_on_finite π c
  have hp := hπ.integrable_comp_fst (integrable_on_finite μ.measure p)
  have hq := hπ.integrable_comp_snd (integrable_on_finite ν.measure q)
  have hi : (∫ _ : HammingAssignment V × HammingAssignment V, d ∂π) ≤
      ∫ z, c z + p z.1 + q z.2 ∂π :=
    integral_mono (integrable_const d) ((hc.add hp).add hq) (fun z => h z.1 z.2)
  have heq : (∫ z, c z + p z.1 + q z.2 ∂π) =
      (∫ z, c z ∂π) + (∫ z, p z.1 ∂π) + ∫ z, q z.2 ∂π := by
    have hfirst := integral_add hc hp
    change (∫ z, c z + p z.1 ∂π) = _ at hfirst
    have hsecond := integral_add (hc.add hp) hq
    change (∫ z, c z + p z.1 + q z.2 ∂π) = (∫ z, c z + p z.1 ∂π) + _ at hsecond
    rw [hsecond, hfirst]
  rw [heq, hπ.integral_comp_fst (measurable_of_countable p).aestronglyMeasurable,
    hπ.integral_comp_snd (measurable_of_countable q).aestronglyMeasurable] at hi
  simpa [hW, c] using hi

namespace SystematicParityTests

variable {n k m : ℕ}

private theorem exists_nearestMessage (C : SystematicParityTests n k m) (w : Fin n → Bool) :
    ∃ σ, hammingDist w (C.encode σ) = TauCeti.hammingDistInf w (Set.range C.encode) := by
  obtain ⟨_, ⟨σ, rfl⟩, h⟩ :=
    TauCeti.exists_mem_hammingDist_eq_hammingDistInf w (Set.range_nonempty C.encode)
  exact ⟨σ, h⟩

/-- A message whose codeword minimizes Hamming distance to the given word. -/
def nearestMessage (C : SystematicParityTests n k m) (w : Fin n → Bool) : Fin k → Bool :=
  (C.exists_nearestMessage w).choose

theorem nearestMessage_spec (C : SystematicParityTests n k m) (w : Fin n → Bool) :
    hammingDist w (C.encode (C.nearestMessage w)) =
      TauCeti.hammingDistInf w (Set.range C.encode) := (C.exists_nearestMessage w).choose_spec

/-- Distance from the decoded and message-patched assignment to the closest codeword. -/
def decodingError (C : SystematicParityTests n k m) (σ : Fin k → Bool)
    (x : Variable n m → Bool) : ℝ :=
  let w := patchMessage σ (decode x)
  hammingDist w (C.encode (C.nearestMessage w))

/-- Indicator that the nearest codeword gives the wrong message bit at `i`. -/
def decodingBitError (C : SystematicParityTests n k m) (σ : Fin k → Bool) (i : Fin k)
    (x : Variable n m → Bool) : ℝ :=
  if C.nearestMessage (patchMessage σ (decode x)) i = σ i then 0 else 1

/-- The systematic prefix cannot have more decoding errors than the whole word. -/
theorem sum_decodingBitError_le (C : SystematicParityTests n k m) (σ : Fin k → Bool)
    (x : Variable n m → Bool) :
    (∑ i : Fin k, C.decodingBitError σ i x) ≤ C.decodingError σ x := by
  let u := patchMessage σ (decode x)
  let a := C.nearestMessage u
  change (∑ i : Fin k, (if a i = σ i then (0 : ℝ) else 1)) ≤
    (hammingDist u (C.encode a) : ℝ)
  have hsum : (∑ i : Fin k, (if a i = σ i then (0 : ℝ) else 1)) =
      ((Finset.univ.filter (fun i => a i ≠ σ i)).card : ℝ) := by
    calc
      _ = ∑ i : Fin k, (if a i ≠ σ i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ => by by_cases hi : a i = σ i <;> simp [hi]
      _ = ∑ _i ∈ Finset.univ.filter (fun i => a i ≠ σ i), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp
  rw [hsum, Nat.cast_le, hammingDist]
  apply Finset.card_le_card_of_injOn (Fin.castLE C.message_le)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change patchMessage σ (decode x) (Fin.castLE C.message_le i) ≠ _
    rw [patchMessage_castLE, C.systematic]
    exact Ne.symm hi
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun t : Fin n => t.val) hij)

/-- Either a neighboring pair decodes to distinct codewords, or one decoding errs at the
flipped message bit. The added `1` accounts for replacing the two message prefixes. -/
theorem dist_le_of_neighboring_assignments (C : SystematicParityTests n k m) (d : ℝ)
    (hd : 0 ≤ d)
    (hsep : ∀ σ τ, σ ≠ τ → d ≤ (hammingDist (C.encode σ) (C.encode τ) : ℝ))
    (σ : Fin k → Bool) (i : Fin k) (x y : Variable n m → Bool) :
    let τ := Function.update σ i (!σ i)
    d ≤ (hammingDist x y : ℝ) + 1 + C.decodingError σ x + C.decodingError τ y +
      d * (C.decodingBitError σ i x + C.decodingBitError τ i y) := by
  let τ := Function.update σ i (!σ i)
  let u := patchMessage σ (decode x)
  let v := patchMessage τ (decode y)
  let a := C.nearestMessage u
  let b := C.nearestMessage v
  change d ≤ (hammingDist x y : ℝ) + 1 + (hammingDist u (C.encode a) : ℝ) +
    (hammingDist v (C.encode b) : ℝ) + d * ((if a i = σ i then 0 else 1) +
    (if b i = τ i then 0 else 1))
  have hu : 0 ≤ (hammingDist u (C.encode a) : ℝ) := Nat.cast_nonneg _
  have hv : 0 ≤ (hammingDist v (C.encode b) : ℝ) := Nat.cast_nonneg _
  have hbit (p : Prop) [Decidable p] : (0 : ℝ) ≤ (if p then 0 else 1) := by split <;> simp
  by_cases hab : a = b
  · have hne : σ i ≠ τ i := by
      simp only [τ, Function.update_self]
      cases σ i <;> decide
    have hfailed : 1 ≤ (if a i = σ i then (0 : ℝ) else 1) + (if b i = τ i then 0 else 1) := by
      by_cases ha : a i = σ i
      · have hb : b i ≠ τ i := fun h => hne (ha.symm.trans ((congrFun hab i).trans h))
        simp [ha, hb]
      · simp [ha, hbit]
    have h := mul_le_mul_of_nonneg_left hfailed hd
    linarith [Nat.cast_nonneg (α := ℝ) (hammingDist x y)]
  · have huv : (hammingDist u v : ℝ) ≤ (hammingDist x y : ℝ) + 1 := by
      exact_mod_cast (hammingDist_patchMessage_flip_le C.message_le σ i (decode x)
        (decode y)).trans (Nat.add_le_add_right (hammingDist_decode_le x y) 1)
    have h₁ : (hammingDist (C.encode a) (C.encode b) : ℝ) ≤
        (hammingDist u (C.encode a) : ℝ) + (hammingDist u (C.encode b) : ℝ) := by
      exact_mod_cast hammingDist_triangle_left (C.encode a) (C.encode b) u
    have h₂ : (hammingDist u (C.encode b) : ℝ) ≤
        (hammingDist u v : ℝ) + (hammingDist v (C.encode b) : ℝ) := by
      exact_mod_cast hammingDist_triangle u v (C.encode b)
    have hp := mul_nonneg hd (add_nonneg (hbit (a i = σ i)) (hbit (b i = τ i)))
    linarith [hsep a b hab]

/-- The pointwise decoding inequality averaged over an optimal coupling of the two laws. -/
theorem dist_le_of_neighboring_laws (C : SystematicParityTests n k m) (d : ℝ) (hd : 0 ≤ d)
    (hsep : ∀ σ τ, σ ≠ τ → d ≤ (hammingDist (C.encode σ) (C.encode τ) : ℝ))
    (σ : Fin k → Bool) (i : Fin k) (μ ν : OutputLaw (Variable n m)) :
    let τ := Function.update σ i (!σ i)
    d ≤ wasserstein μ ν + 1 +
      (∫ x, C.decodingError σ (Hamming.ofHamming x) ∂μ.measure) +
      (∫ y, C.decodingError τ (Hamming.ofHamming y) ∂ν.measure) +
      d * ((∫ x, C.decodingBitError σ i (Hamming.ofHamming x) ∂μ.measure) +
        (∫ y, C.decodingBitError τ i (Hamming.ofHamming y) ∂ν.measure)) := by
  let τ := Function.update σ i (!σ i)
  let p := fun x : HammingAssignment (Variable n m) =>
    C.decodingError σ (Hamming.ofHamming x) + d * C.decodingBitError σ i (Hamming.ofHamming x)
  let q := fun y : HammingAssignment (Variable n m) =>
    C.decodingError τ (Hamming.ofHamming y) + d * C.decodingBitError τ i (Hamming.ofHamming y)
  have h := le_wasserstein_add_integrals μ ν (d - 1) p q (by
    intro x y
    dsimp only [p, q]
    have h := C.dist_le_of_neighboring_assignments d hd hsep σ i
      (Hamming.ofHamming x) (Hamming.ofHamming y)
    dsimp at h
    linarith only [h, mul_add d (C.decodingBitError σ i (Hamming.ofHamming x))
      (C.decodingBitError τ i (Hamming.ofHamming y))])
  dsimp only [p, q] at h
  rw [integral_add (integrable_on_finite μ.measure _) (integrable_on_finite μ.measure _),
    integral_add (integrable_on_finite ν.measure _) (integrable_on_finite ν.measure _),
    integral_const_mul, integral_const_mul] at h
  dsimp only
  rw [mul_add]
  linarith

/-- A uniform bound `E` on the expected distance to the closest codeword yields a large
average sensitivity on some message instance. This is the averaging step after decoding. -/
theorem exists_sensitivity_of_decodingError_le (C : SystematicParityTests n k m) (A : Algorithm)
    (hk : 0 < k) (d E : ℝ) (hd : 0 ≤ d)
    (hsep : ∀ σ τ, σ ≠ τ → d ≤ (hammingDist (C.encode σ) (C.encode τ) : ℝ))
    (hE : ∀ σ, (∫ x, C.decodingError σ (Hamming.ofHamming x)
      ∂(A (C.parityInstance σ)).measure) ≤ E) :
    ∃ σ, (k : ℝ) * (d - 1 - 2 * E) - 2 * d * E ≤
      2 * (2 * (m : ℝ) + k) * averageSensitivity A (C.parityInstance σ) := by
  let μ := fun σ => A (C.parityInstance σ)
  let bit := fun σ i => ∫ x, C.decodingBitError σ i (Hamming.ofHamming x) ∂(μ σ).measure
  let adjacent := fun σ i => wasserstein (μ σ) (μ (Function.update σ i (!σ i)))
  let sens := fun σ => averageSensitivity A (C.parityInstance σ)
  let N : ℝ := Fintype.card (Fin k → Bool)
  let M : ℝ := 2 * (m : ℝ) + k
  have hpoint (σ : Fin k → Bool) (i : Fin k) :
      d - 1 - 2 * E ≤ adjacent σ i + d * bit σ i +
        d * bit (Function.update σ i (!σ i)) i := by
    let τ := Function.update σ i (!σ i)
    have h := C.dist_le_of_neighboring_laws d hd hsep σ i (μ σ) (μ τ)
    change d ≤ adjacent σ i + 1 +
      (∫ x, C.decodingError σ (Hamming.ofHamming x) ∂(μ σ).measure) +
      (∫ x, C.decodingError τ (Hamming.ofHamming x) ∂(μ τ).measure) +
      d * (bit σ i + bit τ i) at h
    rw [mul_add] at h
    exact by linarith only [h, hE σ, hE τ]
  have hbits (σ : Fin k → Bool) : (∑ i : Fin k, bit σ i) ≤ E := by
    have hEq : (∫ x, ∑ i : Fin k, C.decodingBitError σ i (Hamming.ofHamming x)
        ∂(μ σ).measure) =
        ∑ i : Fin k, bit σ i := integral_finsetSum Finset.univ fun i _ =>
        integrable_on_finite (μ σ).measure
          (fun x => C.decodingBitError σ i (Hamming.ofHamming x))
    rw [← hEq]
    exact (integral_mono (integrable_on_finite _ _) (integrable_on_finite _ _)
      (fun x => C.sum_decodingBitError_le σ (Hamming.ofHamming x))).trans (hE σ)
  have hB : (∑ σ : Fin k → Bool, ∑ i : Fin k, bit σ i) ≤ N * E := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N] using
      (Finset.sum_le_sum (s := Finset.univ) fun σ _ => hbits σ)
  have hsum : N * ((k : ℝ) * (d - 1 - 2 * E)) ≤
      (∑ σ : Fin k → Bool, ∑ i : Fin k, adjacent σ i) +
        d * (∑ σ : Fin k → Bool, ∑ i : Fin k, bit σ i) +
        d * (∑ σ : Fin k → Bool, ∑ i : Fin k, bit σ i) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_message_flip,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm, N] using
      (Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint σ i)
  have hW : (∑ σ : Fin k → Bool, ∑ i : Fin k, adjacent σ i) ≤
      2 * M * ∑ σ : Fin k → Bool, sens σ := C.sum_neighbor_wasserstein_le A hk
  have h : N * ((k : ℝ) * (d - 1 - 2 * E) - 2 * d * E) ≤
      2 * M * ∑ σ : Fin k → Bool, sens σ := by
    linarith only [hsum, hW, mul_le_mul_of_nonneg_left hB hd]
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ sens Finset.univ_nonempty
  have hmaxsum : (∑ τ : Fin k → Bool, sens τ) ≤ N * sens σ := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N] using
      Finset.sum_le_sum (fun τ hτ => hmax τ hτ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 ≤ 2 * M := by dsimp [M]; positivity
  refine ⟨σ, (mul_le_mul_iff_right₀ hN).mp ?_⟩
  exact h.trans ((mul_le_mul_of_nonneg_left hmaxsum hM).trans_eq (by ring))

/-- The local tester detects a word with probability at least `κ` times its relative distance
from the code. The inequality here is written after multiplying by the two positive sizes. -/
@[expose] def HasTestSoundness (C : SystematicParityTests n k m) (κ : ℝ) : Prop :=
  ∀ w, κ * m * (TauCeti.hammingDistInf w (Set.range C.encode) : ℝ) ≤
    (n : ℝ) * (C.failedTests w).card

/-- The approximation guarantee for the original CSP controls the expected distance that
remains after XOR decoding, patching the message, and choosing a nearest codeword. -/
theorem expected_decodingError_le_of_approximation (C : SystematicParityTests n k m)
    (A : Algorithm) (σ : Fin k → Bool) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 ≤ ε) (hm : 0 < m)
    (D : ℕ) (hD : 1 ≤ D) (hdegree : ∀ v, (C.testsAt v).card ≤ D) (hcount : k ≤ 3 * m)
    (hsound : C.HasTestSoundness κ) (hA : Approximates A parityLanguage ε) :
    (∫ x, C.decodingError σ (Hamming.ofHamming x) ∂(A (C.parityInstance σ)).measure) ≤
      5 * (D : ℝ) * ε * n / κ := by
  let I := C.parityInstance σ
  let μ := A I
  let r := (n : ℝ) * D / (κ * m)
  have hr : 0 ≤ r := by positivity
  have hmκ : 0 < κ * (m : ℝ) := mul_pos hκ (Nat.cast_pos.mpr hm)
  have hpoint (x : Variable n m → Bool) :
      C.decodingError σ x ≤ r * (I.violations x : ℝ) := by
    let w := patchMessage σ (decode x)
    have ht := hsound w
    rw [← C.nearestMessage_spec] at ht
    change κ * (m : ℝ) * C.decodingError σ x ≤ (n : ℝ) * (C.failedTests w).card at ht
    have hp : ((C.failedTests w).card : ℝ) ≤ (D : ℝ) * (I.violations x : ℝ) := by
      exact_mod_cast C.failedTests_patchMessage_le σ x D hD hdegree
    have hmul := ht.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
    have hdiv : C.decodingError σ x ≤ (n * (D : ℝ) * (I.violations x : ℝ)) / (κ * m) := by
      apply (le_div_iff₀ hmκ).mpr
      simpa only [mul_left_comm, mul_assoc, mul_comm] using hmul
    exact hdiv.trans_eq (by dsimp [r]; ring)
  have hA' : expectedViolations I μ ≤ ε * (2 * (m : ℝ) + k) := by
    have hi := hA I (C.parityInstance_over σ) (C.parityInstance_satisfiable σ)
    have hicard : (I.card : ℝ) = 2 * (m : ℝ) + k := by
      exact_mod_cast (C.parityInstance_sizes σ).2
    simpa only [hicard, μ] using hi
  have hcount' : (2 : ℝ) * m + k ≤ 5 * m := by
    have hk : (k : ℝ) ≤ 3 * m := by exact_mod_cast hcount
    linarith
  calc
    _ ≤ ∫ x, r * (I.violations (Hamming.ofHamming x) : ℝ) ∂μ.measure :=
      integral_mono (integrable_on_finite μ.measure _) (integrable_on_finite μ.measure _)
        (fun x => hpoint (Hamming.ofHamming x))
    _ = r * expectedViolations I μ := by rw [integral_const_mul, expectedViolations]
    _ ≤ r * (ε * (2 * (m : ℝ) + k)) := mul_le_mul_of_nonneg_left hA' hr
    _ ≤ r * (ε * (5 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount' hε) hr
    _ = _ := by
      dsimp [r]
      field_simp [hκ.ne', (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne']

end SystematicParityTests

end

end

end Papers.arxiv_2609_32357
