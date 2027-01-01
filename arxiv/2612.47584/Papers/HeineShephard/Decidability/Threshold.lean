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

public import Papers.HeineShephard.Foundations.Elementary
public import Papers.HeineShephard.PlanarRealization.HeineForms
public import Papers.HeineShephard.Decidability.Bounds

namespace Papers.HeineShephard

/-! # Rational decidability in small dimensions and the cubic threshold

The dimensions are fixed. Every rational array uses the same input
coding as Theorem 3, including arrays with negative coefficients. -/

@[expose] public section Threshold
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding

namespace Decision

open Papers.HeineShephard.Arithmetic

variable {α σ : Type} [Primcodable α] {n d : ℕ}

theorem polynomial {x : α → σ → ℚ} (hx : ∀ i, RationalPrimrec (fun c => x c i))
    (p : MvPolynomial σ ℚ) : RationalPrimrec (fun c => MvPolynomial.eval (x c) p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa only [MvPolynomial.eval_C] using (RationalPrimrec.const (α := α) q)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (hx i)

theorem sign_test {f : α → ℚ} (hf : RationalPrimrec f) (s : SignType) :
    PrimrecPred (fun c => SignType.sign (f c) = s) := by
  rcases SignType.trichotomy s with rfl|rfl|rfl
  · exact (rational_pos hf.neg).of_eq fun c => by simp [sign_eq_neg_one_iff]
  · exact (rational_eq hf (RationalPrimrec.const 0)).of_eq fun c => sign_eq_zero_iff.symm
  · exact (rational_pos hf).of_eq fun c => sign_eq_one_iff.symm

/-- For a fixed finite family the accepting sign patterns form a finite
set, even if the proof that the table exists used quantifier elimination. -/
theorem table {ι : Type} [Finite ι] {x : α → σ → ℚ}
    (hx : ∀ i, RationalPrimrec (fun c => x c i)) (p : ι → MvPolynomial σ ℚ)
    (accept : (ι → SignType) → Prop) :
    PrimrecPred (fun c => accept (fun i => SignType.sign (MvPolynomial.eval (x c) (p i)))) := by
  let := Fintype.ofFinite ι
  classical
  let test := fun c i => SignType.sign (MvPolynomial.eval (x c) (p i))
  have h : PrimrecPred (fun c => ∀ v : {v // accept v}, ¬ ∀ i, test c i = v.val i) :=
    finite_all fun v => (finite_all fun i => sign_test (polynomial hx (p i)) (v.val i)).not
  apply h.not.of_eq
  intro c
  change (¬ ∀ v : {v // accept v}, ¬ ∀ i, test c i = v.val i) ↔ accept (test c)
  rw [not_forall]
  simp only [not_not]
  exact ⟨fun ⟨v,hv⟩ => (funext hv).symm ▸ v.property,fun hc => ⟨⟨test c,hc⟩,fun _ => rfl⟩⟩

/-- Finite sign test on the independent entries of a symmetric matrix. -/
theorem matrix [Finite σ] (hn : 0 < n) (e : Sym2 (Fin n) ≃ σ) {x : α → σ → ℚ}
    (hx : ∀ i, RationalPrimrec (fun c => x c i)) :
    PrimrecPred (fun c => Planar.IsMixedArea
      (Planar.symEntries e ((algebraMap ℚ ℝ) ∘ x c))) := by
  obtain ⟨F,A,-,he⟩ := Planar.matrix_sign_table hn e
  exact (table hx (fun p : F => p.val) (· ∈ A)).of_eq fun c => (he (x c)).symm

theorem planar (hn : 0 < n) : PrimrecPred (membership n 2) := by
  obtain ⟨F,A,he⟩ := Planar.planar_semialgebraic_Q n hn
  apply (table (x := rationalDecode (n := n) (d := 2)) decode_primrec
    (fun p : F => p.val) A).of_eq
  intro c
  change _ ↔ realDecode c ∈ VolumeLocus n 2
  rw [he]
  change _ ↔ A (fun p : F => SignType.sign
    (Planar.RationalSigns.ev ((algebraMap ℚ ℝ) ∘ rationalDecode c) p.val))
  simp_rw [Planar.sign_at_rat]

theorem small_primrec (hn : 0 < n) (hd : 0 < d) (hs : min n d ≤ 2) :
    PrimrecPred (membership n d) := by
  by_cases h : n = 1 ∨ d = 1
  · apply (nonnegative_primrec n d).of_eq
    intro c
    change Nonnegative c ↔ realDecode c ∈ VolumeLocus n d
    simp only [nonnegative_iff,elementary_cases hd h,realDecode,Rat.cast_nonneg]
  rcases (show n = 2 ∨ d = 2 by omega) with rfl|rfl
  · exact binary_primrec hd
  · exact planar hn

theorem small_decidable (hn : 0 < n) (hd : 0 < d) (hs : min n d ≤ 2) :
    ComputablePred (fun c : ArrayCode n d => Realizable c) :=
  (small_primrec hn hd hs).computablePred

/-- Adjoining one unused body variable preserves both answers. -/
theorem adjoin_point (n d : ℕ) :
    ∃ f : ArrayCode n d → ArrayCode (n+1) d, Primrec f ∧
      ∀ c, rationalDecode (f c) = pad 1 (rationalDecode c) ∧
        (Realizable (f c) ↔ Realizable c) := by
  obtain ⟨f,hf,he⟩ := output_program
    (pad_primrec (c := rationalDecode (n := n) (d := d)) decode_primrec 1)
  refine ⟨f,hf,fun c => ⟨he c,?_⟩⟩
  change realArray (rationalDecode (f c)) ∈ VolumeLocus (n+1) d ↔ _
  rw [he,pad_cast,pad_iff]
  rfl

/-- The closing observation after Question 2. The least undecidable
size is bounded, without asserting which size it is. -/
theorem cubic_threshold :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ n₀ ≤ 17 ∧ ∀ n : ℕ,
      (¬ ComputablePred (fun c : ArrayCode n 3 => Realizable c)) ↔ n₀ ≤ n :=
  question_two_bounds

end Decision

end
end Threshold

end Papers.HeineShephard
