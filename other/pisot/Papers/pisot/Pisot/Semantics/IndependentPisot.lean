/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib

public section

/-! An independent target. Elaborate this file with ONLY Mathlib on the path.
    It contains definitions and no postulates, admitted proofs, or project imports. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.pisot.Pisot.Independent

/-- The independent formulation's alphabet with `d` letters. -/
abbrev Alphabet (d : ℕ) := Fin d
/-- An assignment of a finite word to each letter of the independent alphabet. -/
abbrev Rule (d : ℕ) := Alphabet d → List (Alphabet d)

/-- Apply the substitution to a word the specified number of times. -/
@[expose] def expand {d : ℕ} (s : Rule d) (w : List (Alphabet d)) : ℕ → List (Alphabet d)
  | 0 => w
  | n + 1 => (expand s w n).flatMap s

/-- One common positive iterate of every letter contains every letter. -/
@[expose] def primitive {d : ℕ} (s : Rule d) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ a b : Alphabet d, b ∈ expand s [a] k

/-- Rational characteristic polynomial of the matrix that counts letters in substituted words.
-/
@[expose] def characteristic {d : ℕ} (s : Rule d) : Polynomial ℚ :=
  Matrix.charpoly (fun b a : Alphabet d => ((s a).count b : ℚ))

/-- The irreducible characteristic polynomial has root `theta > 1` and all other roots inside
the unit circle. -/
@[expose] def irreduciblePisotAt {d : ℕ} (s : Rule d) (theta : ℝ) : Prop :=
  let p := characteristic s
  Irreducible p ∧ 1 < theta ∧
    Polynomial.eval₂ (algebraMap ℚ ℂ) (theta : ℂ) p = 0 ∧
    ∀ z : ℂ, Polynomial.eval₂ (algebraMap ℚ ℂ) z p = 0 → z ≠ (theta : ℂ) → ‖z‖ < 1

/-- The word occurs consecutively in the expansion of some single letter. -/
@[expose] def legal {d : ℕ} (s : Rule d) (w : List (Alphabet d)) : Prop :=
  ∃ (a : Alphabet d) (n : ℕ) (u v : List (Alphabet d)), expand s [a] n = u ++ w ++ v

/-- The `n` consecutive letters beginning at integer position `j`. -/
@[expose] def window {d : ℕ} (x : ℤ → Alphabet d) (j : ℤ) (n : ℕ) : List (Alphabet d) :=
  List.ofFn (fun k : Fin n => x (j + (k.val : ℤ)))

/-- Bi-infinite sequences all of whose finite windows are legal. -/
abbrev Seq {d : ℕ} (s : Rule d) :=
  { x : ℤ → Alphabet d // ∀ (j : ℤ) (n : ℕ), legal s (window x j n) }

/-- The half-open suspension strip with height from zero up to the central tile length. -/
abbrev Strip {d : ℕ} (s : Rule d) (ell : Alphabet d → ℝ) :=
  { p : Seq s × ℝ // 0 ≤ p.2 ∧ p.2 < ell (p.1.val 0) }

/-- The tile lengths are positive and substitution scales every total tile length by `theta`. -/
@[expose] def goodLength {d : ℕ} (s : Rule d) (theta : ℝ) (ell : Alphabet d → ℝ) : Prop :=
  (∀ a, 0 < ell a) ∧ ∀ a, ((s a).map ell).sum = theta * ell a

/-- Signed distance from zero to the tile boundary with the given integer index. -/
@[expose] def boundary {d : ℕ} (ell : Alphabet d → ℝ) (x : ℤ → Alphabet d) : ℤ → ℝ
  | .ofNat n => (Finset.range n).sum (fun k => ell (x (k : ℤ)))
  | .negSucc n => - (Finset.range (n + 1)).sum (fun k => ell (x (-((k : ℤ) + 1))))

/-- Translation crosses the specified tile boundaries, shifts the row and keeps the residual
height. -/
@[expose] def physicalMotion {d : ℕ} {s : Rule d} {ell : Alphabet d → ℝ}
    (F : ℝ → Strip s ell → Strip s ell) : Prop :=
  ∀ t y, ∃ j : ℤ,
    let x := y.val.1.val
    let h := y.val.2
    boundary ell x j ≤ h + t ∧ h + t < boundary ell x (j + 1) ∧
    (∀ i : ℤ, (F t y).val.1.val i = x (i + j)) ∧ (F t y).val.2 = h + t - boundary ell x j

/-- Complex exponential of a real frequency at the given time, using cycles per unit time. -/
@[expose] def osc (frequency time : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (frequency : ℂ) * (time : ℂ))

/-- The complex linear span of the functions is dense in L² of the given measure. -/
@[expose] def spansL2 {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (E : Set (Lp ℂ 2 mu)) : Prop :=
  Dense ((Submodule.span ℂ E : Submodule ℂ (Lp ℂ 2 mu)) : Set (Lp ℂ 2 mu))

/-- The measure is a probability measure preserved by the shift. -/
@[expose] def shiftProbability {X : Type*} [MeasurableSpace X] (S : X → X)
    (mu : Measure X) : Prop :=
  IsProbabilityMeasure mu ∧ MeasurePreserving S mu mu

/-- The frequency eigenfunctions of the shift have dense complex linear span. -/
@[expose] def shiftPure {X : Type*} [MeasurableSpace X] (S : X → X) (mu : Measure X) : Prop :=
  spansL2 mu { f | ∃ frequency : ℝ, ∀ᵐ x ∂mu, f (S x) = osc frequency 1 * f x }

/-- The probability measure is invariant under every real time of the flow. -/
@[expose] def flowProbability {X : Type*} [MeasurableSpace X]
    (F : ℝ → X → X) (mu : Measure X) : Prop :=
  IsProbabilityMeasure mu ∧ ∀ t, MeasurePreserving (F t) mu mu

/-- The functions with a common frequency for all real times have dense complex linear span. -/
@[expose] def flowPure {X : Type*} [MeasurableSpace X] (F : ℝ → X → X) (mu : Measure X) : Prop :=
  spansL2 mu { f | ∃ frequency : ℝ, ∀ t : ℝ, ∀ᵐ x ∂mu, f (F t x) = osc frequency t * f x }

/-- The coordinate shift admits a unique invariant probability with pure point spectrum. -/
@[expose] def symbolic {d : ℕ} (s : Rule d) : Prop :=
  ∃ S : Seq s → Seq s,
    (∀ x i, (S x).val i = x.val (i + 1)) ∧
    (∃! mu : Measure (Seq s), shiftProbability S mu) ∧
    ∀ mu : Measure (Seq s), shiftProbability S mu → shiftPure S mu

/-- The physical strip motion admits a unique invariant probability with pure point spectrum. -/
@[expose] def physical {d : ℕ} (s : Rule d) (ell : Alphabet d → ℝ) : Prop :=
  ∃ F : ℝ → Strip s ell → Strip s ell,
    physicalMotion F ∧
    (∃! mu : Measure (Strip s ell), flowProbability F mu) ∧
    ∀ mu : Measure (Strip s ell), flowProbability F mu → flowPure F mu

/-- The symbolic and physical conclusions for every positive alphabet size and every positive
Perron length. -/
@[expose] def Target : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (s : Rule d) (theta : ℝ),
    (∀ a, s a ≠ []) → primitive s → irreduciblePisotAt s theta →
    symbolic s ∧ (∃ ell, goodLength s theta ell) ∧
      ∀ ell, goodLength s theta ell → physical s ell

end Papers.pisot.Pisot.Independent
