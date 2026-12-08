/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Native
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Ring

public section

/-! # The native Pisot substitution conjecture

The target below is a proposition; this file constructs its systems and
formulates the open proof obligation. The symbolic dynamics is the shift on
all legal bi-infinite words. The tiling flow is its geometric suspension
with tile lengths given by a positive left Perron vector.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open MeasureTheory
open scoped BigOperators ENNReal

/-- Some positive power of the incidence matrix has strictly positive entries. -/
@[expose] def IsPrimitive (σ : Substitution) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i j, 0 < ((incidence σ) ^ n) i j

/-- The characteristic polynomial over the rationals of the substitution incidence matrix. -/
@[expose] noncomputable def rationalCharpoly (σ : Substitution) : Polynomial ℚ :=
  ((incidence σ).map (Int.castRingHom ℚ)).charpoly

/-- The irreducible rational characteristic polynomial has root `β > 1`, and all other roots
have norm in `(0,1)`. -/
@[expose] def IsIrreduciblePisot (σ : Substitution) (β : ℝ) : Prop :=
  Irreducible (rationalCharpoly σ) ∧ 1 < β ∧
    (rationalCharpoly σ).eval₂ (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
    ∀ z : ℂ, (rationalCharpoly σ).eval₂ (algebraMap ℚ ℂ) z = 0 →
      z ≠ (β : ℂ) → 0 < ‖z‖ ∧ ‖z‖ < 1

/-- A positive length vector that is a left eigenvector of the incidence matrix with eigenvalue
`β`. -/
@[expose] def IsPerronLength (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) : Prop :=
  (∀ i, 0 < ℓ i) ∧ ∀ j, (∑ i, ℓ i * (incidence σ i j : ℝ)) = β * ℓ j

/-- The word is a contiguous factor of an iterated image of a letter. -/
@[expose] def LegalWord (σ : Substitution) (w : Word) : Prop :=
  ∃ (n : ℕ) (a : Letter) (p q : Word), iterWord σ n [a] = p ++ w ++ q

/-- The `n` consecutive letters of a two-sided row beginning at integer index `k`. -/
@[expose] def block (x : ℤ → Letter) (k : ℤ) (n : ℕ) : Word :=
  (List.range n).map (fun j => x (k + (j : ℤ)))

/-- Two-sided sequences over the alphabet whose finite blocks are all legal. -/
abbrev Subshift (σ : Substitution) :=
  {x : ℤ → Letter // ∀ (k : ℤ) (n : ℕ), LegalWord σ (block x k n)}

/-- Translate a legal two-sided sequence by `k` integer positions. -/
@[expose] def shiftBy (σ : Substitution) (k : ℤ) (x : Subshift σ) : Subshift σ :=
  ⟨fun j => x.val (k + j), by
    intro i n
    simpa only [block, add_assoc] using x.property (k + i) n⟩

/-- The one-step shift on the substitution subshift. -/
@[expose] def shift (σ : Substitution) : Subshift σ → Subshift σ := shiftBy σ 1

@[simp] theorem shiftBy_zero (σ : Substitution) (x : Subshift σ) : shiftBy σ 0 x = x := by
  apply Subtype.ext
  funext i
  simp [shiftBy]

theorem shiftBy_add (σ : Substitution) (k j : ℤ) (x : Subshift σ) :
    shiftBy σ (k + j) x = shiftBy σ k (shiftBy σ j x) := by
  apply Subtype.ext
  funext i
  simp [shiftBy, add_comm, add_left_comm]

theorem measurable_shiftBy (σ : Substitution) (k : ℤ) : Measurable (shiftBy σ k) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply (k + j)).comp measurable_subtype_coe

/-- Length of the letter at the central position of a row. -/
@[expose] def roof {σ : Substitution} (ℓ : Letter → ℝ) (x : Subshift σ) : ℝ := ℓ (x.val 0)

/-- Passing the right edge of the zeroth tile moves to the next symbol
and subtracts exactly the length of that tile from the offset. -/
@[expose] def roofRelation (σ : Substitution) (ℓ : Letter → ℝ)
    (p q : Subshift σ × ℝ) : Prop :=
  q.1 = shift σ p.1 ∧ q.2 = p.2 - roof ℓ p.1

/-- The real suspension obtained by identifying a roof crossing with one shift. -/
@[expose] def Suspension (σ : Substitution) (ℓ : Letter → ℝ) :=
  Quot (roofRelation σ ℓ)

instance suspensionTopology (σ : Substitution) (ℓ : Letter → ℝ) :
    TopologicalSpace (Suspension σ ℓ) :=
  TopologicalSpace.coinduced (Quot.mk (roofRelation σ ℓ)) inferInstance

instance suspensionMeasurableSpace (σ : Substitution) (ℓ : Letter → ℝ) :
    MeasurableSpace (Suspension σ ℓ) := borel _

/-- Real translation on the suspension induced by addition to the height coordinate. -/
@[expose] def translate (σ : Substitution) (ℓ : Letter → ℝ) (t : ℝ) :
    Suspension σ ℓ → Suspension σ ℓ :=
  Quot.lift (fun p : Subshift σ × ℝ => Quot.mk (roofRelation σ ℓ) (p.1, p.2 + t))
    (by
      intro p q h
      apply Quot.sound
      exact ⟨h.1, by change q.2 + t = p.2 + t - roof ℓ p.1; rw [h.2]; ring⟩)

theorem translate_zero (σ : Substitution) (ℓ : Letter → ℝ) (x : Suspension σ ℓ) :
    translate σ ℓ 0 x = x := by
  induction x using Quot.ind with
  | _ p =>
    cases p
    simp [translate]; rfl

theorem translate_add (σ : Substitution) (ℓ : Letter → ℝ) (s t : ℝ)
    (x : Suspension σ ℓ) :
    translate σ ℓ (s + t) x = translate σ ℓ s (translate σ ℓ t x) := by
  induction x using Quot.ind with
  | _ p => simp [translate, add_comm, add_left_comm]; rfl

/-- A probability measure on the subshift that is preserved by one shift. -/
@[expose] def ShiftInvariantProbability (σ : Substitution) (μ : Measure (Subshift σ)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving (shift σ) μ μ

/-- A probability measure on the suspension that is preserved by translation at every real time.
-/
@[expose] def FlowInvariantProbability (σ : Substitution) (ℓ : Letter → ℝ)
    (μ : Measure (Suspension σ ℓ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t : ℝ, MeasurePreserving (translate σ ℓ t) μ μ

/-- Nonzero complex L² functions satisfying the shift eigen-equation for a unit eigenvalue. -/
@[expose] def ShiftEigenfunctions (σ : Substitution) (μ : Measure (Subshift σ)) :
    Set (Lp ℂ 2 μ) :=
  {f | f ≠ 0 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ x ∂μ, f (shift σ x) = z * f x}

/-- Nonzero complex L² functions transforming by a single real frequency under every
translation. -/
@[expose] def FlowEigenfunctions (σ : Substitution) (ℓ : Letter → ℝ)
    (μ : Measure (Suspension σ ℓ)) : Set (Lp ℂ 2 μ) :=
  {f | f ≠ 0 ∧ ∃ ω : ℝ, ∀ t : ℝ, ∀ᵐ x ∂μ,
    f (translate σ ℓ t x) = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f x}

/-- There is a unique shift-invariant probability and its complex L² eigenfunctions span
densely. -/
@[expose] def SymbolicPurePoint (σ : Substitution) : Prop :=
  ∃ μ : Measure (Subshift σ), ShiftInvariantProbability σ μ ∧
    (∀ ν, ShiftInvariantProbability σ ν → ν = μ) ∧
    Dense (↑(Submodule.span ℂ (ShiftEigenfunctions σ μ)) : Set (Lp ℂ 2 μ))

/-- There is a unique translation-invariant probability and its complex L² eigenfunctions span
densely. -/
@[expose] def TilingPurePoint (σ : Substitution) (ℓ : Letter → ℝ) : Prop :=
  ∃ μ : Measure (Suspension σ ℓ), FlowInvariantProbability σ ℓ μ ∧
    (∀ ν, FlowInvariantProbability σ ℓ ν → ν = μ) ∧
    Dense (↑(Submodule.span ℂ (FlowEigenfunctions σ ℓ μ)) : Set (Lp ℂ 2 μ))

/-- Native target for every positive alphabet size, including nonunimodular substitutions.
The only hypotheses concern the substitution's own incidence matrix.
Both conclusions require the existence and uniqueness of the invariant
probability as well as density of the actual dynamical eigenfunctions. -/
@[expose] def NativePisotConjecture : Prop :=
  ∀ {alphabetCard : ℕ} [AlphabetSize alphabetCard] (σ : Substitution) (β : ℝ),
    IsPrimitive σ → IsIrreduciblePisot σ β →
    SymbolicPurePoint σ ∧ (∃ ℓ, IsPerronLength σ β ℓ) ∧
      ∀ ℓ, IsPerronLength σ β ℓ → TilingPurePoint σ ℓ

/-- The same spectral conclusions for alphabets with at least two letters. -/
@[expose] def NativeNontrivialPisotConjecture : Prop :=
  ∀ {alphabetCard : ℕ} [AlphabetSize alphabetCard] [Nat.AtLeastTwo alphabetCard]
    (σ : Substitution) (β : ℝ),
    IsPrimitive σ → IsIrreduciblePisot σ β →
    SymbolicPurePoint σ ∧ (∃ ℓ, IsPerronLength σ β ℓ) ∧
      ∀ ℓ, IsPerronLength σ β ℓ → TilingPurePoint σ ℓ

end Papers.pisot.Pisot.Native
