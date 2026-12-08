/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativePerron
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

/-!
# Exact whole-tile mass of a finite native signed chain

Every Laurent coefficient is first combined at its actual population vertex
and letter. Its absolute value is then spread over that whole native tile.
The integral equals the length-weighted coefficient norm.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The physical tile interval, open at the start and closed at the end. -/
@[expose] def tileInterval (ℓ : Letter → ℝ) (u : Population) (i : Letter) : Set ℝ :=
  Ioc (physicalHeight ℓ u) (physicalHeight ℓ u + ℓ i)

/-- Sum the absolute edge coefficients of the chain over tiles covering the physical point. -/
@[expose] def tileMass (ℓ : Letter → ℝ) (C : Chain) (t : ℝ) : ℝ :=
  ∑ i, ∑ u ∈ (C i).coeff.support,
    |((C i).coeff u : ℝ)| *
      (tileInterval ℓ u i).indicator (fun _ => (1 : ℝ)) t

theorem integrable_tile_indicator (ℓ : Letter → ℝ) (u : Population) (i : Letter) :
    Integrable ((tileInterval ℓ u i).indicator (fun _ => (1 : ℝ))) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const measure_Ioc_lt_top.ne

theorem integrable_tileMass (ℓ : Letter → ℝ) (C : Chain) :
    Integrable (tileMass ℓ C) := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro u _
  exact (integrable_tile_indicator ℓ u i).const_mul |((C i).coeff u : ℝ)|

theorem integral_tileMass (ℓ : Letter → ℝ) (hlen : ∀ i, 0 ≤ ℓ i) (C : Chain) :
    (∫ t, tileMass ℓ C t) =
      ∑ i, ∑ u ∈ (C i).coeff.support, |((C i).coeff u : ℝ)| * ℓ i := by
  unfold tileMass
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro u _
      rw [integral_const_mul, integral_indicator_const (1 : ℝ)
        (show MeasurableSet (tileInterval ℓ u i) from measurableSet_Ioc)]
      simp only [tileInterval, smul_eq_mul, mul_one]
      rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (hlen i))]
      simp
    · intro u _
      exact (integrable_tile_indicator ℓ u i).const_mul |((C i).coeff u : ℝ)|
  · intro i _
    apply integrable_finsetSum
    intro u _
    exact (integrable_tile_indicator ℓ u i).const_mul |((C i).coeff u : ℝ)|

/-- Exact integral comparison with the native coefficient norm. -/
theorem minLength_mul_chainL1_le_integral_tileMass
    (ℓ : Letter → ℝ) (C : Chain) (m : ℝ) (hm : 0 ≤ m)
    (hlen : ∀ i, m ≤ ℓ i) :
    m * Strip.chainL1 C ≤ ∫ t, tileMass ℓ C t := by
  rw [integral_tileMass ℓ (fun i => hm.trans (hlen i))]
  rw [Strip.native_chainL1_eq]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro u _
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (hlen i) (abs_nonneg ((C i).coeff u : ℝ))

/-- A finite mismatch region controlling actual whole-tile multiplicity controls
the native coefficient norm. The pointwise geometric domination is an explicit
hypothesis, and is not asserted here for a substitution tiling packet. -/
theorem chainL1_le_of_tileMass_domination
    (ℓ : Letter → ℝ) (C : Chain) (m N : ℝ) (hm : 0 ≤ m)
    (hlen : ∀ i, m ≤ ℓ i) (E : Set ℝ) (hE : MeasurableSet E)
    (hfinite : volume E ≠ ⊤)
    (hdom : ∀ t, tileMass ℓ C t ≤ E.indicator (fun _ => N) t) :
    m * Strip.chainL1 C ≤ N * volume.real E := by
  have hI : Integrable (E.indicator (fun _ => N)) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hfinite)
  calc
    m * Strip.chainL1 C ≤ ∫ t, tileMass ℓ C t :=
      minLength_mul_chainL1_le_integral_tileMass ℓ C m hm hlen
    _ ≤ ∫ t, E.indicator (fun _ => N) t :=
      integral_mono (integrable_tileMass ℓ C) hI hdom
    _ = N * volume.real E := by
      rw [integral_indicator_const N hE, smul_eq_mul, mul_comm]

/-- A finite mismatch region controlling actual whole-tile multiplicity controls
the native coefficient norm. The almost-everywhere geometric domination is an explicit
hypothesis, and is not asserted here for a substitution tiling packet. -/
theorem chainL1_le_of_tileMass_domination_ae
    (ℓ : Letter → ℝ) (C : Chain) (m N : ℝ) (hm : 0 ≤ m)
    (hlen : ∀ i, m ≤ ℓ i) (E : Set ℝ) (hE : MeasurableSet E)
    (hfinite : volume E ≠ ⊤)
    (hdom : ∀ᵐ t ∂volume, tileMass ℓ C t ≤ E.indicator (fun _ => N) t) :
    m * Strip.chainL1 C ≤ N * volume.real E := by
  have hI : Integrable (E.indicator (fun _ => N)) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hfinite)
  calc
    m * Strip.chainL1 C ≤ ∫ t, tileMass ℓ C t :=
      minLength_mul_chainL1_le_integral_tileMass ℓ C m hm hlen
    _ ≤ ∫ t, E.indicator (fun _ => N) t :=
      integral_mono_ae (integrable_tileMass ℓ C) hI hdom
    _ = N * volume.real E := by
      rw [integral_indicator_const N hE, smul_eq_mul, mul_comm]


end Papers.pisot.Pisot.Native
