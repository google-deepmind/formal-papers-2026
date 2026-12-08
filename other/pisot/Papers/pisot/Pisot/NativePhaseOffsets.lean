/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeTorusPhase
public import Mathlib.Order.Interval.Set.Pi

public section

/-!
# Integer registration and finite near offsets from the constructed phase

Equality of the native torus phases gives an actual integer population
difference. The lift's physical height is zero, so its physical image is
exactly the displacement. Compactness then bounds the possible population
coordinates for bounded displacements. No coincidence-rank theorem is used.
-/
noncomputable section
open scoped BigOperators Matrix
open Set

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem physicalHeight_eq_int_dot (ℓ : Letter → ℝ) (z : Population) :
    physicalHeight ℓ z = ℓ ⬝ᵥ (fun i => (z i : ℝ)) := by
  simp [physicalHeight, Perron.populationHeight, dotProduct, Algebra.smul_def, mul_comm]

omit [AlphabetSize alphabetCard] in
theorem circle_one_eq_iff_sub_int (a b : ℝ) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔
      ∃ z : ℤ, (z : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]

theorem NativeTorusLift.same_phase_population {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (x y : Subshift σ) (s t : ℝ)
    (heq : d.phase (Quot.mk (roofRelation σ ℓ) (x, s)) =
      d.phase (Quot.mk (roofRelation σ ℓ) (y, t))) :
    ∃ z : Population,
      (∀ i, (z i : ℝ) = d.lift x i - d.lift y i +
        ((s-t) / (ℓ ⬝ᵥ d.frequency)) * d.frequency i) ∧
      physicalHeight ℓ z = s - t := by
  have hcoord (i : Letter) : ∃ z : ℤ, (z : ℝ) =
      d.lift x i + s / (ℓ ⬝ᵥ d.frequency) * d.frequency i -
      (d.lift y i + t / (ℓ ⬝ᵥ d.frequency) * d.frequency i) :=
    (circle_one_eq_iff_sub_int _ _).mp (congrFun heq i)
  choose z hz using hcoord
  have hz' (i) : (z i : ℝ) = d.lift x i - d.lift y i +
      ((s-t) / (ℓ ⬝ᵥ d.frequency)) * d.frequency i := by rw [hz]; ring
  refine ⟨z, hz', ?_⟩
  rw [physicalHeight_eq_int_dot]
  have hfun : (fun i => (z i : ℝ)) =
      d.lift x - d.lift y + ((s-t) / (ℓ ⬝ᵥ d.frequency)) • d.frequency :=
    funext hz'
  rw [hfun, dotProduct_add, dotProduct_sub, dotProduct_smul,
    d.height_zero, d.height_zero, sub_self, zero_add, smul_eq_mul]
  exact div_mul_cancel₀ _ d.mean_pos.ne'

theorem NativeTorusLift.exists_finite_near_phase_offsets
    {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (η : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ (x y : Subshift σ) (s t : ℝ),
      d.phase (Quot.mk (roofRelation σ ℓ) (x, s)) =
        d.phase (Quot.mk (roofRelation σ ℓ) (y, t)) →
      |s-t| ≤ η → s-t ∈ D := by
  obtain ⟨H, hH, hbound⟩ := (isCompact_range d.continuous_lift).isBounded.exists_pos_norm_le
  have hcoord (x : Subshift σ) (i : Letter) : |d.lift x i| ≤ H := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (d.lift x) i).trans (hbound _ ⟨x, rfl⟩)
  have hfreq (i : Letter) : d.frequency i ≤ 1 := by
    rw [← d.frequency_sum]
    exact Finset.single_le_sum (fun j _ => (d.frequency_pos j).le) (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * H + η / (ℓ ⬝ᵥ d.frequency))
  let box : Set Population := Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))
  have hbox : box.Finite := by
    simpa only [box, Set.pi_univ_Icc] using
      (Set.Finite.pi (fun _ : Letter => finite_Icc (-(N : ℤ)) (N : ℤ)))
  refine ⟨physicalHeight ℓ '' box, hbox.image _, ?_⟩
  intro x y s t heq hnear
  obtain ⟨z, hz, hheight⟩ := d.same_phase_population x y s t heq
  refine ⟨z, ?_, hheight⟩
  have hzi (i : Letter) : |(z i : ℝ)| ≤ (N : ℝ) := by
    have hterm : |((s-t) / (ℓ ⬝ᵥ d.frequency)) * d.frequency i| ≤
        η / (ℓ ⬝ᵥ d.frequency) := by
      rw [abs_mul, abs_div, abs_of_pos d.mean_pos, abs_of_pos (d.frequency_pos i)]
      calc
        |s-t| / (ℓ ⬝ᵥ d.frequency) * d.frequency i ≤
            |s-t| / (ℓ ⬝ᵥ d.frequency) * 1 :=
          mul_le_mul_of_nonneg_left (hfreq i) (div_nonneg (abs_nonneg _) d.mean_pos.le)
        _ ≤ η / (ℓ ⬝ᵥ d.frequency) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right hnear d.mean_pos.le
    rw [hz]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hcoord x i) (hcoord y i))) hterm)).trans (by linarith)
  change (∀ i, -(N : ℤ) ≤ z i) ∧ ∀ i, z i ≤ (N : ℤ)
  constructor
  · intro i
    exact_mod_cast (abs_le.mp (hzi i)).1
  · intro i
    exact_mod_cast (abs_le.mp (hzi i)).2

end Papers.pisot.Pisot.Native
