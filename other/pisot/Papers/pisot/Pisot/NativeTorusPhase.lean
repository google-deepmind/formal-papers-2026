/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralRoof
public import Mathlib.Topology.Instances.AddCircle.Real

public section

/-!
# A genuine torus phase constructed from the native Pisot hypotheses

This is a continuous geometric phase, with its lift lying in the physical
length-zero plane. It is not asserted to be the full maximal equicontinuous
factor. In particular, no finite-fibre assertion is made for this torus
in the nonunit case.
-/
noncomputable section
open scoped BigOperators Matrix
open Set

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The product of unit additive circles with coordinates indexed by letters. -/
abbrev NativePhaseTorus := Letter → AddCircle (1 : ℝ)

/-- Positive normalized letter frequencies and a continuous height-zero solution of the shift
equation. -/
structure NativeTorusLift (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) where
  /-- The vector of letter frequencies. -/
  frequency : Letter → ℝ
  /-- Each letter has positive frequency. -/
  frequency_pos : ∀ i, 0 < frequency i
  /-- The letter frequencies sum to one. -/
  frequency_sum : (∑ i, frequency i) = 1
  /-- The incidence matrix scales the frequency vector by the Perron root. -/
  frequency_eigen : ((incidence σ).map (Int.castRingHom ℝ)).mulVec frequency = β • frequency
  /-- The mean roof length with these frequencies is positive. -/
  mean_pos : 0 < ℓ ⬝ᵥ frequency
  /-- A real vector above each legal sequence defining a lift of its torus phase. -/
  lift : Subshift σ → Letter → ℝ
  /-- The lift varies continuously with the legal sequence. -/
  continuous_lift : Continuous lift
  /-- Every lifted vector has zero physical height. -/
  height_zero : ∀ x, ℓ ⬝ᵥ lift x = 0
  /-- The coordinate increment of the lift under one symbolic shift. -/
  shift_lift : ∀ x i, lift (shift σ x) i - lift x i =
    roof ℓ x / (ℓ ⬝ᵥ frequency) * frequency i - if x.val 0 = i then 1 else 0

theorem exists_native_torus_lift (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hℓ : IsPerronLength σ β ℓ) : Nonempty (NativeTorusLift σ β ℓ) := by
  obtain ⟨f, hpos, hsum, hf, hG⟩ := native_pisot_roof_coboundary σ β hprim hP
  choose g hg hdiff using fun i : Letter => hG (fun j => if j = i then 1 else 0)
  have hdiff' (i : Letter) (x : Subshift σ) :
      g i (shift σ x) - g i x = (if x.val 0 = i then 1 else 0) - f i := by
    simpa [roof, dotProduct] using hdiff i x
  let u (x : Subshift σ) : Letter → ℝ := fun i => g i x
  let H (x : Subshift σ) : ℝ := ℓ ⬝ᵥ u x
  let L : ℝ := ℓ ⬝ᵥ f
  have hL : 0 < L := Finset.sum_pos (fun i _ => mul_pos (hℓ.1 i) (hpos i))
    Finset.univ_nonempty
  have hH (x : Subshift σ) : H (shift σ x) - H x = roof ℓ x - L := by
    calc
      H (shift σ x) - H x = ∑ i, ℓ i * (g i (shift σ x) - g i x) := by
        simp [H, u, dotProduct, mul_sub, Finset.sum_sub_distrib]
      _ = ∑ i, ℓ i * ((if x.val 0 = i then 1 else 0) - f i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hdiff']
      _ = roof ℓ x - L := by simp [L, roof, dotProduct, mul_sub, Finset.sum_sub_distrib]
  let h (x : Subshift σ) : Letter → ℝ := -u x + (H x / L) • f
  have hhcont : Continuous h := by
    apply Continuous.neg (continuous_pi (fun i => hg i)) |>.add
    exact ((continuous_finsetSum _ (fun i _ => continuous_const.mul (hg i))).div_const L).smul
      continuous_const
  have hhzero (x : Subshift σ) : ℓ ⬝ᵥ h x = 0 := by
    simp only [h, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    change -H x + (H x / L) * L = 0
    field_simp [hL.ne']
    ring
  have hhshift (x : Subshift σ) (i : Letter) :
      h (shift σ x) i - h x i =
        roof ℓ x / L * f i - if x.val 0 = i then 1 else 0 := by
    change (-g i (shift σ x) + (H (shift σ x) / L) * f i) -
      (-g i x + (H x / L) * f i) = _
    calc
      _ = -(g i (shift σ x) - g i x) + ((H (shift σ x) - H x) / L) * f i := by ring
      _ = -((if x.val 0 = i then 1 else 0) - f i) +
          ((roof ℓ x - L) / L) * f i := by rw [hdiff', hH]
      _ = _ := by field_simp [hL.ne']; ring
  exact ⟨{
    frequency := f
    frequency_pos := hpos
    frequency_sum := hsum
    frequency_eigen := hf
    mean_pos := hL
    lift := h
    continuous_lift := hhcont
    height_zero := hhzero
    shift_lift := hhshift }⟩

/-- Torus phase of a lifted row, computed from its transfer function and physical height. -/
@[expose] def NativeTorusLift.representative {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (v : Subshift σ × ℝ) : NativePhaseTorus :=
  fun i => ((d.lift v.1 i + v.2 / (ℓ ⬝ᵥ d.frequency) * d.frequency i : ℝ) : AddCircle (1 : ℝ))

theorem NativeTorusLift.representative_roof {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (v w : Subshift σ × ℝ) (hw : roofRelation σ ℓ v w) :
    d.representative v = d.representative w := by
  funext i
  have hs := d.shift_lift v.1 i
  have he : d.lift w.1 i + w.2 / (ℓ ⬝ᵥ d.frequency) * d.frequency i =
      d.lift v.1 i + v.2 / (ℓ ⬝ᵥ d.frequency) * d.frequency i -
        (if v.1.val 0 = i then 1 else 0) := by
    rw [hw.1, hw.2]
    rw [sub_div]
    nlinarith
  change ((_ : ℝ) : AddCircle (1 : ℝ)) = ((_ : ℝ) : AddCircle (1 : ℝ))
  rw [he, AddCircle.coe_sub]
  have hz : (((if v.1.val 0 = i then 1 else 0) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    split_ifs
    · exact AddCircle.coe_period (1 : ℝ)
    · exact AddCircle.coe_zero (1 : ℝ)
  rw [hz, sub_zero]

/-- The torus phase descended to the suspension quotient. -/
@[expose] def NativeTorusLift.phase {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) : Suspension σ ℓ → NativePhaseTorus :=
  Quot.lift d.representative d.representative_roof

theorem NativeTorusLift.continuous_phase {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) : Continuous d.phase := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    (((continuous_apply i).comp (d.continuous_lift.comp continuous_fst)).add
      ((continuous_snd.div_const (ℓ ⬝ᵥ d.frequency)).mul_const (d.frequency i)))

theorem NativeTorusLift.phase_translate {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (t : ℝ) (z : Suspension σ ℓ) :
    d.phase (translate σ ℓ t z) =
      d.phase z + fun i => ((t / (ℓ ⬝ᵥ d.frequency) * d.frequency i : ℝ) : AddCircle (1 : ℝ)) := by
  induction z using Quot.ind with
  | _ v =>
    funext i
    change ((_ : ℝ) : AddCircle (1 : ℝ)) =
      ((_ : ℝ) : AddCircle (1 : ℝ)) + ((_ : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_add]
    congr 1
    dsimp [NativeTorusLift.representative]
    ring

end Papers.pisot.Pisot.Native
