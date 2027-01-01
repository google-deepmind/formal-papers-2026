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

public import Papers.HeineShephard.Five.LatticeVolume
public import Papers.HeineShephard.Effective.EffectiveNets

/-!
# Exact volume samples for the tests of §5.4

For input with a common denominator a, the lattice volume lemma gives a
common denominator D for the answer. A rational approximation within
1/(2D) then determines that answer uniquely. The construction also works
for lower dimensional and singleton hulls.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials RationalHulls RationalCoefficientNets MixedVolume Represented

namespace GridAlgorithm

variable {d a : ℕ} {L : List (RationalPoint d)}

/-- Clearing the denominator a puts the listed points in the integer lattice. -/
def Denominator (a : ℕ) (L : List (RationalPoint d)) : Prop :=
  ∀ x ∈ L, ∀ i, ∃ z : ℤ, (a : ℝ) * (x i : ℝ) = z

/-- A common denominator for the volumes of all hulls with this grid spacing. -/
def volumeDen (d a : ℕ) : ℕ := latticeDen d * a ^ d

theorem Denominator.volume_multiple (h : Denominator a L) (ha : 0 < a) (hL : L ≠ []) :
    ∃ k : ℕ, (volumeDen d a : ℝ) * volume.real (hull L) = k := by
  have ht : LatticeHull ((a : ℝ) • hull L) := by
    refine ⟨(a : ℝ) • vertices L, (vertices_finite L).image _, ?_, (convexHull_smul ..).symm⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    choose z hz using h x hx
    exact ⟨z, funext fun i => (hz i).symm⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hL
  have hx' : realPoint x ∈ hull L := subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  obtain ⟨z, he⟩ := ht.volume_multiple ⟨_, realPoint x, hx', rfl⟩
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ (a : ℝ)),
      ENNReal.toReal_mul, finrank_pi, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← mul_assoc] at he
  have hn : (0 : ℝ) ≤ z := he ▸ by positivity
  have hn' : 0 ≤ z := by exact_mod_cast hn
  refine ⟨z.toNat, ?_⟩
  rw [volumeDen, Nat.cast_mul, Nat.cast_pow, he, ← Int.cast_natCast, Int.toNat_of_nonneg hn']

private theorem ceil_recovery (q : ℚ) (D k : ℕ)
    (h : |(D : ℝ) * q - (k : ℝ)| < 1 / 2) :
    ⌈(D : ℚ) * q - 1 / 2⌉₊ = k := by
  have h' : |(D : ℚ) * q - (k : ℚ)| < 1 / 2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact h
  obtain ⟨hl, hu⟩ := abs_lt.mp h'
  apply Nat.le_antisymm (Nat.ceil_le.mpr (by linarith))
  have hle := Nat.le_ceil ((D : ℚ) * q - 1 / 2)
  by_contra! hgt
  have hi : ((⌈(D : ℚ) * q - 1 / 2⌉₊ : ℕ) : ℚ) + 1 ≤ (k : ℚ) := by
    exact_mod_cast hgt
  linarith

/-- Rational recovery from the lower cubature approximation at precision 2D. -/
def exactVolume (a : ℕ) (L : List (RationalPoint d)) : ℚ :=
  let D := volumeDen d a
  let q := approximateHullVolume L (samplingTolerance (2 * D)) (samplingTolerance_pos _)
  (⌈(D : ℚ) * q - 1 / 2⌉₊ : ℚ) / D

theorem exactVolume_correct (ha : 0 < a) (h : Denominator a L) (hL : L ≠ []) :
    (exactVolume a L : ℝ) = volume.real (hull L) := by
  let D := volumeDen d a
  have hd : 0 < D := Nat.mul_pos (latticeDen_pos _) (pow_pos ha _)
  obtain ⟨k, hk⟩ := h.volume_multiple ha hL
  let q := approximateHullVolume L (samplingTolerance (2 * D)) (samplingTolerance_pos _)
  have he : |(q : ℝ) - volume.real (hull L)| < 1 / (2 * (D : ℝ) + 1) := by
    simpa [samplingTolerance, q] using
      approximateHullVolume_correct L (samplingTolerance (2 * D)) (samplingTolerance_pos _)
  have hm : |(D : ℝ) * q - (k : ℝ)| < 1 / 2 := by
    rw [← hk, ← mul_sub, abs_mul, Nat.abs_cast]
    refine lt_trans (mul_lt_mul_of_pos_left he (by positivity : 0 < (D : ℝ))) ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  change (((⌈(D : ℚ) * q - 1 / 2⌉₊ : ℚ) / D : ℚ) : ℝ) = _
  rw [ceil_recovery q D k hm, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    div_eq_iff (by positivity), mul_comm, hk]

theorem volumeDen_primitive (d : ℕ) : Primitive (volumeDen d) := by
  suffices hh : ∀ j : ℕ, Primitive (fun a : ℕ => a ^ j) from
    Primitive.nat_mul (Primitive.const _) (hh d)
  intro j
  induction j with
  | zero => simpa only [pow_zero] using (Primitive.const (α := ℕ) (1 : ℕ))
  | succ j ih => simpa only [pow_succ, id_eq] using ih.nat_mul Primitive.id

theorem exactVolume_effective (d : ℕ) :
    Effective (fun p : ℕ × List (RationalPoint d) => exactVolume p.1 p.2) := by
  have hD := (volumeDen_primitive d).comp (Primitive.fst (α := ℕ) (β := List (RationalPoint d)))
  have ht := (Primitive.nat_mul (Primitive.const 2) hD).effective
  have hq := (EffectiveNets.sample_effective d).comp (Effective.snd.pair ht)
  have h := hD.effective.nat
  exact (Effective.ceil.comp ((h.mul hq).sub (Effective.const (1 / 2)))).nat.div h

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
