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

public import Papers.HeineShephard.Five.BoundedHull
public import Papers.HeineShephard.Approximation.CoefficientSize

/-!
# Arithmetic bounds in the comparison equations

The total substitution weight controls the radius of every test. Its
support pieces are integral and so are the vertices of each projected
face. The volume bound therefore applies in every dimension that occurs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Approximation.Program

variable {b : ℕ}

theorem latticeDen_mono : Monotone latticeDen := by
  refine monotone_nat_of_le_succ (fun i => ?_)
  rw [latticeDen]
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

/-- Bit bound for the numerator and denominator of the volume of
an integral hull in the coordinate box of radius 2ᵇ. -/
def volumeBits (d b : ℕ) := latticeDen d + (1 + b) * d

theorem BoundedHull.volume_bits (h : BoundedHull S (2 ^ b)) (hn : S.Nonempty)
    {D : ℕ} (hd : d ≤ D) :
    ∃ q : ℚ, volume.real S = q ∧ Small (2 ^ volumeBits D b) q := by
  obtain ⟨k, hk, hk'⟩ := h.volume_height hn
  have hp := latticeDen_pos d
  have hu : latticeDen d ≤ 2 ^ latticeDen D :=
    (latticeDen_mono hd).trans (Nat.lt_two_pow_self (n := latticeDen D)).le
  have hu' : latticeDen d ≤ 2 ^ volumeBits D b :=
    hu.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  refine ⟨(k : ℚ) / latticeDen d, ?_, k, latticeDen d, ?_, hp, hu', rfl⟩
  · rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, eq_div_iff (by positivity),
      mul_comm, hk]
  · have hb : k.natAbs ≤ latticeDen d * (2 * 2 ^ b) ^ d := by
      rw [← Int.natCast_natAbs] at hk'
      exact_mod_cast hk'
    refine hb.trans ?_
    rw [volumeBits, pow_add, pow_mul, pow_add, pow_one]
    exact Nat.mul_le_mul hu (Nat.pow_le_pow_right (by positivity) hd)

end Papers.HeineShephard.Comparison

end

end
