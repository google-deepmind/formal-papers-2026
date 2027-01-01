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

public import Papers.HeineShephard.Five.ExactVolume
public import Papers.HeineShephard.Five.Outer

/-!
# Exact interpolation on dilated grid polytopes

In the enumeration the index k starts at zero and the mesh is 1/(k+1).
The dilation factors are absorbed into the interpolation weights.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials RationalHulls MixedVolume Represented

namespace GridAlgorithm

variable {n d k : ℕ}

/-- A list of rational points for each factor of a Minkowski sum. -/
abbrev Lists (n d : ℕ) := Fin n → List (RationalPoint d)

/-- The finitely many dilation indices at fixed n and d. -/
abbrev Dilations (n d : ℕ) := Fin n → Scale n d

/-- A common denominator for fixed interpolation weights. -/
def common (t : Fin n → ℚ) : ℕ := ∏ i, (t i).den

theorem common_pos (t : Fin n → ℚ) : 0 < common t :=
  Finset.prod_pos fun i _ => (t i).den_pos

private theorem common_spec (t : Fin n → ℚ) (i : Fin n) :
    ∃ z : ℤ, (common t : ℝ) * (t i : ℝ) = z := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (t j).den) (Finset.mem_univ i)
  refine ⟨m * (t i).num, ?_⟩
  have he := Rat.cast_def (K := ℝ) (t i)
  rw [common, hm, he]
  push_cast
  have h : ((t i).den : ℝ) ≠ 0 := by exact_mod_cast (t i).den_ne_zero
  field_simp

theorem weighted_denominator {a : ℕ} {L : Lists n d} (h : ∀ i, Denominator a (L i))
    (t : Fin n → ℚ) :
    Denominator (common t * a) (weightedVertices L t) := by
  intro v hv j
  obtain ⟨f, hf, rfl⟩ := (mem_weightedVertices _ _ _).mp hv
  choose z hz using common_spec t
  choose w hw using fun i => h i (f i) (hf i) j
  refine ⟨∑ i, z i * w i, ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Nat.cast_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hz, ← hw, mul_mul_mul_comm]

/-- Exact volume of the weighted sum on the grid of denominator k+1. -/
def sample (t : Fin n → ℚ) (k : ℕ) (L : Lists n d) : ℚ :=
  exactVolume (common t * (k + 1)) (weightedVertices L t)

theorem sample_effective (t : Fin n → ℚ) (d : ℕ) :
    Effective (fun p : ℕ × Lists n d => sample t p.1 p.2) := by
  have h := (Primitive.const (α := ℕ × Lists n d) (common t)).nat_mul
    (Primitive.fst.nat_add (Primitive.const 1))
  have hl := (EffectiveNets.weightedVertices_primitive n d t).comp
    (Primitive.snd (α := ℕ) (β := Lists n d))
  have he := (exactVolume_effective d).comp (h.pair hl).effective
  exact he.of_eq fun _ => rfl

/-- Exact coefficient at a given ordinary multi-index. -/
def coefficient (v : Dilations n d) (k : ℕ) (L : Lists n d) (α : MultiIndex n d) : ℚ :=
  ∑ j : Fin (interpolationSize n d), coefficientExtractionWeight α j *
    sample (fun i => interpolationWeight j i * ((v i).val / (2 * (n : ℚ)))) k L

theorem coefficient_effective (v : Dilations n d) (α : MultiIndex n d) :
    Effective (fun p : ℕ × Lists n d => coefficient v p.1 p.2 α) :=
  (Effective.finite_sum fun j : Fin (interpolationSize n d) =>
    (Effective.const (coefficientExtractionWeight α j)).mul
      (sample_effective (fun i => interpolationWeight j i *
        ((v i).val / (2 * (n : ℚ)))) d)).of_eq fun _ => rfl

/-- Interpret the lists as a tuple of polytopes using the given dilation indices. -/
def tuple (v : Dilations n d) (L : Lists n d) (hL : ∀ i, 0 ∈ L i) (i : Fin n) :
    Body d := radius (v i) • body (L i) (hL i)

theorem coefficient_correct (v : Dilations n d) (L : Lists n d) (hL : ∀ i, 0 ∈ L i)
    (h : ∀ i, Denominator (k + 1) (L i)) (α : MultiIndex n d) :
    (coefficient v k L α : ℝ) = coefficientMap (tuple v L hL) α := by
  rw [coefficient_eq_rational_samples (coefficientMap (tuple v L hL)) α,
    coefficient, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  let t (i : Fin n) := interpolationWeight j i * ((v i).val / (2 * (n : ℚ)))
  rw [Rat.cast_mul, sample,
    exactVolume_correct (Nat.mul_pos (common_pos t) (Nat.succ_pos k))
      (weighted_denominator h t) (List.ne_nil_of_mem (zero_mem_weightedVertices L hL t)),
    coefficientMap_realizes _ _ (fun i => by exact_mod_cast (interpolationWeight_pos j i).le),
    ← weightedSum_body L hL t]
  have hw : weightedSum (fun i => body (L i) (hL i)) (fun i => (t i : ℝ)) =
      weightedSum (tuple v L hL) (fun i => (interpolationWeight j i : ℝ)) := by
    unfold weightedSum
    apply Finset.sum_congr rfl
    intro i _
    simp [tuple, t, radius, smul_smul]
  rw [hw]
  rfl

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
