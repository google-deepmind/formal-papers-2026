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

public import Papers.HeineShephard.Lorentzian.Planar
public import Papers.HeineShephard.Lorentzian.Semialgebraic
public import Papers.HeineShephard.VolumePolynomial.BinarySemialgebraic

/-!
# When the Lorentzian cone coincides with the volume locus

The binary cases follow from Shephard's theorem and ultra-log-concavity.
Heine's theorem gives the remaining equality. In at least three variables
and degree at least three, the loci have different semialgebraicity.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Lorentzian

open MvPolynomial VolumePolynomials

variable {n d : ℕ}

private theorem reverse_variables (c : Coefficients 2 d) :
    rename (Equiv.swap (0 : Fin 2) 1) (coefficientPolynomial c) =
      bivarHomogenize d (fun i => c (binaryIndex d i)) := by
  apply MvPolynomial.funext
  intro t
  rw [eval_rename, ← evaluate_eq_polynomial_eval, evaluate_binary,
    BinarySimplex.value, ← Fin.sum_univ_eq_sum_range, bivarHomogenize, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [choose_mul_binaryNormalizedSequence c i]
  simp [mul_right_comm]

private theorem normalized_criterion (c : Coefficients 2 d)
    (h : (bivarHomogenize d (fun i => c (binaryIndex d i))).IsLorentzian d) :
    BinarySequences.Criterion d (binaryNormalizedSequence c) := by
  obtain ⟨hn, hu, hz⟩ := isUltraLogConcaveFin_of_isLorentzian_bivarHomogenize h
  have hp (i : ℕ) (hi : i ≤ d) : 0 < (d.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos hi
  rw [BinarySequences.criterion_iff]
  refine ⟨fun i hi => ?_, fun i hi hid => ?_, ?_⟩
  · rw [binaryNormalizedSequence, dite_eq_left hi]
    exact div_nonneg (hn _) (hp i hi).le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have h₀ := hp k (by omega)
    have h₁ := hp (k + 1) (by omega)
    have h₂ := hp (k + 2) (by omega)
    have hi' := hu k (by omega)
    simp only [← choose_mul_binaryNormalizedSequence] at hi'
    rw [Nat.add_one_sub_one]
    apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos h₁) (mul_pos h₀ h₂))
    linarith only [hi']
  intro i j k hij hjk hkd hi hk
  have he (m) (hm : m ≤ d) :
      0 < binaryNormalizedSequence c m ↔ 0 < c (binaryIndex d ⟨m, by omega⟩) := by
    rw [binaryNormalizedSequence, dite_eq_left hm, div_pos_iff_of_pos_right (hp _ hm)]
  exact (he j (by omega)).mpr
    (hz (show (⟨i, by omega⟩ : Fin (d + 1)) ≤ ⟨j, by omega⟩ from hij)
      (show (⟨j, by omega⟩ : Fin (d + 1)) ≤ ⟨k, by omega⟩ from hjk)
      ((he i (by omega)).mp hi) ((he k hkd).mp hk))

theorem binary_eq (hd : 0 < d) : VolumeLocus 2 d = locus 2 d := by
  refine Set.Subset.antisymm (volume_subset _ _ hd) ?_
  intro c hc
  change (coefficientPolynomial c).IsLorentzian d at hc
  rw [twoBody_realizable_iff hd]
  apply normalized_criterion
  rw [← reverse_variables]
  exact hc.rename_equiv _

/-- Menges, Theorem 3.2, as cited in §1. Both classes use ordinary
coefficients of all monomials of total degree d. -/
theorem menges (hn : 2 ≤ n) (hd : 2 ≤ d) :
    VolumeLocus n d = locus n d ↔ n = 2 ∨ n = 3 ∧ d = 2 := by
  constructor
  · intro h
    by_cases h₂ : n = 2
    · exact Or.inl h₂
    have hd₂ : d = 2 := by
      by_contra h₃
      exact Main.volumeLocus_not_semialgebraic (n := n) (d := d) (by omega) (by omega)
        (h.symm ▸ semialgebraic n d)
    subst d
    exact Or.inr ⟨by by_contra h₃; exact planar_ne (by omega) h, rfl⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact binary_eq (by omega)
    · exact planar_eq le_rfl

end Papers.HeineShephard.Lorentzian

end
end
