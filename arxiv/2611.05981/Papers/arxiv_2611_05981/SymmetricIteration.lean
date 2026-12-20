module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SymmetricPoisson
public import Papers.arxiv_2611_05981.SoftFieldThreshold

/-!
# Equality with the full recursion at every finite depth
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {L : Law} {β γ γ' : ℝ} {f : ℝ → ℝ}

theorem update_integral (hl : Regular L) (hb : 0 ≤ β) (hf : Measurable f) (hp : Probe f) :
    (∫ z, f z ∂update β (atoms L)) = (SoftField.update β L).pair f := by
  have hu := update_regular hl hb
  have hs := hp.weighted_sum hu.nonneg hu.finite (SoftField.update β L).value
  rw [update, integral_scale (mul_nonneg hb (exp_pos _).le), atoms_h hl,
    kernel_integral hl hf hp, Law.pair]
  refine Eq.trans ?_ hs.tsum_prod.symm
  simp only [SoftField.update, difference, ← tsum_mul_left, mul_assoc]

theorem atoms_update (hl : Regular L) (hb : 0 ≤ β) :
    atoms (SoftField.update β L) = update β (atoms L) := by
  have hu := update_regular hl hb
  have := atoms_finite hu
  have := ((atoms_admissible hl).update_regular hb).finite
  classical
  ext s hs
  have hp : Probe (s.indicator (1 : ℝ → ℝ)) := by
    refine ⟨?_, ⟨1, ?_⟩⟩ <;> intro x <;> by_cases hx : x ∈ s <;> simp [hx]
  have hf : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
  have he := (integral_atoms hu (bounded_integrable hf hp)).trans
    (update_integral hl hb hf hp).symm
  rw [integral_indicator_one hs, integral_indicator_one hs] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- The iterates of the Borel-measure recursion starting from the frozen boundary. -/
@[expose] def iterate (γ : ℝ) : ℕ → Measure ℝ
  | 0 => 0
  | n + 1 => update (exp (-γ)) (iterate γ n)

theorem iterate_eq (γ : ℝ) (n : ℕ) : iterate γ n = atoms (fields γ n) := by
  induction n with
  | zero => simp [iterate, fields, frozen, atoms]
  | succ n ih =>
    rw [iterate, fields, ih, atoms_update (fields_regular _ _) (exp_pos _).le]

theorem iterate_regular (γ : ℝ) (n : ℕ) : Admissible (iterate γ n) := by
  rw [iterate_eq]
  exact atoms_admissible (fields_regular _ _)

theorem iterate_mass (γ : ℝ) (n : ℕ) : mass (iterate γ n) = M γ n := by
  rw [iterate_eq]
  exact atoms_mass (fields_regular _ _)

theorem iterate_potential (γ : ℝ) (n : ℕ) : h (iterate γ n) = H γ n := by
  rw [iterate_eq]
  exact atoms_h (fields_regular _ _)

theorem iterate_depth (γ : ℝ) {r s : ℕ} (hr : r ≤ s) :
    Ordered (iterate γ r) (iterate γ s) := by
  refine Below.ordered ?_ (iterate_regular _ _) (iterate_regular _ _)
  rw [iterate_eq, iterate_eq]
  have := atoms_finite (fields_regular γ r)
  have := atoms_finite (fields_regular γ s)
  intro f hf
  rw [integral_atoms (fields_regular _ _) (test_int _ hf),
    integral_atoms (fields_regular _ _) (test_int _ hf)]
  exact fields_depth γ hr _ hf

theorem iterate_parameter (he : γ ≤ γ') (r : ℕ) :
    Ordered (iterate γ' r) (iterate γ r) := by
  refine Below.ordered ?_ (iterate_regular _ _) (iterate_regular _ _)
  rw [iterate_eq, iterate_eq]
  have := atoms_finite (fields_regular γ r)
  have := atoms_finite (fields_regular γ' r)
  intro f hf
  rw [integral_atoms (fields_regular _ _) (test_int _ hf),
    integral_atoms (fields_regular _ _) (test_int _ hf)]
  exact fields_parameter he r _ hf

theorem iterate_deficit (γ : ℝ) :
    Monotone (fun r ↦ mass (iterate γ r) - h (iterate γ r)) := by
  simp only [iterate_mass, iterate_potential]
  exact deficit_mono γ

theorem iterate_continuity (r : ℕ) :
    Continuous (fun γ ↦ mass (iterate γ r)) ∧ Continuous (fun γ ↦ h (iterate γ r)) := by
  simp only [iterate_mass, iterate_potential]
  exact continuous_fields r

/-- The critical threshold theorem for the unrestricted measure recursion. -/
theorem threshold :
    c₀ ≤ gammaStar ∧ gammaStar < 1 ∧
    (∀ γ, Monotone (fun r ↦ mass (iterate γ r)) ∧ Monotone (fun r ↦ h (iterate γ r))) ∧
    (∀ γ ≥ gammaStar, ∀ r, mass (iterate γ r) ≤ 1) ∧
    Tendsto (fun r ↦ mass (iterate gammaStar r)) atTop (𝓝 1) ∧
    Tendsto (fun r ↦ h (iterate gammaStar r)) atTop (𝓝 gammaStar) ∧
    ∀ γ < gammaStar, Tendsto (fun r ↦ mass (iterate γ r)) atTop atTop ∧
      Tendsto (fun r ↦ h (iterate γ r)) atTop atTop := by
  simp only [iterate_mass, iterate_potential]
  exact critical_threshold

end

end

end Papers.arxiv_2611_05981.Symmetric
