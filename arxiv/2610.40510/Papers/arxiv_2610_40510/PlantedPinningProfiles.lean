module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningProfilesLower

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Planted Partial-Pairing Profile Concentration (Appendix E.2, Lemma E.3)

Formalization of **Lemma E.3 (`lem:rsb-planted-partial-profiles`)** of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Upper bound on `a_{n,j}`, profile perturbation bounds, and sub-Gaussian tail for
   `‖p - p*‖₁` under `ℚ_{n,j}`.
2. General uniform **Lemma E.3** (`lemma_E3_planted_partial_profiles_uniform`,
   `lemma_E3_planted_partial_profiles`) and model instantiations for hardcore (`α ∈ (0, 1/2)`),
   Potts (`q ≥ 2`, `β ∈ (0, 1]`), uniform Potts/coloring (`q ≥ 3`, `β ∈ [0, 1]` with `β`-uniform
   constants as used in Appendix E.4 Step 3), and proper `q`-colorings (`q ≥ 3`, `β = 0`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 3. Upper bound on `a_{n,j}`, profile perturbation, and Gaussian tail -/

section UpperBoundAndTail

private lemma partialEdgeWeight_avg_le {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hj2 : 2 * j ≤ d * n) {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (hquad : ∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω, ρ a * ρ b * (bk.M (t : ℂ) a b).re ≤ 1)
    (σ : Fin n → Ω) :
    (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
        ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j, partialEdgeWeight bk g t σ ≤
      (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω := by
  classical
  let M₀ : Ω → Ω → ℝ := fun a b => (bk.M (t : ℂ) a b).re
  have hM_symm : ∀ a b, M₀ a b = M₀ b a := fun a b => congrArg Complex.re (bk.M_symm (t : ℂ) a b)
  let τ : RegHalfEdge d n → Ω := fun x => σ x.1
  have hS : Fintype.card (RegHalfEdge d n) = d * n := by simp [RegHalfEdge, mul_comm]
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  let p₀ : Ω → ℝ := fun a => (typeCount τ a : ℝ) / ((d * n : ℕ) : ℝ)
  have hp₀_nn : ∀ a, 0 ≤ p₀ a := fun a => div_nonneg (Nat.cast_nonneg _) hdn_pos.le
  have hp₀_sum : ∑ a : Ω, p₀ a = 1 := by
    simp only [p₀, ← Finset.sum_div, ← Nat.cast_sum, sum_typeCount, hS, div_self hdn_pos.ne']
  let γ₀ : ℝ := ∑ u : Ω, ∑ v : Ω, p₀ u * p₀ v * M₀ u v
  have hγ_nn : 0 ≤ γ₀ := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (hp₀_nn u) (hp₀_nn v)) (hM_nn u v)
  change (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
      ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j, pairingWeight M₀ hM_symm τ g ≤ _
  by_cases hγ0 : γ₀ = 0
  · rw [Finset.sum_eq_zero fun g hg =>
        pairingWeight_eq_zero_of_gamma_eq_zero hS hj1 τ M₀ hM_symm hM_nn hγ0
          (mem_partialPairingFinset.mp hg), mul_zero]
    positivity
  · have hγ_pos : 0 < γ₀ := lt_of_le_of_ne hγ_nn (Ne.symm hγ0)
    have hup := lemma_E2_upper_bound hS hj2 τ M₀ hM_symm hM_nn hγ_pos (fun _ _ => True)
    simp only [↓reduceIte] at hup
    have hQt_sum : ∑ u : Ω, ∑ v : Ω, p₀ u * p₀ v * M₀ u v / γ₀ = 1 := by
      simp_rw [← Finset.sum_div]; exact div_self hγ_pos.ne'
    refine hup.trans ?_
    rw [sum_indepPairLaw (j := j) (m := d * n - 2 * j) hQt_sum hp₀_sum, mul_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ_nn (hquad p₀ hp₀_nn hp₀_sum))
      (by positivity)).trans_eq (mul_one _)

private lemma partialFirstMoment_upper_bound {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hj2 : 2 * j ≤ d * n) {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hπ_nn : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (hquad : ∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω, ρ a * ρ b * (bk.M (t : ℂ) a b).re ≤ 1) :
    partialFirstMoment d n j bk t ≤ (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω := by
  rw [partialFirstMoment_eq_sum hj2]
  have hπ_prod_sum : ∑ σ : Fin n → Ω, ∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Ω) => (bk.π (t : ℂ) a).re)]; simp [hπ_sum]
  exact (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (partialEdgeWeight_avg_le hd hn hj1 hj2 hM_nn hquad σ)
    (Finset.prod_nonneg fun v _ => hπ_nn _)).trans_eq
      (by rw [← Finset.sum_mul, hπ_prod_sum, one_mul])

private lemma profileL1Dist_le_const {d n j : ℕ} (hn : 1 ≤ n) (hj2 : 2 * j ≤ d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hπ_nn : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hP_nn : ∀ a b, 0 ≤ (bk.P (t : ℂ) a b).re)
    (hP_sum : ∑ a : Ω, ∑ b : Ω, (bk.P (t : ℂ) a b).re = 1)
    (g : RegPairing d n) (σ : Fin n → Ω) :
    profileL1Dist (profileOf g σ) (profileCenter d n j bk t) ≤ 2 + 4 * (d : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2j_le : 2 * (j : ℝ) / (n : ℝ) ≤ (d : ℝ) := by rw [div_le_iff₀ hnR]; exact_mod_cast hj2
  have hsum_ρ : ∑ a : Ω, (profileOf g σ).ρ a = 1 := by
    simp only [profileOf, profileOfInt, intProfileOf, ← Finset.sum_div, ← Nat.cast_sum]
    have h1 : ∑ a : Ω, #(Finset.univ.filter fun v : Fin n => σ v = a) = n := by
      simpa [typeCount] using sum_typeCount σ
    rw [h1, div_self hnR.ne']
  have hsum_Wu : (∑ a : Ω, ∑ b : Ω, (profileOf g σ).W a b) + ∑ a : Ω, (profileOf g σ).u a =
      (d : ℝ) := by
    have htot := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset Ω))
      fun a _ => intProfileOf_sum_eCount_add_uCount g σ a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      show ∑ a : Ω, (intProfileOf g σ).vCount a = n by
        simpa [intProfileOf, typeCount] using sum_typeCount σ] at htot
    have htotR : (∑ a : Ω, ∑ b : Ω, ((intProfileOf g σ).eCount a b : ℝ)) +
        ∑ a : Ω, ((intProfileOf g σ).uCount a : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast htot
    simp only [profileOf, profileOfInt, ← Finset.sum_div, ← add_div, htotR]
    exact mul_div_cancel_right₀ (d : ℝ) hnR.ne'
  have hρ_le : ∑ a : Ω, |(profileOf g σ).ρ a - (profileCenter d n j bk t).ρ a| ≤ 2 :=
    (Finset.sum_le_sum fun a _ => by
      have h1 : 0 ≤ (profileOf g σ).ρ a := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h2 : 0 ≤ (profileCenter d n j bk t).ρ a := hπ_nn a
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])).trans_eq (by
        rw [Finset.sum_add_distrib, hsum_ρ]; simp only [profileCenter, hπ_sum]; norm_num)
  have hW_le : ∑ a : Ω, ∑ b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| ≤
      (∑ a : Ω, ∑ b : Ω, (profileOf g σ).W a b) + 2 * (j : ℝ) / (n : ℝ) :=
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      have h1 : 0 ≤ (profileOf g σ).W a b := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h2 : 0 ≤ (profileCenter d n j bk t).W a b := mul_nonneg (by positivity) (hP_nn a b)
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])).trans_eq (by
        simp_rw [Finset.sum_add_distrib]
        simp only [profileCenter, ← Finset.mul_sum, hP_sum, mul_one])
  have hu_le : ∑ a : Ω, |(profileOf g σ).u a - (profileCenter d n j bk t).u a| ≤
      (∑ a : Ω, (profileOf g σ).u a) + ((d : ℝ) - 2 * (j : ℝ) / (n : ℝ)) :=
    (Finset.sum_le_sum fun a _ => by
      have h1 : 0 ≤ (profileOf g σ).u a := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h2 : 0 ≤ (profileCenter d n j bk t).u a := mul_nonneg (by linarith) (hπ_nn a)
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])).trans_eq (by
        rw [Finset.sum_add_distrib]; simp only [profileCenter, ← Finset.mul_sum, hπ_sum, mul_one])
  have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  unfold profileL1Dist; linarith

private lemma profileL1Dist_perturbation {d n j : ℕ} (hn : 1 ≤ n) (hj2 : 2 * j ≤ d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t M_max : ℝ} (hM_max : 1 ≤ M_max)
    (hπ_nn : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re) (hM_le : ∀ a b, (bk.M (t : ℂ) a b).re ≤ M_max)
    (hP_eq : ∀ a b, (bk.P (t : ℂ) a b).re =
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re)
    (hM_row : ∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1)
    (g : RegPairing d n) (σ : Fin n → Ω)
    (hclose : ∑ a : Ω, |(typeCount σ a : ℝ) / (n : ℝ) - (bk.π (t : ℂ) a).re| ≤ 1 / (4 * M_max)) :
    let ρ : Ω → ℝ := fun a => (typeCount σ a : ℝ) / (n : ℝ)
    let γ : ℝ := ∑ u : Ω, ∑ v : Ω, ρ u * ρ v * (bk.M (t : ℂ) u v).re
    let Qt : Ω → Ω → ℝ := fun u v => ρ u * ρ v * (bk.M (t : ℂ) u v).re / γ
    (1 / 2 : ℝ) ≤ γ ∧
      profileL1Dist (profileOf g σ) (profileCenter d n j bk t) ≤
        ((d : ℝ) + 1 + 16 * (d : ℝ) * M_max) *
            (∑ a : Ω, |ρ a - (bk.π (t : ℂ) a).re|) +
          2 * ∑ u : Ω, ∑ w : Ω,
            |(pairingPairCount g (fun x : RegHalfEdge d n => σ x.1) u w : ℝ) / (n : ℝ) -
              (2 * (j : ℝ) / (n : ℝ)) * Qt u w| := by
  intro ρ γ Qt
  let π₀ : Ω → ℝ := fun a => (bk.π (t : ℂ) a).re
  let M₀ : Ω → Ω → ℝ := fun a b => (bk.M (t : ℂ) a b).re
  let P₀ : Ω → Ω → ℝ := fun a b => (bk.P (t : ℂ) a b).re
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hρ_nn : ∀ a, 0 ≤ ρ a := fun a => div_nonneg (Nat.cast_nonneg _) hnR.le
  have hρ_sum : ∑ a : Ω, ρ a = 1 := by
    simp only [ρ, ← Finset.sum_div, ← Nat.cast_sum, sum_typeCount, Fintype.card_fin,
      div_self hnR.ne']
  obtain ⟨hP_nn, hP_row, _, hP_sum⟩ := kernel_real_P_props hπ_nn hπ_sum hM_nn hP_eq hM_row
  have hP_sum' : ∑ a : Ω, ∑ b : Ω, P₀ a b = 1 := hP_sum
  have hdiff_M : ∑ a : Ω, ∑ b : Ω, |ρ a * ρ b * M₀ a b - P₀ a b| ≤
      2 * M_max * ∑ a : Ω, |ρ a - π₀ a| := by
    calc ∑ a : Ω, ∑ b : Ω, |ρ a * ρ b * M₀ a b - P₀ a b|
        = ∑ a : Ω, ∑ b : Ω, |ρ a * ρ b - π₀ a * π₀ b| * M₀ a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [show P₀ a b = π₀ a * π₀ b * M₀ a b from hP_eq a b, ← sub_mul, abs_mul,
              abs_of_nonneg (hM_nn a b)]
      _ ≤ ∑ a : Ω, ∑ b : Ω, (|ρ a - π₀ a| * ρ b + π₀ a * |ρ b - π₀ b|) * M_max :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul (by
              rw [show ρ a * ρ b - π₀ a * π₀ b = (ρ a - π₀ a) * ρ b + π₀ a * (ρ b - π₀ b) by ring]
              exact (abs_add_le _ _).trans_eq (by
                rw [abs_mul, abs_mul, abs_of_nonneg (hρ_nn b), abs_of_nonneg (hπ_nn a)]))
              (hM_le a b) (hM_nn a b)
              (add_nonneg (mul_nonneg (abs_nonneg _) (hρ_nn b))
                (mul_nonneg (hπ_nn a) (abs_nonneg _)))
      _ = 2 * M_max * ∑ a : Ω, |ρ a - π₀ a| := by
          simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hρ_sum, mul_one]
          rw [← Finset.sum_mul]; change (_ + (∑ a, (bk.π (t : ℂ) a).re) * _) * M_max = _
          rw [hπ_sum]; ring
  have hγ_diff : |γ - 1| ≤ 2 * M_max * ∑ a : Ω, |ρ a - π₀ a| := by
    rw [show γ - 1 = ∑ a : Ω, ∑ b : Ω, (ρ a * ρ b * M₀ a b - P₀ a b) by
      change (∑ a : Ω, ∑ b : Ω, ρ a * ρ b * M₀ a b) - 1 = _
      rw [← hP_sum']; simp_rw [Finset.sum_sub_distrib]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _).trans hdiff_M)
  have hγ_half : (1 / 2 : ℝ) ≤ γ := by
    have h1 : 2 * M_max * ∑ a : Ω, |ρ a - π₀ a| ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hclose (by positivity : (0 : ℝ) ≤ 2 * M_max)).trans_eq
        (by field_simp [(by linarith : (0 : ℝ) < M_max).ne']; ring)
    linarith [(abs_le.mp hγ_diff).1]
  refine ⟨hγ_half, ?_⟩
  have hγ_pos : 0 < γ := by linarith
  have hQt_pert : ∑ a : Ω, ∑ b : Ω, |Qt a b - P₀ a b| ≤ 8 * M_max * ∑ a : Ω, |ρ a - π₀ a| := by
    have hinv : γ⁻¹ ≤ 2 := (inv_le_comm₀ hγ_pos zero_lt_two).mpr (by linarith)
    have hterm : ∀ a b : Ω, |Qt a b - P₀ a b| ≤
        2 * |ρ a * ρ b * M₀ a b - P₀ a b| + 2 * P₀ a b * |γ - 1| := fun a b => by
      rw [show Qt a b - P₀ a b = (ρ a * ρ b * M₀ a b - P₀ a b) / γ + P₀ a b * (1 - γ) / γ by
        simp only [Qt]; field_simp [hγ_pos.ne']; ring]
      have h1 : |(ρ a * ρ b * M₀ a b - P₀ a b) / γ + P₀ a b * (1 - γ) / γ| ≤
          |ρ a * ρ b * M₀ a b - P₀ a b| * γ⁻¹ + P₀ a b * |γ - 1| * γ⁻¹ :=
        (abs_add_le _ _).trans_eq (by
          rw [div_eq_mul_inv, div_eq_mul_inv, abs_mul, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hγ_pos), abs_of_nonneg (hP_nn a b), abs_sub_comm 1 γ])
      nlinarith [mul_le_mul_of_nonneg_left hinv (abs_nonneg (ρ a * ρ b * M₀ a b - P₀ a b)),
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (hP_nn a b) (abs_nonneg (γ - 1)))]
    calc ∑ a : Ω, ∑ b : Ω, |Qt a b - P₀ a b|
        ≤ ∑ a : Ω, ∑ b : Ω, (2 * |ρ a * ρ b * M₀ a b - P₀ a b| + 2 * P₀ a b * |γ - 1|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = 2 * (∑ a : Ω, ∑ b : Ω, |ρ a * ρ b * M₀ a b - P₀ a b|) +
            2 * (∑ a : Ω, ∑ b : Ω, P₀ a b) * |γ - 1| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 8 * M_max * ∑ a : Ω, |ρ a - π₀ a| := by rw [hP_sum']; linarith [hdiff_M, hγ_diff]
  have hu_each : ∀ a : Ω, |(profileOf g σ).u a - (profileCenter d n j bk t).u a| ≤
      (d : ℝ) * |ρ a - π₀ a| +
        ∑ b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| := fun a => by
    have h1 : (profileOf g σ).u a = (d : ℝ) * ρ a - ∑ b : Ω, (profileOf g σ).W a b := by
      have hcntR : (∑ b : Ω, ((intProfileOf g σ).eCount a b : ℝ)) +
          ((intProfileOf g σ).uCount a : ℝ) = (d : ℝ) * ((typeCount σ a : ℝ)) := by
        exact_mod_cast intProfileOf_sum_eCount_add_uCount g σ a
      simp only [profileOf, profileOfInt, ρ, ← Finset.sum_div]; field_simp [hnR.ne']; linarith
    have h2 : (profileCenter d n j bk t).u a =
        (d : ℝ) * π₀ a - ∑ b : Ω, (profileCenter d n j bk t).W a b := by
      simp only [profileCenter, ← Finset.mul_sum]; rw [hP_row a]; dsimp only [π₀]; ring
    rw [h1, h2, show (d : ℝ) * ρ a - (∑ b : Ω, (profileOf g σ).W a b) -
        ((d : ℝ) * π₀ a - ∑ b : Ω, (profileCenter d n j bk t).W a b) =
        (d : ℝ) * (ρ a - π₀ a) -
          ∑ b : Ω, ((profileOf g σ).W a b - (profileCenter d n j bk t).W a b) by
      rw [Finset.sum_sub_distrib]; ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have hu_bound : ∑ a : Ω, |(profileOf g σ).u a - (profileCenter d n j bk t).u a| ≤
      (d : ℝ) * (∑ a : Ω, |ρ a - π₀ a|) +
        ∑ a : Ω, ∑ b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| :=
    (Finset.sum_le_sum fun a _ => hu_each a).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
  have h2j_le : 2 * (j : ℝ) / (n : ℝ) ≤ (d : ℝ) := by rw [div_le_iff₀ hnR]; exact_mod_cast hj2
  have hW_each : ∀ a b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| ≤
      |(pairingPairCount g (fun x : RegHalfEdge d n => σ x.1) a b : ℝ) / (n : ℝ) -
          (2 * (j : ℝ) / (n : ℝ)) * Qt a b| + (d : ℝ) * |Qt a b - P₀ a b| := fun a b => by
    change |(pairingPairCount g (fun x : RegHalfEdge d n => σ x.1) a b : ℝ) / (n : ℝ) -
      (2 * (j : ℝ) / (n : ℝ)) * P₀ a b| ≤ _
    rw [show (pairingPairCount g (fun x : RegHalfEdge d n => σ x.1) a b : ℝ) / (n : ℝ) -
        (2 * (j : ℝ) / (n : ℝ)) * P₀ a b =
        ((pairingPairCount g (fun x : RegHalfEdge d n => σ x.1) a b : ℝ) / (n : ℝ) -
          (2 * (j : ℝ) / (n : ℝ)) * Qt a b) + (2 * (j : ℝ) / (n : ℝ)) * (Qt a b - P₀ a b) by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (j : ℝ) / (n : ℝ))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h2j_le (abs_nonneg _)))
  have hW_tri : ∑ a : Ω, ∑ b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| ≤
      (∑ a : Ω, ∑ b : Ω,
        |(pairingPairCount g (fun x : RegHalfEdge d n => σ x.1) a b : ℝ) / (n : ℝ) -
          (2 * (j : ℝ) / (n : ℝ)) * Qt a b|) +
        (d : ℝ) * ∑ a : Ω, ∑ b : Ω, |Qt a b - P₀ a b| :=
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hW_each a b).trans_eq
      (by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum])
  unfold profileL1Dist; change (∑ a : Ω, |ρ a - π₀ a|) + _ + _ ≤ _
  nlinarith [hu_bound, hW_tri, hQt_pert, Nat.cast_nonneg (α := ℝ) d]

private lemma plantedPartialMeasure_profile_tail_numer {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ d * n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t M_max : ℝ} (hM_max : 1 ≤ M_max)
    (hπ_nn : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re) (hM_le : ∀ a b, (bk.M (t : ℂ) a b).re ≤ M_max)
    (hP_eq : ∀ a b, (bk.P (t : ℂ) a b).re =
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re)
    (hM_row : ∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1)
    (hquad : ∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω, ρ a * ρ b * (bk.M (t : ℂ) a b).re ≤ 1)
    (ha_pos : 0 < partialFirstMoment d n j bk t) {v : ℝ} (hv : 0 < v) :
    let L_pert : ℝ := (d : ℝ) + 1 + 16 * (d : ℝ) * M_max
    let κ : ℝ := min (1 / (4 * M_max * (2 + 4 * (d : ℝ)))) (1 / (2 * L_pert))
    let c_tail : ℝ := min (2 * κ ^ 2 / (Fintype.card Ω : ℝ) ^ 2)
      (1 / (16 * (d : ℝ) * (Fintype.card Ω : ℝ) ^ 4))
    partialFirstMoment d n j bk t *
        (plantedPartialMeasure d n j bk t).real
          {y | v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)} ≤
      (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω *
        (2 * (Fintype.card Ω : ℝ) + 2 * (Fintype.card Ω : ℝ) ^ 2) *
        Real.exp (-c_tail * (n : ℝ) * v ^ 2) := by
  intro L_pert κ c_tail
  let π₀ : Ω → ℝ := fun a => (bk.π (t : ℂ) a).re
  let M₀ : Ω → Ω → ℝ := fun a b => (bk.M (t : ℂ) a b).re
  have hM_symm : ∀ a b, M₀ a b = M₀ b a := fun a b => congrArg Complex.re (bk.M_symm (t : ℂ) a b)
  obtain ⟨hP_nn, _, _, hP_sum⟩ := kernel_real_P_props hπ_nn hπ_sum hM_nn hP_eq hM_row
  have := isProbabilityMeasure_plantedPartialMeasure hπ_nn hM_nn ha_pos
  have := isProbabilityMeasure_cmPartialMeasure hj2
  have hS : Fintype.card (RegHalfEdge d n) = d * n := by simp [RegHalfEdge, mul_comm]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmeas_sum : partialFirstMoment d n j bk t *
      (plantedPartialMeasure d n j bk t).real
        {y | v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)} =
      ∑ σ : Fin n → Ω, (∏ u : Fin n, π₀ (σ u)) *
        ((#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
          ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
            if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
            then partialEdgeWeight bk g t σ else 0) := by
    let Fset := Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω) =>
      v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)
    have hEeq : {y : RegPairing d n × (Fin n → Ω) |
        v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)} =
        ⋃ y ∈ Fset, ({y} : Set (RegPairing d n × (Fin n → Ω))) := by ext y; simp [Fset]
    rw [hEeq, measureReal_biUnion_finset (fun _ _ _ _ h => Set.disjoint_singleton.mpr h)
      (fun _ _ => MeasurableSet.singleton _), Finset.mul_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    have hcm : ∀ g : RegPairing d n, (cmPartialMeasure d n j).real {g} =
        if g ∈ partialPairingFinset (RegHalfEdge d n) j then
          (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ else 0 := fun g => by
      rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
      split_ifs <;> simp
    have hstep : ∀ (g : RegPairing d n) (σ : Fin n → Ω),
        (if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
          then partialFirstMoment d n j bk t * (plantedPartialMeasure d n j bk t).real {(g, σ)}
          else 0) =
          if g ∈ partialPairingFinset (RegHalfEdge d n) j then
            (∏ u : Fin n, π₀ (σ u)) * ((#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
              (if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
                then partialEdgeWeight bk g t σ else 0))
          else 0 := fun g σ => by
      rw [plantedPartialMeasure_real_singleton hπ_nn hM_nn ha_pos, hcm g]
      by_cases hg : g ∈ partialPairingFinset (RegHalfEdge d n) j <;>
        by_cases hv' : v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
      · simp only [hg, hv', ↓reduceIte, partialConfigWeight, π₀]; field_simp [ha_pos.ne']
      · simp [hg, hv']
      · simp [hg, hv']
      · simp [hg, hv']
    rw [Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun σ _ => hstep g σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      show Finset.univ.filter (fun g : RegPairing d n =>
          g ∈ partialPairingFinset (RegHalfEdge d n) j) =
        partialPairingFinset (RegHalfEdge d n) j by ext g; simp]
  rw [hmeas_sum]
  by_cases hv_big : 2 + 4 * (d : ℝ) ≤ v
  · have hzero : ∀ σ : Fin n → Ω, ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
        (if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
          then partialEdgeWeight bk g t σ else 0) = 0 := fun σ =>
      Finset.sum_eq_zero fun g _ => by
        have hle := profileL1Dist_le_const (j := j) hn hj2 hπ_nn hπ_sum hP_nn hP_sum g σ
        simp only [show ¬ v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t) by linarith,
          ↓reduceIte]
    simp only [hzero, mul_zero, Finset.sum_const_zero]; positivity
  · push Not at hv_big
    have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
    have hκv_le : κ * v ≤ 1 / (4 * M_max) :=
      (mul_le_mul (min_le_left _ _) hv_big.le hv.le (by positivity)).trans_eq (by
        have h24 : (0 : ℝ) < 2 + 4 * (d : ℝ) := by positivity
        field_simp [h24.ne', (by linarith : (0 : ℝ) < M_max).ne'])
    have hκv_pert : L_pert * (κ * v) ≤ v / 2 := by
      have hL_pos : 0 < L_pert := by positivity
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)
        hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
    let Pbad : (Fin n → Ω) → Prop :=
      fun σ => κ * v < ∑ a : Ω, |(typeCount σ a : ℝ) / (n : ℝ) - π₀ a|
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Pbad]
    have hS1_bound : ∑ σ ∈ Finset.univ.filter Pbad, (∏ u : Fin n, π₀ (σ u)) *
          ((#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
            ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
              if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
              then partialEdgeWeight bk g t σ else 0) ≤
        (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω * (2 * (Fintype.card Ω : ℝ)) *
          Real.exp (-c_tail * (n : ℝ) * v ^ 2) := by
      have hdrop : ∀ σ : Fin n → Ω,
          (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
              ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
                (if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
                  then partialEdgeWeight bk g t σ else 0) ≤
            (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω := fun σ =>
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => by
          split_ifs
          · exact le_rfl
          · exact Finset.prod_nonneg fun e _ => by
              induction e using Sym2.ind with | _ _ _ => exact hM_nn _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
          (partialEdgeWeight_avg_le hd hn hj1 hj2 hM_nn hquad σ)
      have hexp : Real.exp (-2 * (n : ℝ) * (κ * v) ^ 2 / (Fintype.card Ω : ℝ) ^ 2) ≤
          Real.exp (-c_tail * (n : ℝ) * v ^ 2) := Real.exp_le_exp.mpr (by
        have hle : c_tail ≤ 2 * κ ^ 2 / (Fintype.card Ω : ℝ) ^ 2 := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (n : ℝ) * v ^ 2)
        have h1 : 2 * κ ^ 2 / (Fintype.card Ω : ℝ) ^ 2 * ((n : ℝ) * v ^ 2) =
            2 * (n : ℝ) * (κ * v) ^ 2 / (Fintype.card Ω : ℝ) ^ 2 := by ring
        have h2 : -c_tail * (n : ℝ) * v ^ 2 = -(c_tail * ((n : ℝ) * v ^ 2)) := by ring
        have h3 : -2 * (n : ℝ) * (κ * v) ^ 2 / (Fintype.card Ω : ℝ) ^ 2 =
            -(2 * (n : ℝ) * (κ * v) ^ 2 / (Fintype.card Ω : ℝ) ^ 2) := by ring
        linarith)
      have hhoef := (hoeffding_typeCount_l1 (n := n) hn hπ_nn hπ_sum (r := κ * v)
        (by positivity)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      exact ((Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hdrop σ)
        (Finset.prod_nonneg fun u _ => hπ_nn _)).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (by rw [mul_comm _ ((((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω), mul_assoc]
            exact mul_le_mul_of_nonneg_left hhoef (by positivity))
    have hS2_bound : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ Pbad σ), (∏ u : Fin n, π₀ (σ u)) *
          ((#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
            ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
              if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
              then partialEdgeWeight bk g t σ else 0) ≤
        (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω * (2 * (Fintype.card Ω : ℝ) ^ 2) *
          Real.exp (-c_tail * (n : ℝ) * v ^ 2) := by
      have hinner : ∀ σ ∈ Finset.univ.filter (fun σ => ¬ Pbad σ),
          (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
              ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
                (if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
                  then partialEdgeWeight bk g t σ else 0) ≤
            (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω * (2 * (Fintype.card Ω : ℝ) ^ 2) *
              Real.exp (-c_tail * (n : ℝ) * v ^ 2) := fun σ hσ => by
        have hnot : ∑ a : Ω, |(typeCount σ a : ℝ) / (n : ℝ) - π₀ a| ≤ κ * v :=
          not_lt.mp (Finset.mem_filter.mp hσ).2
        have hclose := hnot.trans hκv_le
        let τ : RegHalfEdge d n → Ω := fun x => σ x.1
        let ρ : Ω → ℝ := fun a => (typeCount σ a : ℝ) / (n : ℝ)
        have hp₀_apply : ∀ a : Ω, (typeCount τ a : ℝ) / ((d * n : ℕ) : ℝ) = ρ a := fun a => by
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [τ, ρ, halfEdge_typeCount_eq, Nat.cast_mul]; field_simp [hdR, hnR.ne']
        let γ : ℝ := ∑ u : Ω, ∑ w : Ω, ρ u * ρ w * M₀ u w
        let Qt : Ω → Ω → ℝ := fun u w => ρ u * ρ w * M₀ u w / γ
        have hρ_nn : ∀ a, 0 ≤ ρ a := fun a => div_nonneg (Nat.cast_nonneg _) hnR.le
        have hρ_sum : ∑ a : Ω, ρ a = 1 := by
          simp only [ρ, ← Finset.sum_div, ← Nat.cast_sum, sum_typeCount, Fintype.card_fin,
            div_self hnR.ne']
        have hγ_half : (1 / 2 : ℝ) ≤ γ := (profileL1Dist_perturbation hn hj2 hM_max hπ_nn hπ_sum
          hM_nn hM_le hP_eq hM_row (1 : RegPairing d n) σ hclose).1
        have hγ_pos : 0 < γ := by linarith
        let A : (Ω → Ω → ℕ) → (Ω → ℕ) → Prop := fun P _ =>
          v / 4 < ∑ u : Ω, ∑ w : Ω, |(P u w : ℝ) / (n : ℝ) - (2 * (j : ℝ) / (n : ℝ)) * Qt u w|
        have hsub_g : ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
              (if v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
                then partialEdgeWeight bk g t σ else 0) ≤
            ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j,
              (if A (pairingPairCount g τ) (pairingSingleCount g τ)
                then pairingWeight M₀ hM_symm τ g else 0) := Finset.sum_le_sum fun g _ => by
          by_cases hv' : v < profileL1Dist (profileOf g σ) (profileCenter d n j bk t)
          · have hpert := (profileL1Dist_perturbation hn hj2 hM_max hπ_nn hπ_sum hM_nn hM_le
              hP_eq hM_row g σ hclose).2
            have hLnot := (mul_le_mul_of_nonneg_left hnot (by positivity : 0 ≤ L_pert)).trans
              hκv_pert
            have hA : A (pairingPairCount g τ) (pairingSingleCount g τ) := by
              dsimp only [A]; linarith
            simp only [hv', hA, ↓reduceIte]; exact le_rfl
          · simp only [hv', ↓reduceIte]
            split_ifs
            · exact Finset.prod_nonneg fun e _ => by
                induction e using Sym2.ind with | _ _ _ => exact hM_nn _ _
            · exact le_rfl
        have hE2 := lemma_E2_upper_bound hS hj2 τ M₀ hM_symm hM_nn
          (by simp only [hp₀_apply]; exact hγ_pos) A
        simp only [hp₀_apply] at hE2
        have hQ_nn : ∀ u w, 0 ≤ Qt u w := fun u w =>
          div_nonneg (mul_nonneg (mul_nonneg (hρ_nn u) (hρ_nn w)) (hM_nn u w)) hγ_pos.le
        have hQ_sum : ∑ u : Ω, ∑ w : Ω, Qt u w = 1 := by
          simp only [Qt, ← Finset.sum_div]; exact div_self hγ_pos.ne'
        have hexp : Real.exp (-(n : ℝ) * (v / 4) ^ 2 / ((d : ℝ) * (Fintype.card Ω : ℝ) ^ 4)) ≤
            Real.exp (-c_tail * (n : ℝ) * v ^ 2) := Real.exp_le_exp.mpr (by
          have hle : c_tail ≤ 1 / (16 * (d : ℝ) * (Fintype.card Ω : ℝ) ^ 4) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (n : ℝ) * v ^ 2)
          have h1 : 1 / (16 * (d : ℝ) * (Fintype.card Ω : ℝ) ^ 4) * ((n : ℝ) * v ^ 2) =
              (n : ℝ) * (v / 4) ^ 2 / ((d : ℝ) * (Fintype.card Ω : ℝ) ^ 4) := by ring
          have h2 : -c_tail * (n : ℝ) * v ^ 2 = -(c_tail * ((n : ℝ) * v ^ 2)) := by ring
          have h3 : -(n : ℝ) * (v / 4) ^ 2 / ((d : ℝ) * (Fintype.card Ω : ℝ) ^ 4) =
              -((n : ℝ) * (v / 4) ^ 2 / ((d : ℝ) * (Fintype.card Ω : ℝ) ^ 4)) := by ring
          linarith)
        have hA_nn : 0 ≤ ∑ a : Fin j → Ω × Ω, ∑ b : Fin (d * n - 2 * j) → Ω,
            if A (indepPairCount a) (typeCount b) then indepPairLaw Qt ρ a b else 0 :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
            split_ifs
            · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hQ_nn _ _)
                (Finset.prod_nonneg fun _ _ => hρ_nn _)
            · exact le_rfl
        have hhoef' := (hoeffding_indepPairCount_l1 hd hn hj1 hj2 hQ_nn
          (fun u w => by simp only [Qt, hM_symm u w]; ring) hQ_sum hρ_sum
          (r := v / 4) (by positivity)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        exact ((mul_le_mul_of_nonneg_left hsub_g (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
          hE2).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_one₀ hγ_pos.le (hquad ρ hρ_nn hρ_sum)) (by positivity))
            hhoef' hA_nn (by positivity)).trans_eq (by ring))
      have hS2_mass : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ Pbad σ), ∏ u : Fin n, π₀ (σ u) ≤ 1 := by
        have hall : ∑ σ : Fin n → Ω, ∏ u : Fin n, π₀ (σ u) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Ω) => π₀ a)]
          change ∏ _v : Fin n, ∑ a : Ω, (bk.π (t : ℂ) a).re = 1; rw [hπ_sum]; simp
        exact hall ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ =>
          Finset.prod_nonneg fun u _ => hπ_nn _
      exact ((Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hinner σ hσ)
          (Finset.prod_nonneg fun u _ => hπ_nn _)).trans_eq (Finset.sum_mul _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_right hS2_mass (by positivity)).trans_eq (one_mul _))
    linarith

end UpperBoundAndTail

/-! ### 4. Main Lemma E.3 and model instantiations -/

section LemmaE3

/-- **Lemma E.3 (`lem:rsb-planted-partial-profiles`, uniform kernel version)**: for fixed degree
`d ≥ 1`, finite spin space `Ω`, pairing-fraction floor `θ₀ ∈ (0, 1]`, kernel bound `M_max ≥ 1`,
and pair-switching floor `p_sw > 0`, there exist uniform constants `C, c, K > 0` and `n₀ ≥ 1` such
that for every Bethe kernel `(bk, t)` satisfying the real-kernel, nonpositive-eigenvalue
(`ρᵀ M ρ ≤ 1`), and pair-switching hypotheses with parameters `(M_max, p_sw)`, and every
`n ≥ n₀` and `j` with `θ₀ ≤ 2 j / (d n) ≤ 1`:
1. `0 < a_{n,j}` and `|log a_{n,j}| ≤ C log (n + 1)`, and
2. `ℚ_{n,j}(‖p - p*‖₁ > v) ≤ C (n + 1)^K exp(-c n v²)` for all `v > 0`. -/
theorem lemma_E3_planted_partial_profiles_uniform {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {θ₀ M_max p_sw : ℝ} (hθ₀ : 0 < θ₀) (hM_max : 1 ≤ M_max) (hp_sw : 0 < p_sw) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (bk : BetheKernel Ω) (t : ℝ),
        (∀ a, 0 < (bk.π (t : ℂ) a).re) →
        (∑ a : Ω, (bk.π (t : ℂ) a).re = 1) →
        (∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re) →
        (∀ a b, (bk.M (t : ℂ) a b).re ≤ M_max) →
        (∀ a b, (bk.P (t : ℂ) a b).re =
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re) →
        (∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1) →
        (∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
          ∑ a : Ω, ∑ b : Ω, ρ a * ρ b * (bk.M (t : ℂ) a b).re ≤ 1) →
        (∀ b c : Ω, b ≠ c →
          ∃ a : Ω, p_sw ≤ (bk.P (t : ℂ) a b).re ∧ p_sw ≤ (bk.P (t : ℂ) a c).re) →
        ∀ (n j : ℕ), n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
          0 < partialFirstMoment d n j bk t ∧
          |Real.log (partialFirstMoment d n j bk t)| ≤ C * Real.log ((n : ℝ) + 1) ∧
          ∀ v : ℝ, 0 < v →
            (plantedPartialMeasure d n j bk t).real
              {y | v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)} ≤
              C * ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * v ^ 2) := by
  let p_sw' : ℝ := min p_sw 1
  have hp_sw'_pos : 0 < p_sw' := lt_min hp_sw zero_lt_one
  let B : ℕ := Fintype.card Ω * (2 * Fintype.card Ω ^ 3 + (d + 1) * Fintype.card Ω)
  let K_low : ℕ := B + Fintype.card Ω ^ 2 + 2 * Fintype.card Ω
  let K_nat : ℕ := K_low + Fintype.card Ω
  let c_low : ℝ := p_sw' ^ B / ((d : ℝ) + 1) ^ (B + Fintype.card Ω ^ 2 + Fintype.card Ω)
  have hc_low : 0 < c_low := by positivity
  let L_pert : ℝ := (d : ℝ) + 1 + 16 * (d : ℝ) * M_max
  let κ : ℝ := min (1 / (4 * M_max * (2 + 4 * (d : ℝ)))) (1 / (2 * L_pert))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hqR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c_tail : ℝ := min (2 * κ ^ 2 / (Fintype.card Ω : ℝ) ^ 2)
    (1 / (16 * (d : ℝ) * (Fintype.card Ω : ℝ) ^ 4))
  let C_tail : ℝ := (((d : ℝ) + 1) ^ Fintype.card Ω *
    (2 * (Fintype.card Ω : ℝ) + 2 * (Fintype.card Ω : ℝ) ^ 2)) / c_low
  have hC_tail : 0 < C_tail := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_up : ℝ := (Fintype.card Ω : ℝ) * (Real.log ((d : ℝ) + 1) / Real.log 2 + 1)
  let C_lo : ℝ := |Real.log c_low| / Real.log 2 + (K_low : ℝ)
  let C : ℝ := max C_tail (max C_up (max C_lo 1))
  let n₀ : ℕ := max 1 (Nat.ceil (2 * (((B + Fintype.card Ω ^ 2 : ℕ) : ℝ)) /
    (θ₀ * (d : ℝ) * p_sw')))
  refine ⟨C, c_tail, (K_nat : ℝ), lt_of_lt_of_le hC_tail (le_max_left _ _),
    lt_min (by positivity) (by positivity),
    Nat.cast_pos.mpr (by dsimp only [K_nat, K_low]; have := Fintype.card_pos (α := Ω); omega),
    n₀, le_max_left _ _, ?_⟩
  intro bk t hπ_pos hπ_sum hM_nn hM_le hP_eq hM_row hquad hsw n j hn_ge hj2 hθj
  have hπ_nn : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re := fun a => (hπ_pos a).le
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have ha_lo : c_low / ((n : ℝ) + 1) ^ K_low ≤ partialFirstMoment d n j bk t :=
    partialFirstMoment_lower_bound hd hθ₀ hp_sw'_pos (min_le_right _ _) hπ_pos hπ_sum hM_nn hP_eq
      hM_row (fun b c hbc => by
        obtain ⟨a, h1, h2⟩ := hsw b c hbc
        exact ⟨a, (min_le_left _ _).trans h1, (min_le_left _ _).trans h2⟩) hj2 hθj hn_ge
  have ha_pos : 0 < partialFirstMoment d n j bk t := lt_of_lt_of_le (by positivity) ha_lo
  have hj1 : 1 ≤ j := by
    by_contra hj0; push Not at hj0; have hjz : j = 0 := by omega
    subst hjz; simp only [Nat.cast_zero, mul_zero, zero_div] at hθj; linarith
  have ha_up := partialFirstMoment_upper_bound hd hn1 hj1 hj2 hπ_nn hπ_sum hM_nn hquad
  have hdn_le : ((d * n : ℕ) : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) := by
    rw [Nat.cast_mul]; nlinarith
  have hlogn : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast Nat.succ_le_succ hn1)
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) := hlog2.trans_le hlogn
  have hlog_abs : |Real.log (partialFirstMoment d n j bk t)| ≤ C * Real.log ((n : ℝ) + 1) := by
    have hscale : ∀ x : ℝ, 0 ≤ x → x ≤ x / Real.log 2 * Real.log ((n : ℝ) + 1) := fun x hx => by
      calc x = x / Real.log 2 * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ x / Real.log 2 * Real.log ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlogn (by positivity)
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := Real.log_le_log (by positivity : 0 < c_low / ((n : ℝ) + 1) ^ K_low) ha_lo
      rw [Real.log_div hc_low.ne' (by positivity), Real.log_pow] at h1
      have h2 := (neg_le_abs (Real.log c_low)).trans (hscale _ (abs_nonneg _))
      have hClo : C_lo ≤ C :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have h3 : -Real.log (partialFirstMoment d n j bk t) ≤ C_lo * Real.log ((n : ℝ) + 1) := by
        dsimp only [C_lo]; linarith
      linarith [mul_le_mul_of_nonneg_right hClo hlogn_pos.le]
    · have h1 := Real.log_le_log ha_pos (ha_up.trans (pow_le_pow_left₀ (by positivity) hdn_le _))
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h1
      have h2 := hscale (Real.log ((d : ℝ) + 1)) (Real.log_nonneg (by linarith))
      have hCup : C_up ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : Real.log (partialFirstMoment d n j bk t) ≤ C_up * Real.log ((n : ℝ) + 1) := by
        dsimp only [C_up]
        have := mul_le_mul_of_nonneg_left (add_le_add_right h2 (Real.log ((n : ℝ) + 1)))
          (Nat.cast_nonneg (Fintype.card Ω))
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right hCup hlogn_pos.le)
  refine ⟨ha_pos, hlog_abs, fun v hv => ?_⟩
  have hnum := plantedPartialMeasure_profile_tail_numer hd hn1 hj1 hj2 hM_max hπ_nn hπ_sum hM_nn
    hM_le hP_eq hM_row hquad ha_pos hv
  have hdiv : (plantedPartialMeasure d n j bk t).real
        {y | v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)} ≤
      ((((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω *
          (2 * (Fintype.card Ω : ℝ) + 2 * (Fintype.card Ω : ℝ) ^ 2) *
          Real.exp (-c_tail * (n : ℝ) * v ^ 2)) / (c_low / ((n : ℝ) + 1) ^ K_low) :=
    (le_div_iff₀ (by positivity)).mpr
      (((mul_le_mul_of_nonneg_left ha_lo measureReal_nonneg).trans_eq (mul_comm _ _)).trans hnum)
  have hpow_dn : (((d * n : ℕ) : ℝ) + 1) ^ Fintype.card Ω ≤
      ((d : ℝ) + 1) ^ Fintype.card Ω * ((n : ℝ) + 1) ^ Fintype.card Ω := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hdn_le _
  have heq : (((d : ℝ) + 1) ^ Fintype.card Ω * ((n : ℝ) + 1) ^ Fintype.card Ω *
      (2 * (Fintype.card Ω : ℝ) + 2 * (Fintype.card Ω : ℝ) ^ 2) *
      Real.exp (-c_tail * (n : ℝ) * v ^ 2)) / (c_low / ((n : ℝ) + 1) ^ K_low) =
      C_tail * ((n : ℝ) + 1) ^ K_nat * Real.exp (-c_tail * (n : ℝ) * v ^ 2) := by
    simp only [C_tail, K_nat, pow_add]; field_simp [hc_low.ne']
  rw [Real.rpow_natCast]
  exact hdiv.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow_dn (by positivity)) (Real.exp_pos _).le)
      (by positivity)).trans (heq.symm ▸ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le))

/-- **Lemma E.3 (`lem:rsb-planted-partial-profiles`, general single-kernel form)**. -/
theorem lemma_E3_planted_partial_profiles {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (bk : BetheKernel Ω) (t : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hπ_pos : ∀ a, 0 < (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (hP_eq : ∀ a b, (bk.P (t : ℂ) a b).re =
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re)
    (hM_row : ∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1)
    (hquad : ∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
      ∑ a : Ω, ∑ b : Ω, ρ a * ρ b * (bk.M (t : ℂ) a b).re ≤ 1)
    (hsw : ∃ p_sw : ℝ, 0 < p_sw ∧ ∀ b c : Ω, b ≠ c →
      ∃ a : Ω, p_sw ≤ (bk.P (t : ℂ) a b).re ∧ p_sw ≤ (bk.P (t : ℂ) a c).re) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n j : ℕ), n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        0 < partialFirstMoment d n j bk t ∧
        |Real.log (partialFirstMoment d n j bk t)| ≤ C * Real.log ((n : ℝ) + 1) ∧
        ∀ v : ℝ, 0 < v →
          (plantedPartialMeasure d n j bk t).real
            {y | v < profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)} ≤
            C * ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * v ^ 2) := by
  rcases hsw with ⟨p_sw, hp_sw, hsw⟩
  let M_max : ℝ := max 1 (∑ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re)
  have hM_le : ∀ a b, (bk.M (t : ℂ) a b).re ≤ M_max := fun a b =>
    ((Finset.single_le_sum (fun b' _ => hM_nn a b') (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => hM_nn a' b')
        (Finset.mem_univ a))).trans (le_max_right _ _)
  obtain ⟨C, c, K, hC, hc, hK, n₀, hn₀, hmain⟩ :=
    lemma_E3_planted_partial_profiles_uniform (Ω := Ω) hd hθ₀ (le_max_left 1 _) hp_sw
  exact ⟨C, c, K, hC, hc, hK, n₀, hn₀,
    hmain bk t hπ_pos hπ_sum hM_nn hM_le hP_eq hM_row hquad hsw⟩

/-- **Lemma E.3** instantiated for the hardcore model (`α ∈ (0, 1/2)`). -/
theorem lemma_E3_hardcore {d : ℕ} (hd : 1 ≤ d) {α θ₀ : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hθ₀ : 0 < θ₀) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n j : ℕ), n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        0 < partialFirstMoment d n j (hardcoreKernel d) α ∧
        |Real.log (partialFirstMoment d n j (hardcoreKernel d) α)| ≤ C * Real.log ((n : ℝ) + 1) ∧
        ∀ v : ℝ, 0 < v →
          (plantedPartialMeasure d n j (hardcoreKernel d) α).real
            {y | v < profileL1Dist (profileOf y.1 y.2)
              (profileCenter d n j (hardcoreKernel d) α)} ≤
            C * ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * v ^ 2) := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have hπ : ∀ a : Bool, ((hardcoreKernel d).π (α : ℂ) a).re = if a then α else 1 - α := fun a => by
    cases a <;> simp [hardcoreKernel_π_false, hardcoreKernel_π_true]
  have hM : ∀ a b : Bool, ((hardcoreKernel d).M (α : ℂ) a b).re =
      match a, b with
      | false, false => (1 - 2 * α) / (1 - α) ^ 2
      | true, true => 0
      | _, _ => 1 / (1 - α) := fun a b => by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    have h1C : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1α.ne'
    cases a <;> cases b
    · rw [show (hardcoreKernel d).M (α : ℂ) false false =
          (((1 - 2 * α) / (1 - α) ^ 2 : ℝ) : ℂ) by
        rw [BetheKernel.M, hardcoreKernel_π_false]; simp only [hardcoreKernel]; push_cast; ring,
        Complex.ofReal_re]
    · rw [show (hardcoreKernel d).M (α : ℂ) false true = ((1 / (1 - α) : ℝ) : ℂ) by
        rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        simp only [hardcoreKernel]; push_cast; field_simp [hαC, h1C], Complex.ofReal_re]
    · rw [show (hardcoreKernel d).M (α : ℂ) true false = ((1 / (1 - α) : ℝ) : ℂ) by
        rw [BetheKernel.M_symm, BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        simp only [hardcoreKernel]; push_cast; field_simp [hαC, h1C], Complex.ofReal_re]
    · simp [BetheKernel.M, hardcoreKernel]
  have hP : ∀ a b : Bool, ((hardcoreKernel d).P (α : ℂ) a b).re =
      match a, b with | false, false => 1 - 2 * α | true, true => 0 | _, _ => α := fun a b => by
    cases a <;> cases b <;> simp [hardcoreKernel]
  refine lemma_E3_planted_partial_profiles hd (hardcoreKernel d) α hθ₀ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; rw [hπ a]; cases a <;> simp <;> linarith
  · simp [hπ]
  · intro a b; rw [hM a b]; cases a <;> cases b <;> positivity
  · intro a b; rw [hP a b, hπ a, hπ b, hM a b]
    cases a <;> cases b <;> simp <;> field_simp [h1α.ne']
  · intro a; simp only [Fintype.sum_bool, hM, hπ]
    cases a
    · simp; field_simp [h1α.ne']; ring
    · simp; field_simp [h1α.ne']
  · intro ρ _ hρs
    simp only [Fintype.sum_bool, hM] at hρs ⊢; rw [show ρ false = 1 - ρ true by linarith]
    have hdiff : 1 - ((1 - ρ true) * ((1 - ρ true) * ((1 - 2 * α) / (1 - α) ^ 2)) +
        (1 - ρ true) * (ρ true * (1 / (1 - α))) +
        (ρ true * ((1 - ρ true) * (1 / (1 - α))) + ρ true * (ρ true * 0))) =
        (ρ true - α) ^ 2 / (1 - α) ^ 2 := by field_simp [h1α.ne']; ring
    linarith [show 0 ≤ (ρ true - α) ^ 2 / (1 - α) ^ 2 by positivity]
  · refine ⟨min (1 - 2 * α) α, lt_min h12α hα0, fun b c _ => ⟨false, ?_, ?_⟩⟩
    · rw [hP false b]; cases b <;> simp
    · rw [hP false c]; cases c <;> simp

private lemma pottsKernel_lemma_E3_hypotheses (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ a : Fin q, 0 < ((pottsKernel d q).π (β : ℂ) a).re) ∧
    (∑ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1) ∧
    (∀ a b : Fin q, 0 ≤ ((pottsKernel d q).M (β : ℂ) a b).re) ∧
    (∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re ≤ 2) ∧
    (∀ a b : Fin q, ((pottsKernel d q).P (β : ℂ) a b).re =
      ((pottsKernel d q).π (β : ℂ) a).re * ((pottsKernel d q).π (β : ℂ) b).re *
        ((pottsKernel d q).M (β : ℂ) a b).re) ∧
    (∀ a : Fin q, ∑ b : Fin q,
      ((pottsKernel d q).M (β : ℂ) a b).re * ((pottsKernel d q).π (β : ℂ) b).re = 1) ∧
    (∀ ρ : Fin q → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Fin q, ρ a = 1 →
      ∑ a : Fin q, ∑ b : Fin q, ρ a * ρ b * ((pottsKernel d q).M (β : ℂ) a b).re ≤ 1) ∧
    (∀ a b : Fin q, ((pottsKernel d q).P (β : ℂ) a b).re =
      (if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hπ : ∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    rw [pottsKernel_π d (by omega) hdenC a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hM : ∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re =
      (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) := fun a b => by
    rw [pottsKernel_M d (by omega) hdenC a b,
      show (q : ℂ) * (if a = b then (β : ℂ) else 1) / ((q : ℂ) - 1 + (β : ℂ)) =
        (((q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) by
        split_ifs <;> push_cast <;> rfl, Complex.ofReal_re]
  have hP : ∀ a b : Fin q, ((pottsKernel d q).P (β : ℂ) a b).re =
      (if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)) := fun a b => by
    rw [show (pottsKernel d q).P (β : ℂ) a b =
        (((if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)) : ℝ) : ℂ) by
        simp only [pottsKernel]; split_ifs <;> push_cast <;> rfl, Complex.ofReal_re]
  refine ⟨fun a => by rw [hπ a]; positivity, ?_, ?_, ?_, ?_, ?_, ?_, hP⟩
  · simp only [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hqpos.ne'
  · intro a b; rw [hM a b]; split_ifs <;> positivity
  · intro a b; rw [hM a b, div_le_iff₀ hdenR]
    have hif : (if a = b then β else (1 : ℝ)) ≤ 1 := by split_ifs <;> linarith
    nlinarith
  · intro a b; rw [hP a b, hπ a, hπ b, hM a b]; field_simp [hqpos.ne', hdenR.ne']
  · intro a; simp_rw [hM a, hπ]
    have hsum : (∑ b : Fin q, if a = b then β else (1 : ℝ)) = (q : ℝ) - 1 + β := by
      rw [show (∑ b : Fin q, if a = b then β else (1 : ℝ)) =
          (∑ b : Fin q, if b = a then β - 1 else 0) + ∑ _b : Fin q, (1 : ℝ) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by by_cases h : a = b <;> simp [h, eq_comm]]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]; ring
    rw [show ∑ b : Fin q, (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) * (1 / (q : ℝ)) =
        (∑ b : Fin q, if a = b then β else (1 : ℝ)) / ((q : ℝ) - 1 + β) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by field_simp [hqpos.ne'],
      hsum, div_self hdenR.ne']
  · intro ρ _ hρs
    have hcs : (1 : ℝ) ≤ (q : ℝ) * ∑ a : Fin q, ρ a ^ 2 := by
      simpa [hρs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1 : ℝ)) ρ
    have hquad_eq : ∑ a : Fin q, ∑ b : Fin q, ρ a * ρ b * ((pottsKernel d q).M (β : ℂ) a b).re =
        (q : ℝ) / ((q : ℝ) - 1 + β) * (1 - (1 - β) * ∑ a : Fin q, ρ a ^ 2) := by
      have hterm : ∀ a b : Fin q, ρ a * ρ b * ((q : ℝ) * (if a = b then β else 1) /
          ((q : ℝ) - 1 + β)) =
          (q : ℝ) / ((q : ℝ) - 1 + β) * (ρ a * ρ b - (1 - β) * (if b = a then ρ a ^ 2 else 0)) :=
        fun a b => by
          by_cases h : a = b
          · subst h; simp only [↓reduceIte]; ring
          · simp only [h, Ne.symm h, ↓reduceIte]; ring
      simp_rw [hM, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [show ∑ a : Fin q, ∑ b : Fin q, (if b = a then ρ a ^ 2 else 0) =
          ∑ a : Fin q, ρ a ^ 2 from Finset.sum_congr rfl fun a _ => by simp]
      simp only [hρs, mul_one]
    rw [hquad_eq, div_mul_eq_mul_div, div_le_one hdenR]; nlinarith

/-- **Lemma E.3** instantiated for the antiferromagnetic `q`-state Potts model (`q ≥ 2`,
`β ∈ (0, 1]`). -/
theorem lemma_E3_potts {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) {β θ₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hθ₀ : 0 < θ₀) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n j : ℕ), n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        0 < partialFirstMoment d n j (pottsKernel d q) β ∧
        |Real.log (partialFirstMoment d n j (pottsKernel d q) β)| ≤ C * Real.log ((n : ℝ) + 1) ∧
        ∀ v : ℝ, 0 < v →
          (plantedPartialMeasure d n j (pottsKernel d q) β).real
            {y | v < profileL1Dist (profileOf y.1 y.2)
              (profileCenter d n j (pottsKernel d q) β)} ≤
            C * ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * v ^ 2) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hπ_pos, hπ_sum, hM_nn, _, hP_eq, hM_row, hquad, hP⟩ :=
    pottsKernel_lemma_E3_hypotheses d hq hβ0.le hβ1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  refine lemma_E3_planted_partial_profiles hd (pottsKernel d q) β hθ₀ hπ_pos hπ_sum hM_nn hP_eq
    hM_row hquad ⟨β / ((q : ℝ) * ((q : ℝ) - 1 + β)), by positivity, fun b c _ => ⟨b, ?_, ?_⟩⟩
  · rw [hP b b]; simp
  · rw [hP b c]; split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right hβ1 (by positivity)

/-- **Lemma E.3** for `q`-state Potts (`q ≥ 3`) with constants **uniform across all `β ∈ [0, 1]`**
(including proper `q`-colorings at `β = 0` and the uniform small-`x` regime of Appendix E.4
Step 3). -/
theorem lemma_E3_potts_uniform {d q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
        ∀ (n j : ℕ), n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
          0 < partialFirstMoment d n j (pottsKernel d q) β ∧
          |Real.log (partialFirstMoment d n j (pottsKernel d q) β)| ≤ C * Real.log ((n : ℝ) + 1) ∧
          ∀ v : ℝ, 0 < v →
            (plantedPartialMeasure d n j (pottsKernel d q) β).real
              {y | v < profileL1Dist (profileOf y.1 y.2)
                (profileCenter d n j (pottsKernel d q) β)} ≤
              C * ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * v ^ 2) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨C, c, K, hC, hc, hK, n₀, hn₀, hmain⟩ :=
    lemma_E3_planted_partial_profiles_uniform (Ω := Fin q) hd hθ₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by positivity : (0 : ℝ) < 1 / (q : ℝ) ^ 2)
  refine ⟨C, c, K, hC, hc, hK, n₀, hn₀, fun β hβ0 hβ1 => ?_⟩
  obtain ⟨hπ_pos, hπ_sum, hM_nn, hM_le, hP_eq, hM_row, hquad, hP⟩ :=
    pottsKernel_lemma_E3_hypotheses d (q := q) (by omega) hβ0 hβ1
  refine hmain (pottsKernel d q) β hπ_pos hπ_sum hM_nn hM_le hP_eq hM_row hquad fun b c _ => ?_
  have hne : (Finset.univ \ ({b, c} : Finset (Fin q))).Nonempty := Finset.card_pos.mp (by
    have hle : #({b, c} : Finset (Fin q)) ≤ 2 := Finset.card_le_two
    have hsub := Finset.le_card_sdiff ({b, c} : Finset (Fin q)) (Finset.univ : Finset (Fin q))
    rw [Finset.card_univ, Fintype.card_fin] at hsub; omega)
  obtain ⟨a, ha⟩ := hne
  have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp ha).2 (by simp [h])
  have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp ha).2 (by simp [h])
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  have hden_le : (q : ℝ) * ((q : ℝ) - 1 + β) ≤ (q : ℝ) ^ 2 := by rw [sq]; nlinarith
  refine ⟨a, ?_, ?_⟩
  · rw [hP a b]; simp only [hab, ↓reduceIte]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
  · rw [hP a c]; simp only [hac, ↓reduceIte]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le

/-- **Lemma E.3** instantiated for proper `q`-colorings (`q ≥ 3`, `β = 0`). -/
theorem lemma_E3_coloring {d q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n j : ℕ), n₀ ≤ n → 2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        0 < partialFirstMoment d n j (pottsKernel d q) 0 ∧
        |Real.log (partialFirstMoment d n j (pottsKernel d q) 0)| ≤ C * Real.log ((n : ℝ) + 1) ∧
        ∀ v : ℝ, 0 < v →
          (plantedPartialMeasure d n j (pottsKernel d q) 0).real
            {y | v < profileL1Dist (profileOf y.1 y.2)
              (profileCenter d n j (pottsKernel d q) 0)} ≤
            C * ((n : ℝ) + 1) ^ K * Real.exp (-c * (n : ℝ) * v ^ 2) := by
  obtain ⟨C, c, K, hC, hc, hK, n₀, hn₀, hmain⟩ := lemma_E3_potts_uniform hd hq hθ₀
  exact ⟨C, c, K, hC, hc, hK, n₀, hn₀, hmain 0 le_rfl zero_le_one⟩

end LemmaE3

end Papers.arxiv_2610_40510
