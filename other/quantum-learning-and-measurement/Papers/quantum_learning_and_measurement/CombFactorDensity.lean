/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorApprox

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous uniform and L² approximation

The regularizer fixes the reference exactly. We control the error near
that reference by continuity and away from it by the uniform polynomial
error. The real-line squared errors are dominated by an integrable
function independent of the approximation index.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Filter Metric
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology

variable {P : List Port} {J : Response P} {κ c : ℝ}

/-- `errSq` is given by `‖A.top (cayley κ x) - B.top (cayley κ x)‖^2`. -/
def errSq (κ : ℝ) (A B : Response P) (x : ℝ) : ℝ :=
  ‖A.top (cayley κ x) - B.top (cayley κ x)‖^2

/-- `Regulated` is given by `∀ n, ∀ z ∈ boundary, ‖(K n).top z - J.top z‖ ≤ edge z * (1 / radius
n) + ((1 / radius n) / (edge z + 1 / radius n)) * ‖J.top z - J.top 1‖`. -/
def Regulated (J : Response P) (K : ℕ → Response P) : Prop :=
  ∀ n, ∀ z ∈ boundary, ‖(K n).top z - J.top z‖ ≤
    edge z * (1 / radius n) + ((1 / radius n) / (edge z + 1 / radius n)) *
      ‖J.top z - J.top 1‖

theorem Regulated.uniform {K : ℕ → Response P} (hr : Regulated J K)
    (hc : ContinuousOn J.top boundary) :
    TendstoUniformlyOn (fun n => (K n).top) J.top atTop boundary := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have h1 : (1 : ℂ) ∈ boundary := mem_boundary.mpr (by simp)
  obtain ⟨δ, hd, hsmall⟩ := Metric.continuousWithinAt_iff.mp (hc 1 h1) (ε/2) (by positivity)
  obtain ⟨M, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (hc.sub (continuousOn_const (c := J.top 1)))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 1 h1)
  have ht : Tendsto (fun n => 4 * (1 / radius n) + (1 / radius n) / δ^2 * M)
      atTop (𝓝 0) := by
    simpa using (inv_radius_lim.const_mul 4).add ((inv_radius_lim.div_const (δ^2)).mul_const M)
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn
  intro z hz
  rw [dist_eq_norm']
  apply (hr n z hz).trans_lt
  let a := 1 / radius n
  have ha : 0 < a := one_div_pos.mpr (radius_pos n)
  have hbase := mul_le_mul_of_nonneg_right (edge_le hz) ha.le
  have hq : 0 < edge z + a := add_pos_of_nonneg_of_pos (edge_nonneg z) ha
  change 4 * a + a / δ^2 * M < ε/2 at hn
  change edge z * a + a / (edge z + a) * ‖J.top z - J.top 1‖ < ε
  by_cases hs : dist z 1 < δ
  · have hd' := hsmall hz hs
    rw [dist_eq_norm] at hd'
    have hle : a / (edge z + a) ≤ 1 :=
      (div_le_one hq).mpr (le_add_of_nonneg_left (edge_nonneg z))
    linarith only [hbase, hd', mul_le_of_le_one_left (norm_nonneg (J.top z - J.top 1)) hle,
      hn, (show 0 ≤ a / δ^2 * M by positivity)]
  · rw [dist_eq_norm] at hs
    have hed : δ^2 ≤ edge z + a :=
      (pow_le_pow_left₀ hd.le (le_of_not_gt hs) 2).trans (le_add_of_nonneg_right ha.le)
    have hle := mul_le_mul (div_le_div_of_nonneg_left ha.le (by positivity) hed)
      (show ‖J.top z - J.top 1‖ ≤ M from hm _ hz) (norm_nonneg _) (by positivity)
    linarith only [hle, hbase, hn, he]

theorem Regulated.dominated {K : ℕ → Response P} (hr : Regulated J K)
    (hk : 0 < κ) (n : ℕ) (x : ℝ) :
    errSq κ (K n) J x ≤ 8 * chord κ x + 2 * ‖J.top (cayley κ x) - J.top 1‖^2 := by
  let z := cayley κ x
  have hz : z ∈ boundary := mem_boundary.mpr (cayley_norm hk x)
  have ha : 0 < 1 / radius n := one_div_pos.mpr (radius_pos n)
  have ha' : 1 / radius n ≤ 1 := (div_le_one (radius_pos n)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hle : (1 / radius n) / (edge z + 1 / radius n) ≤ 1 :=
    (div_le_one (add_pos_of_nonneg_of_pos (edge_nonneg _) ha)).mpr
      (le_add_of_nonneg_left (edge_nonneg _))
  have h := (hr n z hz).trans (add_le_add
    (mul_le_of_le_one_right (edge_nonneg _) ha')
    (mul_le_of_le_one_left (norm_nonneg _) hle))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  change _ ≤ 8 * edge z + 2 * ‖J.top z - J.top 1‖^2
  linarith only [sq_nonneg (edge z - ‖J.top z - J.top 1‖),
    mul_le_mul_of_nonneg_left (edge_le hz) (edge_nonneg z)]

theorem Regulated.L2 {K : ℕ → Response P} (hr : Regulated J K)
    (hk : 0 < κ) (hc : ContinuousOn J.top boundary) (hK : ∀ n, Continuous (K n).top)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2)) :
    (∀ n, Integrable (errSq κ (K n) J)) ∧
    Tendsto (fun n => ∫ x, errSq κ (K n) J x) atTop (𝓝 0) := by
  let g := fun x => 8 * chord κ x + 2 * ‖J.top (cayley κ x) - J.top 1‖^2
  have hg : Integrable g := ((chord_integrable hk).const_mul 8).add (hi.const_mul 2)
  have hcont (n) : Continuous (errSq κ (K n) J) := by
    have hj := hc.comp_continuous (cayley_continuous hk)
      (fun x => mem_boundary.mpr (cayley_norm hk x))
    exact (((hK n).comp (cayley_continuous hk)).sub hj).norm.pow 2
  have hb (n) : ∀ᵐ x, ‖errSq κ (K n) J x‖ ≤ g x :=
    Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ errSq κ (K n) J x from sq_nonneg _)]
      exact hr.dominated hk n x
  refine ⟨fun n => hg.mono' (hcont n).aestronglyMeasurable (hb n), ?_⟩
  have ht : Tendsto (fun n => ∫ x, errSq κ (K n) J x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence g
      (fun n => (hcont n).aestronglyMeasurable) hg hb
    filter_upwards with x
    have h := (hr.uniform hc).tendsto_at (mem_boundary.mpr (cayley_norm hk x))
    simpa only [errSq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((h.sub_const (J.top (cayley κ x))).norm.pow 2)
  simpa using ht

/-- All hypotheses delivered to the polynomial synthesis and cost estimates. -/
structure Approximation (κ : ℝ) (J : Response P) (K : ℕ → Response P) : Prop where
  /-- `Approximation.causal` has type `∀ n, (K n).Causal`. -/
  causal : ∀ n, (K n).Causal
  /-- `Approximation.trig` has type `∀ n, TrigMatrix (K n).top`. -/
  trig : ∀ n, TrigMatrix (K n).top
  /-- `Approximation.positive` has type `∀ n, ∀ z ∈ boundary, ((K n).top z).PosDef`. -/
  positive : ∀ n, ∀ z ∈ boundary, ((K n).top z).PosDef
  /-- `Approximation.continuous` has type `∀ n, Continuous (K n).top`. -/
  continuous : ∀ n, Continuous (K n).top
  /-- `Approximation.reference` has type `∀ n, (K n).top 1 = J.top 1`. -/
  reference : ∀ n, (K n).top 1 = J.top 1
  /-- `Approximation.uniform` has type `TendstoUniformlyOn (fun n => (K n).top) J.top atTop
  boundary`. -/
  uniform : TendstoUniformlyOn (fun n => (K n).top) J.top atTop boundary
  /-- `Approximation.integrable` has type `∀ n, Integrable (errSq κ (K n) J)`. -/
  integrable : ∀ n, Integrable (errSq κ (K n) J)
  /-- `Approximation.l2` has type `Tendsto (fun n => ∫ x, errSq κ (K n) J x) atTop (𝓝 0)`. -/
  l2 : Tendsto (fun n => ∫ x, errSq κ (K n) J x) atTop (𝓝 0)

theorem polynomial_density (hk : 0 < κ) (h : J.Causal) (hc : 0 < c)
    (hj : ContinuousOn J.top boundary) (hb : ∀ z ∈ boundary, Dominates (J.top z) c)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2)) :
    ∃ K, Approximation κ J K := by
  choose K hca ht hcont h1 hh hr using fun n =>
    regulated_polynomial h hj (fun z hz => (hb z hz).hermitian) (one_div_pos.mpr (radius_pos n))
  have hreg : Regulated J K := hr
  have hu := hreg.uniform hj
  obtain ⟨hi', hl⟩ := hreg.L2 hk hj hcont hi
  obtain ⟨N, hn⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hu (c/2) (by positivity))
  refine ⟨fun n => K (n + N), fun _ => hca _, fun _ => ht _, ?_, fun _ => hcont _,
    fun _ => h1 _, ?_, fun _ => hi' _, hl.comp (tendsto_add_atTop_nat N)⟩
  · intro n z hz
    have hd := hn (n + N) (Nat.le_add_left _ _) z hz
    rw [dist_eq_norm'] at hd
    have hp := (hb z hz).perturb ((hh _ z).sub (hb z hz).hermitian) hd.le
    rw [add_sub_cancel] at hp
    exact hp.positive (by linarith)
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε he => (tendsto_add_atTop_nat N).eventually
      (Metric.tendstoUniformlyOn_iff.mp hu ε he)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
