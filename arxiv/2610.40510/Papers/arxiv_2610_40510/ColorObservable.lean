module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorPoisson
public import Papers.arxiv_2610_40510.ColorMarginal
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging observations of a Poisson number of messages

Work with an algebra of continuous functions with at most exponential growth
in the degree. Its expectation is a positive linear map for every Poisson rate.
This allows the entropy estimates to be proved pointwise before averaging.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory ProbabilityTheory Finset BetheVariation
open scoped Finset Papers.arxiv_2610_40510

/-- Real functions of a variable number of messages. -/
abbrev Obs (q : ℕ) := (k : ℕ) → (Fin k → Msg q) → ℝ

/-- An algebra on which the iterated expectation is finite. -/
@[expose] noncomputable def tests (q : ℕ) : Subalgebra ℝ (Obs q) where
  carrier := {F | (∀ k, Continuous (F k)) ∧ ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ k x, |F k x| ≤ C * D ^ k}
  algebraMap_mem' r := by
    refine ⟨fun _ => continuous_const, |r|, 1, abs_nonneg _, zero_le_one, fun k _ => ?_⟩
    change |r| ≤ _
    simp
  add_mem' := by
    rintro F G ⟨hF, C, D, hC, hD, h⟩ ⟨hG, A, B, hA, hB, g⟩
    refine ⟨fun k => (hF k).add (hG k), C + A, max D B, add_nonneg hC hA,
      le_max_of_le_left hD, fun k x => ?_⟩
    rw [add_mul]
    exact (abs_add_le (F k x) (G k x)).trans (add_le_add
      ((h k x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hD (le_max_left _ _) _) hC))
      ((g k x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB (le_max_right _ _) _) hA)))
  mul_mem' := by
    rintro F G ⟨hF, C, D, hC, hD, h⟩ ⟨hG, A, B, hA, hB, g⟩
    refine ⟨fun k => (hF k).mul (hG k), C * A, D * B, mul_nonneg hC hA,
      mul_nonneg hD hB, fun k x => ?_⟩
    change |F k x * G k x| ≤ _
    rw [abs_mul, mul_pow, mul_mul_mul_comm C A]
    exact mul_le_mul (h k x) (g k x) (abs_nonneg _) (by positivity)

/-- A test function in the algebra. -/
abbrev Test (q : ℕ) := ↥(tests q)

variable {q : ℕ}

/-- Pointwise evaluation, preserving the algebra operations. -/
@[expose] noncomputable def ev (k : ℕ) (x : Fin k → Msg q) : Test q →ₐ[ℝ] ℝ where
  toFun F := F.1 k x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma ev_cts (F : Test q) (k : ℕ) : Continuous fun x => ev k x F := F.2.1 k

/-- A continuous function dominated in absolute value by a test is admissible. -/
lemma test_of_le (F : Obs q) (hc : ∀ k, Continuous (F k)) (G : Test q)
    (h : ∀ k x, |F k x| ≤ ev k x G) : F ∈ tests q := by
  obtain ⟨_, C, D, hC, hD, g⟩ := G.2
  exact ⟨hc, C, D, hC, hD, fun k x => (h k x).trans ((le_abs_self _).trans (g k x))⟩

/-- Average over independent messages conditional on degree. -/
@[expose] noncomputable def atDegree (ν : Law q) (k : ℕ) : Test q →ₗ[ℝ] ℝ where
  toFun F := ∫ x, ev k x F ∂Measure.pi fun _ => (ν : Measure (Msg q))
  map_add' F G := by
    simp_rw [map_add]
    exact integral_add (int_cts (ev_cts F k)) (int_cts (ev_cts G k))
  map_smul' r F := by simp [integral_const_mul]

lemma atDegree_def (ν : Law q) (k : ℕ) (F : Test q) :
    atDegree ν k F = ∫ x, ev k x F ∂Measure.pi fun _ => (ν : Measure (Msg q)) := rfl

lemma integrable_degree (ν : Law q) (r : ℝ) (F : Test q) :
    Integrable (fun k => atDegree ν k F) (poissonMeasure r.toNNReal) := by
  obtain ⟨_, C, D, hC, hD, h⟩ := F.2
  refine ((poisson_power r.toNNReal hD).1.const_mul C).mono'
    (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun k => ?_)
  rw [atDegree_def]
  have he : ∀ x, ‖ev k x F‖ ≤ C * D ^ k := fun x => by
    rw [Real.norm_eq_abs]
    exact h k x
  exact (norm_integral_le_of_norm_le (integrable_const (C * D ^ k))
    (ae_of_all _ he)).trans_eq (by simp)

/-- Average over independent messages with a Poisson degree. -/
@[expose] noncomputable def avg (ν : Law q) (r : ℝ) : Test q →ₗ[ℝ] ℝ where
  toFun F := ∫ k, atDegree ν k F ∂poissonMeasure r.toNNReal
  map_add' F G := by
    simp_rw [map_add]
    exact integral_add (integrable_degree ν r F) (integrable_degree ν r G)
  map_smul' s F := by simp [integral_const_mul]

lemma avg_def (ν : Law q) (r : ℝ) (F : Test q) :
    avg ν r F = ∫ k, atDegree ν k F ∂poissonMeasure r.toNNReal := rfl

lemma avg_le (ν : Law q) (r : ℝ) {F G : Test q} (h : ∀ k x, ev k x F ≤ ev k x G) :
    avg ν r F ≤ avg ν r G :=
  integral_mono (integrable_degree ν r F) (integrable_degree ν r G) fun k =>
    integral_mono (int_cts (ev_cts F k)) (int_cts (ev_cts G k)) (h k)

end Papers.arxiv_2610_40510.ColorEntropy
