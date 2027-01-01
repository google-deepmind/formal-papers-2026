module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A feasible single-set profile

A size-`k` independent set has `d k` half-edges directed from selected
vertices to their complement. The remaining diagonal count is even. The
single profile already gives the required first-moment lower bound.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Finset ColorEntropy
open scoped Finset Matrix Papers.arxiv_2610_40510

variable {d n k : ℕ}

/-- Vertex counts with `k` selected vertices. -/
@[expose] def counts (n k : ℕ) : Fin 2 → ℕ := ![n - k, k]

/-- Oriented edge counts with no selected-selected edge. -/
@[expose] def edges (d n k : ℕ) : Fin 2 → Fin 2 → ℕ :=
  ![![d * (n - 2 * k), d * k], ![d * k, 0]]

lemma feasible_single (he : Even (d * n)) (hk : 2 * k ≤ n) :
    IsFeasibleProfile n d 2 (counts n k) (edges d n k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [counts, Fin.sum_univ_succ]; omega
  · intro a b
    fin_cases a <;> fin_cases b <;> rfl
  · intro a
    fin_cases a
    · simp [counts, edges, Fin.sum_univ_succ, ← Nat.mul_add]
      omega
    simp [counts, edges, Fin.sum_univ_succ]
  intro a
  fin_cases a
  · change Even (d * (n - 2 * k))
    obtain ⟨m, hm⟩ := he
    rw [Nat.mul_sub, mul_left_comm d 2 k]
    exact ⟨m - d * k, by omega⟩
  exact Even.zero

private def decode (σ : Fin n → Fin 2) (v : Fin n) : Bool := decide (σ v = 1)

private lemma decode_inj (n : ℕ) : Function.Injective (decode (n := n)) := by
  intro σ τ he
  funext v
  have h : (σ v = 1) = (τ v = 1) := by
    simpa [decode] using congrFun he v
  have h1 := iff_of_eq h
  omega

lemma single_le_marked (g : RegPairing d n) (k : ℕ) :
    #(fiber g (counts n k, edges d n k)) ≤ #(marked g k) := by
  refine card_le_card_of_injOn decode ?_ (decode_inj n).injOn
  intro σ hσ
  have hs : spinProfile σ g = (counts n k, edges d n k) := (mem_filter.mp hσ).2
  have hv : vertexSpinCount σ 1 = k := congrArg (fun p => p.1 1) hs
  have he : (spinProfile σ g).2 1 1 = 0 := congrArg (fun p => p.2 1 1) hs
  refine mem_marked.mpr ⟨?_, fun h hc => ?_⟩
  · simpa [decode, vertexSpinCount] using hv
  · have hc' : σ h.1 = 1 ∧ σ (g h).1 = 1 := by simpa [decode] using hc
    exact (Nat.ne_of_gt ((edge_positive g σ 1 1).mpr ⟨h, hc'⟩)) he

lemma single_rate (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    profileEntropicRate d (profileVertexDensity n 2 (counts n k))
      (profileEdgeDensity n d 2 (edges d n k)) = rate d (k / (n : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have h0 : profileVertexDensity n 2 (counts n k) 0 = 1 - k / (n : ℝ) := by
    change ((n - k : ℕ) : ℝ) / n = _
    rw [Nat.cast_sub (by omega : k ≤ n)]
    field_simp
  have h1 : profileVertexDensity n 2 (counts n k) 1 = (k : ℝ) / n := rfl
  have e0 : profileEdgeDensity n d 2 (edges d n k) 0 0 = 1 - 2 * (k / (n : ℝ)) := by
    change ((d * (n - 2 * k) : ℕ) : ℝ) / (d * (n : ℝ)) = _
    rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have e1 : profileEdgeDensity n d 2 (edges d n k) 0 1 = (k : ℝ) / n := by
    change ((d * k : ℕ) : ℝ) / (d * (n : ℝ)) = _
    rw [Nat.cast_mul]
    field_simp
  have e2 : profileEdgeDensity n d 2 (edges d n k) 1 0 = (k : ℝ) / n := e1
  have e3 : profileEdgeDensity n d 2 (edges d n k) 1 1 = 0 := by
    simp [profileEdgeDensity, edges]
  simp only [profileEntropicRate, Fin.sum_univ_two, h0, h1, e0, e1, e2, e3, zero_mul, rate, ent]
  ring

end Papers.arxiv_2610_40510.IndepMoment
