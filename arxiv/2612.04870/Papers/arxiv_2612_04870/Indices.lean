module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Ilic, "A sharp lower bound for
   line graphs and counterexamples to two claw-free Randic conjectures", arXiv:2612.04870 (v1),
   https://arxiv.org/abs/2612.04870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Field

/-!
# Degree-based indices: Randić, harmonic and modified Randić

For a finite simple graph `X`, Section 1 of the paper uses the three edge sums
`R(X) = ∑_{uv ∈ E(X)} 1/√(d(u)d(v))`, `H(X) = ∑_{uv ∈ E(X)} 2/(d(u)+d(v))` and
`R'(X) = ∑_{uv ∈ E(X)} 1/max{d(u),d(v)}`, and the elementary chain (1)
`R'(X) ≤ H(X) ≤ R(X) ≤ |V(X)|/2` for graphs without isolated vertices.

## Main declarations

- `degreeEdgeSum`: the edge sum `∑_{uv ∈ E(X)} w(d(u), d(v))` of a symmetric degree weight.
- `randic`, `harmonic`, `modRandic`: the indices `R`, `H`, `R'`.
- `two_mul_degreeEdgeSum`: `2 ∑_{uv ∈ E} w(d(u), d(v)) = ∑_u ∑_{v ∈ N(u)} w(d(u), d(v))`, and
  its specialisation `two_mul_randic`.
- `modRandic_le_harmonic`, `harmonic_le_randic`, `randic_le_half_card`: inequality (1).

## Source correspondence

Section 1 of `arXiv:2612.04870v1`: the displayed definitions of `R`, `H`, `R'` and
equation (1).
-/

public section

namespace Papers.arxiv_2612_04870

open Finset SimpleGraph

variable {W : Type*} [Fintype W]

/-- The edge sum `∑_{uv ∈ E(X)} w(d(u), d(v))` of a symmetric weight `w` of the endpoint
degrees. -/
@[expose] noncomputable def degreeEdgeSum (X : SimpleGraph W) [DecidableRel X.Adj] (w : ℕ → ℕ → ℝ)
    (hw : ∀ a b, w a b = w b a) : ℝ :=
  ∑ e ∈ X.edgeFinset, Sym2.lift ⟨fun u v => w (X.degree u) (X.degree v), fun _ _ => hw _ _⟩ e

/-- The Randić index `R(X) = ∑_{uv ∈ E(X)} 1/√(d(u)d(v))`. -/
@[expose] noncomputable def randic (X : SimpleGraph W) [DecidableRel X.Adj] : ℝ :=
  degreeEdgeSum X (fun a b => 1 / Real.sqrt ((a : ℝ) * b)) (fun a b => by rw [mul_comm])

/-- The harmonic index `H(X) = ∑_{uv ∈ E(X)} 2/(d(u)+d(v))`. -/
@[expose] noncomputable def harmonic (X : SimpleGraph W) [DecidableRel X.Adj] : ℝ :=
  degreeEdgeSum X (fun a b => 2 / ((a : ℝ) + b)) (fun a b => by rw [add_comm])

/-- The modified Randić index `R'(X) = ∑_{uv ∈ E(X)} 1/max{d(u),d(v)}`. -/
@[expose] noncomputable def modRandic (X : SimpleGraph W) [DecidableRel X.Adj] : ℝ :=
  degreeEdgeSum X (fun a b => 1 / max (a : ℝ) b) (fun a b => by rw [max_comm])

/-- Double counting over darts: for a symmetric `f`,
`2 ∑_{e ∈ E(X)} f(e) = ∑_u ∑_{v ∈ N(u)} f(u, v)`. -/
theorem two_mul_sum_edgeFinset_lift (X : SimpleGraph W) [DecidableRel X.Adj]
    (f : W → W → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ e ∈ X.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ u, ∑ v ∈ X.neighborFinset u, f u v := by
  classical
  have h1 : ∑ d : X.Dart, f d.fst d.snd = ∑ u, ∑ v ∈ X.neighborFinset u, f u v := by
    rw [← Finset.sum_fiberwise (s := univ) (g := fun d : X.Dart => d.fst)]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_bij (fun d _ => d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [mem_neighborFinset, ← hd]
      exact d.adj
    · intro d₁ h₁ d₂ h₂ h
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (h₁.trans h₂.symm) h)
    · intro v hv
      exact ⟨⟨(u, v), (mem_neighborFinset _ _ _).mp hv⟩, by simp, rfl⟩
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [hd]
  have h2 : ∑ d : X.Dart, f d.fst d.snd =
      ∑ e ∈ X.edgeFinset, 2 * Sym2.lift ⟨f, hf⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := X.edgeFinset)
      (g := fun d : X.Dart => d.edge) (fun d _ => by simp)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl (g := fun _ => Sym2.lift ⟨f, hf⟩ e), Finset.sum_const,
      X.dart_edge_fiber_card e (mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_ofNat]
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    rw [← hd]
    rfl
  rw [Finset.mul_sum, ← h2, h1]

/-- Double counting form of `degreeEdgeSum`. -/
theorem two_mul_degreeEdgeSum (X : SimpleGraph W) [DecidableRel X.Adj] (w : ℕ → ℕ → ℝ)
    (hw : ∀ a b, w a b = w b a) :
    2 * degreeEdgeSum X w hw =
      ∑ u, ∑ v ∈ X.neighborFinset u, w (X.degree u) (X.degree v) :=
  two_mul_sum_edgeFinset_lift X _ _

/-- Double counting form of the Randić index:
`2 R(X) = ∑_u ∑_{v ∈ N(u)} 1/√(d(u)d(v))`. -/
theorem two_mul_randic (X : SimpleGraph W) [DecidableRel X.Adj] :
    2 * randic X =
      ∑ u, ∑ v ∈ X.neighborFinset u, 1 / Real.sqrt ((X.degree u : ℝ) * X.degree v) :=
  two_mul_degreeEdgeSum X _ _

/-- Swapping the two ends in the dart double sum. -/
theorem sum_neighborFinset_swap (X : SimpleGraph W) [DecidableRel X.Adj] (f : W → W → ℝ) :
    ∑ u, ∑ v ∈ X.neighborFinset u, f u v = ∑ u, ∑ v ∈ X.neighborFinset u, f v u := by
  refine Finset.sum_comm' fun u v => ?_
  simp only [mem_univ, mem_neighborFinset, true_and, and_true]
  exact X.adj_comm u v

/-- Termwise comparison of two degree edge sums, assuming the comparison for positive degrees. -/
theorem degreeEdgeSum_le_degreeEdgeSum (X : SimpleGraph W) [DecidableRel X.Adj]
    {w w' : ℕ → ℕ → ℝ} (hw : ∀ a b, w a b = w b a) (hw' : ∀ a b, w' a b = w' b a)
    (h : ∀ a b, 0 < a → 0 < b → w a b ≤ w' a b) :
    degreeEdgeSum X w hw ≤ degreeEdgeSum X w' hw' := by
  unfold degreeEdgeSum
  refine Finset.sum_le_sum fun e he => ?_
  induction e using Sym2.ind with
  | h u v =>
    have hadj : X.Adj u v := by simpa using he
    exact h _ _ (X.degree_pos_iff_exists_adj u |>.mpr ⟨v, hadj⟩)
      (X.degree_pos_iff_exists_adj v |>.mpr ⟨u, hadj.symm⟩)

/-- `1/max{a,b} ≤ 2/(a+b)` for `a, b > 0`. -/
theorem one_div_max_le_two_div_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / max a b ≤ 2 / (a + b) := by
  rw [div_le_div_iff₀ (lt_max_of_lt_left ha) (by linarith)]
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- `2√(ab) ≤ a + b` for `a, b ≥ 0`. -/
theorem two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have hs0 := Real.sqrt_nonneg (a * b)
  nlinarith [sq_nonneg (a - b), sq_nonneg (2 * Real.sqrt (a * b) - (a + b))]

/-- `2/(a+b) ≤ 1/√(ab)` for `a, b > 0`. -/
theorem two_div_add_le_one_div_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 / (a + b) ≤ 1 / Real.sqrt (a * b) := by
  have hs : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [div_le_div_iff₀ (by linarith) hs]
  linarith [two_mul_sqrt_mul_le_add ha.le hb.le]

/-- `1/√(ab) ≤ (1/a + 1/b)/2` for `a, b > 0`. -/
theorem one_div_sqrt_le_half_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / Real.sqrt (a * b) ≤ (1 / a + 1 / b) / 2 := by
  have hs : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hsq := Real.sq_sqrt (mul_pos ha hb).le
  have h2 := two_mul_sqrt_mul_le_add ha.le hb.le
  rw [div_add_div _ _ ha.ne' hb.ne', div_div, div_le_div_iff₀ hs (by positivity)]
  nlinarith

/-- `(eq:basic)`, first inequality: `R'(X) ≤ H(X)`. -/
theorem modRandic_le_harmonic (X : SimpleGraph W) [DecidableRel X.Adj] :
    modRandic X ≤ harmonic X :=
  degreeEdgeSum_le_degreeEdgeSum X _ _ fun _ _ ha hb =>
    one_div_max_le_two_div_add (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)

/-- `(eq:basic)`, second inequality: `H(X) ≤ R(X)`. -/
theorem harmonic_le_randic (X : SimpleGraph W) [DecidableRel X.Adj] :
    harmonic X ≤ randic X :=
  degreeEdgeSum_le_degreeEdgeSum X _ _ fun _ _ ha hb =>
    two_div_add_le_one_div_sqrt (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)

/-- `(eq:basic)`, third inequality: `R(X) ≤ |V(X)|/2` for a graph without isolated vertices. -/
theorem randic_le_half_card (X : SimpleGraph W) [DecidableRel X.Adj]
    (hX : ∀ v, 0 < X.degree v) : randic X ≤ (Fintype.card W : ℝ) / 2 := by
  have key : 2 * randic X ≤ ∑ u, ∑ v ∈ X.neighborFinset u,
      ((1 / (X.degree u : ℝ)) / 2 + (1 / (X.degree v : ℝ)) / 2) := by
    rw [randic, two_mul_degreeEdgeSum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    rw [← add_div]
    exact one_div_sqrt_le_half_add (Nat.cast_pos.mpr (hX u)) (Nat.cast_pos.mpr (hX v))
  have hone : ∑ u, ∑ _v ∈ X.neighborFinset u, (1 / (X.degree u : ℝ)) = Fintype.card W := by
    have h1 : ∀ u, ∑ _v ∈ X.neighborFinset u, (1 / (X.degree u : ℝ)) = 1 := fun u => by
      rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      have : (X.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hX u).ne'
      field_simp
    rw [Finset.sum_congr rfl fun u _ => h1 u]
    simp
  have hswap := sum_neighborFinset_swap X fun u _ => 1 / (X.degree u : ℝ)
  have hsplit : ∑ u, ∑ v ∈ X.neighborFinset u,
      ((1 / (X.degree u : ℝ)) / 2 + (1 / (X.degree v : ℝ)) / 2) =
      (∑ u, ∑ v ∈ X.neighborFinset u, 1 / (X.degree u : ℝ)) / 2 +
        (∑ u, ∑ v ∈ X.neighborFinset u, 1 / (X.degree v : ℝ)) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  rw [hsplit, ← hswap, hone] at key
  linarith

/-- `(eq:basic)`: `R'(X) ≤ H(X) ≤ R(X) ≤ |V(X)|/2` for a graph without isolated vertices. -/
theorem basic_chain (X : SimpleGraph W) [DecidableRel X.Adj] (hX : ∀ v, 0 < X.degree v) :
    modRandic X ≤ harmonic X ∧ harmonic X ≤ randic X ∧
      randic X ≤ (Fintype.card W : ℝ) / 2 :=
  ⟨modRandic_le_harmonic X, harmonic_le_randic X, randic_le_half_card X hX⟩

end Papers.arxiv_2612_04870
