/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "Sharp Bounds for the Reduced
   Sigma Index of Trees", arXiv:2612.31391 (v1), https://arxiv.org/abs/2612.31391.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_31391.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identities and elementary lemmas (Section 2 of the paper)

* `sum_edges_add_eq` is Eq. (7): `∑_{uv ∈ E} [g(d(u)) + g(d(v))] = ∑_v d(v) g(d(v))`;
* `lemma_2_1` is Lemma 2.1, Eqs. (4)–(6); `eq_8` is the pointwise identity Eq. (8);
* `sigmaRed_eq_of_degree_eq`, `sigmaRed_of_isRegular` are the remark after Lemma 2.1;
* `lemma_2_2_int` and `lemma_2_2_rpow` are the two parts of Lemma 2.2 (`sum_rpow_le_pow_sum`
  is the second part for an arbitrary finite index set).

All edge sums are reduced to the double sum `∑_u ∑_{v ∈ N(u)}` over the darts of the graph via
`two_mul_sum_edges` (every edge `uv` is counted once from each end).
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Double counting over darts: twice an edge sum of a symmetric function `f` is the sum of
`f u v` over all ordered pairs of adjacent vertices. -/
theorem two_mul_sum_edges (f : V → V → ℤ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  classical
  have hA : ∑ d : G.Dart, f d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hfib : ∀ d ∈ ({d : G.Dart | d.edge = e} : Finset _),
        f d.fst d.snd = Sym2.lift ⟨f, hf⟩ e := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [← hd.2]
      rfl
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, G.dart_edge_fiber_card e
      (G.mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_ofNat]
  have hB : ∑ d : G.Dart, f d.fst d.snd = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
    rw [← Finset.sum_fiberwise (g := fun d : G.Dart => d.fst)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfib : ∑ d ∈ ({d : G.Dart | d.fst = u} : Finset _), f d.fst d.snd =
        ∑ d ∈ ({d : G.Dart | d.fst = u} : Finset _), f u d.snd :=
      Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
    rw [hfib, G.dart_fst_fiber u, Finset.sum_image fun x _ y _ h =>
      G.dartOfNeighborSet_injective u h]
    exact (Finset.sum_subtype _ (fun x => G.mem_neighborFinset u x) (fun x => f u x)).symm
  rw [← hA, hB]

/-- The double sum over darts is symmetric in the two ends. -/
theorem sum_neighbor_swap (f : V → V → ℤ) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f v u = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  refine Finset.sum_comm' fun u v => ?_
  simp only [mem_univ, mem_neighborFinset, true_and, and_true]
  exact G.adj_comm u v

/-- A double sum of a function of the first end only. -/
theorem sum_neighbor_const (g : V → ℤ) :
    ∑ u, ∑ _v ∈ G.neighborFinset u, g u = ∑ u, (G.degree u : ℤ) * g u := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- A double sum of a function of the second end only. -/
theorem sum_neighbor_const' (g : V → ℤ) :
    ∑ u, ∑ v ∈ G.neighborFinset u, g v = ∑ u, (G.degree u : ℤ) * g u := by
  exact (sum_neighbor_swap G (fun u _ => g u)).trans (sum_neighbor_const G g)

/-- The degree sum `∑_v d(v) = 2m`, in `ℤ`. -/
theorem sum_degree_int : ∑ v, (G.degree v : ℤ) = 2 * #G.edgeFinset := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Eq. (7): for every function `g` on the integers,
`∑_{uv ∈ E(G)} [g(d(u)) + g(d(v))] = ∑_v d(v) g(d(v))`. -/
theorem sum_edges_add_eq (g : ℤ → ℤ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => g (G.degree u) + g (G.degree v),
      fun _ _ => add_comm _ _⟩ e = ∑ v, (G.degree v : ℤ) * g (G.degree v) := by
  have h := two_mul_sum_edges G (fun u v => g (G.degree u) + g (G.degree v))
    (fun _ _ => add_comm _ _)
  simp only [Finset.sum_add_distrib, sum_neighbor_const G (fun u => g (G.degree u)),
    sum_neighbor_const' G (fun u => g (G.degree u))] at h
  linarith

/-- Twice `σ(G)` as a double sum. -/
theorem two_mul_sigma :
    2 * sigma G = ∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v) ^ 2 :=
  two_mul_sum_edges G _ _

/-- Twice `σ_red(G)` as a double sum. -/
theorem two_mul_sigmaRed :
    2 * sigmaRed G = ∑ u, ∑ v ∈ G.neighborFinset u,
      (((G.degree u : ℤ) - 1) ^ 2 + ((G.degree v : ℤ) - 1) ^ 2) :=
  two_mul_sum_edges G _ _

/-- Twice `M₂(G)` as a double sum. -/
theorem two_mul_zagreb₂ :
    2 * zagreb₂ G = ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℤ) * G.degree v :=
  two_mul_sum_edges G _ _

/-- Eq. (8): `(a - 1)² + (b - 1)² - (a - b)² = 2 (a - 1)(b - 1)`. -/
theorem eq_8 (a b : ℤ) : (a - 1) ^ 2 + (b - 1) ^ 2 - (a - b) ^ 2 = 2 * (a - 1) * (b - 1) := by
  ring

/-- Eq. (4) of Lemma 2.1: `σ(G) = F(G) - 2 M₂(G)`. -/
theorem sigma_eq : sigma G = forgotten G - 2 * zagreb₂ G := by
  have h1 := two_mul_sigma G
  have h2 := two_mul_zagreb₂ G
  have hc : ∑ u, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ) ^ 2 =
      ∑ u, (G.degree u : ℤ) * (G.degree u : ℤ) ^ 2 := sum_neighbor_const G _
  have hc' : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree v : ℤ) ^ 2 =
      ∑ u, (G.degree u : ℤ) * (G.degree u : ℤ) ^ 2 := sum_neighbor_const' G _
  have h3 : ∑ u, (G.degree u : ℤ) * (G.degree u : ℤ) ^ 2 = forgotten G :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v) ^ 2 =
      2 * forgotten G - 2 * (2 * zagreb₂ G) := by
    calc _ = ∑ u, (∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ) ^ 2
            + ∑ v ∈ G.neighborFinset u, (G.degree v : ℤ) ^ 2
            - 2 * ∑ v ∈ G.neighborFinset u, (G.degree u : ℤ) * G.degree v) :=
          Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc, hc', h3, ← h2]
        ring
  linarith
/-- The vertex form of `σ_red` (first equality of Eq. (5)). -/
theorem sigmaRed_eq_sum : sigmaRed G = ∑ v, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) ^ 2 := by
  have h1 := two_mul_sigmaRed G
  simp only [Finset.sum_add_distrib, sum_neighbor_const G (fun u => ((G.degree u : ℤ) - 1) ^ 2),
    sum_neighbor_const' G (fun u => ((G.degree u : ℤ) - 1) ^ 2)] at h1
  linarith

/-- Eq. (5) of Lemma 2.1: `σ_red(G) = ∑_v d(v)(d(v) - 1)² = F(G) - 2 M₁(G) + 2m`. -/
theorem sigmaRed_eq :
    sigmaRed G = ∑ v, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) ^ 2 ∧
      sigmaRed G = forgotten G - 2 * zagreb₁ G + 2 * #G.edgeFinset := by
  refine ⟨sigmaRed_eq_sum G, ?_⟩
  rw [sigmaRed_eq_sum, ← sum_degree_int, forgotten, zagreb₁, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Twice the edge sum of `(d(u) - 1)(d(v) - 1)` as a double sum. -/
theorem two_mul_sum_edges_pred :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => ((G.degree u : ℤ) - 1) * ((G.degree v : ℤ) - 1),
      fun _ _ => mul_comm _ _⟩ e =
      ∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - 1) * ((G.degree v : ℤ) - 1) :=
  two_mul_sum_edges G _ _

/-- Eq. (6) of Lemma 2.1: `σ_red(G) - σ(G) = 2 ∑_{uv ∈ E} (d(u) - 1)(d(v) - 1)
= 2 (M₂(G) - M₁(G) + m)`. -/
theorem sigmaRed_sub_sigma :
    sigmaRed G - sigma G = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v => ((G.degree u : ℤ) - 1) * ((G.degree v : ℤ) - 1), fun _ _ => mul_comm _ _⟩ e ∧
      sigmaRed G - sigma G = 2 * (zagreb₂ G - zagreb₁ G + #G.edgeFinset) := by
  have h3 := two_mul_sum_edges_pred G
  have h4 := two_mul_zagreb₂ G
  have hd := sum_degree_int G
  have hs := sigma_eq G
  obtain ⟨-, hF⟩ := sigmaRed_eq G
  have hM : ∑ u, (G.degree u : ℤ) * G.degree u = zagreb₁ G :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hc : ∑ u, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ) =
      ∑ u, (G.degree u : ℤ) * G.degree u := sum_neighbor_const G _
  have hc' : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree v : ℤ) =
      ∑ u, (G.degree u : ℤ) * G.degree u := sum_neighbor_const' G _
  have h1' : ∑ u, ∑ _v ∈ G.neighborFinset u, (1 : ℤ) = ∑ u, (G.degree u : ℤ) * 1 :=
    sum_neighbor_const G _
  have hR : ∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - 1) * ((G.degree v : ℤ) - 1) =
      2 * zagreb₂ G - 2 * zagreb₁ G + 2 * #G.edgeFinset := by
    calc _ = ∑ u, (∑ v ∈ G.neighborFinset u, (G.degree u : ℤ) * G.degree v
            - ∑ _v ∈ G.neighborFinset u, (G.degree u : ℤ)
            - ∑ v ∈ G.neighborFinset u, (G.degree v : ℤ)
            + ∑ _v ∈ G.neighborFinset u, (1 : ℤ)) :=
          Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hc, hc', h1',
          ← h4, hM]
        simp only [mul_one]
        rw [hd]
        ring
  constructor <;> linarith

/-- **Lemma 2.1.** For every graph `G` with `m` edges, `σ(G) = F(G) - 2 M₂(G)` (Eq. (4)),
`σ_red(G) = ∑_v d(v)(d(v) - 1)² = F(G) - 2 M₁(G) + 2m` (Eq. (5)) and
`σ_red(G) - σ(G) = 2 ∑_{uv ∈ E} (d(u) - 1)(d(v) - 1) = 2 (M₂(G) - M₁(G) + m)` (Eq. (6)). -/
theorem lemma_2_1 :
    sigma G = forgotten G - 2 * zagreb₂ G ∧
      (sigmaRed G = ∑ v, (G.degree v : ℤ) * ((G.degree v : ℤ) - 1) ^ 2 ∧
        sigmaRed G = forgotten G - 2 * zagreb₁ G + 2 * #G.edgeFinset) ∧
      (sigmaRed G - sigma G = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v => ((G.degree u : ℤ) - 1) * ((G.degree v : ℤ) - 1), fun _ _ => mul_comm _ _⟩ e ∧
        sigmaRed G - sigma G = 2 * (zagreb₂ G - zagreb₁ G + #G.edgeFinset)) :=
  ⟨sigma_eq G, sigmaRed_eq G, sigmaRed_sub_sigma G⟩

/-- Remark after Lemma 2.1: `σ_red` is determined by the degree sequence. If a bijection
`e : V ≃ W` preserves degrees, then `σ_red(G) = σ_red(H)`. -/
theorem sigmaRed_eq_of_degree_eq {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (e : V ≃ W) (he : ∀ v, H.degree (e v) = G.degree v) :
    sigmaRed G = sigmaRed H := by
  rw [sigmaRed_eq_sum, sigmaRed_eq_sum, ← e.sum_comp]
  simp only [he]

/-- Remark after Lemma 2.1: for an `r`-regular graph of order `n`, `σ_red = n r (r - 1)²`,
which is positive when `r ≥ 2` (and `n ≥ 1`), so `σ_red` is not a measure of irregularity. -/
theorem sigmaRed_of_isRegular {r : ℕ} (hG : G.IsRegularOfDegree r) :
    sigmaRed G = Fintype.card V * r * ((r : ℤ) - 1) ^ 2 ∧
      (2 ≤ r → Nonempty V → 0 < sigmaRed G) := by
  have h : sigmaRed G = Fintype.card V * r * ((r : ℤ) - 1) ^ 2 := by
    rw [sigmaRed_eq_sum]
    simp only [hG.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine ⟨h, fun hr hV => ?_⟩
  rw [h]
  have : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have : (0 : ℤ) < ((r : ℤ) - 1) ^ 2 := by nlinarith
  positivity

/-- Lemma 2.2, first part: for every integer `d ≥ 1`, `d(d - 1)² ≥ 2(d - 1)`, with equality if
and only if `d ∈ {1, 2}`. -/
theorem lemma_2_2_int (d : ℤ) (hd : 1 ≤ d) :
    2 * (d - 1) ≤ d * (d - 1) ^ 2 ∧ (d * (d - 1) ^ 2 = 2 * (d - 1) ↔ d = 1 ∨ d = 2) := by
  have key : d * (d - 1) ^ 2 - 2 * (d - 1) = (d - 1) * (d - 2) * (d + 1) := by ring
  refine ⟨?_, ⟨fun h => ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le hd with h | h
    · subst h; norm_num
    · have : 0 ≤ (d - 1) * (d - 2) * (d + 1) := by
        apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  · have h0 : (d - 1) * (d - 2) * (d + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · left; linarith
      · right; linarith
    · linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Lemma 2.2, second part, for a finite family indexed by a `Finset`: for nonnegative reals
`e_i` with sum `s > 0` and real `p > 1`, `∑ e_i^p ≤ s^p`, with equality if and only if exactly
one `e_i` is nonzero. -/
theorem sum_rpow_le_pow_sum {ι : Type*} (S : Finset ι) (e : ι → ℝ) (he : ∀ i ∈ S, 0 ≤ e i)
    (hs : 0 < ∑ i ∈ S, e i) {p : ℝ} (hp : 1 < p) :
    ∑ i ∈ S, e i ^ p ≤ (∑ i ∈ S, e i) ^ p ∧
      (∑ i ∈ S, e i ^ p = (∑ i ∈ S, e i) ^ p ↔ ∃! i, i ∈ S ∧ e i ≠ 0) := by
  classical
  set s := ∑ i ∈ S, e i with hs_def
  have hle : ∀ i ∈ S, e i ≤ s := fun i hi => Finset.single_le_sum he hi
  have hsplit : ∀ x : ℝ, 0 ≤ x → x ^ p = x * x ^ (p - 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · subst h
      rw [Real.zero_rpow (by linarith), zero_mul]
    · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
  have hterm : ∀ i ∈ S, e i ^ p ≤ e i * s ^ (p - 1) := by
    intro i hi
    rw [hsplit _ (he i hi)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (he i hi) (hle i hi) (by linarith)) (he i hi)
  have hsum : ∑ i ∈ S, e i * s ^ (p - 1) = s ^ p := by
    rw [← Finset.sum_mul, hsplit _ hs.le]
  have hineq : ∑ i ∈ S, e i ^ p ≤ s ^ p := hsum ▸ Finset.sum_le_sum hterm
  refine ⟨hineq, ⟨fun heq => ?_, fun ⟨j, ⟨hjS, hj0⟩, huniq⟩ => ?_⟩⟩
  · -- equality forces every nonzero `e_i` to be equal to `s`
    rw [← hsum, Finset.sum_eq_sum_iff_of_le hterm] at heq
    have hval : ∀ i ∈ S, e i ≠ 0 → e i = s := by
      intro i hi hne
      have h1 := heq i hi
      rw [hsplit _ (he i hi)] at h1
      have h2 : e i ^ (p - 1) = s ^ (p - 1) :=
        mul_left_cancel₀ hne h1
      have hpos : 0 < e i := lt_of_le_of_ne (he i hi) (Ne.symm hne)
      by_contra hlt
      have hlt' : e i < s := lt_of_le_of_ne (hle i hi) hlt
      have := Real.rpow_lt_rpow hpos.le hlt' (by linarith : 0 < p - 1)
      linarith
    obtain ⟨j, hjS, hj⟩ : ∃ j ∈ S, e j ≠ 0 := by
      by_contra hcon
      have : s = 0 := Finset.sum_eq_zero fun i hi => by
        by_contra h
        exact hcon ⟨i, hi, h⟩
      linarith
    refine ⟨j, ⟨hjS, hj⟩, fun i ⟨hiS, hi⟩ => ?_⟩
    by_contra hij
    have hpair : e i + e j ≤ s := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hiS
            · rw [Finset.mem_singleton.mp hx]; exact hjS)
        (fun x hx _ => he x hx)
    rw [hval i hiS hi, hval j hjS hj] at hpair
    linarith
  · have hz : ∀ i ∈ S, i ≠ j → e i = 0 := by
      intro i hi hij
      by_contra h
      exact hij (huniq i ⟨hi, h⟩)
    have hsj : s = e j := by
      rw [hs_def, Finset.sum_eq_single_of_mem j hjS hz]
    rw [hsj, Finset.sum_eq_single_of_mem j hjS]
    intro i hi hij
    rw [hz i hi hij, Real.zero_rpow (by linarith)]

/-- Lemma 2.2, second part, as stated: for nonnegative reals `e₁, …, e_k` with sum `s > 0` and
every real `p > 1`, `∑_{i=1}^k e_i^p ≤ s^p`, with equality if and only if exactly one of the
numbers `e_i` is nonzero. -/
theorem lemma_2_2_rpow {k : ℕ} (e : Fin k → ℝ) (he : ∀ i, 0 ≤ e i) (hs : 0 < ∑ i, e i)
    {p : ℝ} (hp : 1 < p) :
    ∑ i, e i ^ p ≤ (∑ i, e i) ^ p ∧ (∑ i, e i ^ p = (∑ i, e i) ^ p ↔ ∃! i, e i ≠ 0) := by
  obtain ⟨h1, h2⟩ := sum_rpow_le_pow_sum Finset.univ e (fun i _ => he i) hs hp
  refine ⟨h1, h2.trans ?_⟩
  simp only [Finset.mem_univ, true_and]

end Papers.arxiv_2612_31391
