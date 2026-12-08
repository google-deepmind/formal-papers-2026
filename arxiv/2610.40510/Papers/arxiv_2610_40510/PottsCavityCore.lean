module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.VariationalBridges

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Potts Bethe-State Cavity Core (Definitions, `[CP19]` Hypothesis, and Step 1)

Core foundations for **Lemma 4.12** (`lem:potts-pointwise-rs-free-energy`) and **Appendix A.3**
(`subsec:app-potts-rs`) of Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the
Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2). The companion file `PottsCavity.lean`
completes Steps 2–3 and the final theorem `potts_pointwise_rs_free_energy`:

1. **Potts edge-kernel uniqueness, compact stability, and color symmetry**: proves unconditionally
   that `(U_q, U_q)` is the unique pair `(x, y) ∈ Δ_q × Δ_q` whose Potts edge-marginal kernel
   `R_{x,y}` has two uniform marginals, establishes its compact `L¹` stability bound, and proves
   color symmetry `μ_{G,v} = U_q` of the Potts Gibbs single-site marginals.
2. **Coja-Oghlan–Perkins (2019) Bethe-state decomposition**: defines `PottsBetheStateDecomp`,
   cavity boundary sets, overlap events, reweighted state weights `z_{G,h}`, the Bethe free-energy
   functional `ℬ_CP(G)`, and the explicit named literature hypothesis `CojaOghlanPerkins2019Hyp`
   (Coja-Oghlan & Perkins 2019, Theorems 2.5–2.6 & 7.4–7.5).
3. **Step 1 of Lemma 4.12 (`step1_potts_directed_edge_message_avg`)**: proves state-weighted
   directed-edge cavity message convergence to `U_q` (Eq. 29 / Appendix A.3).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Potts Edge Kernel Pair, Uniqueness, Compact Stability, and Color Symmetry -/

section PottsEdgeKernel

/-- Potts edge-marginal kernel `R_{x,y}(s, t) ∝ β^{1_{s=t}} x_s y_t` on `Fin q × Fin q`
(Appendix A.3). -/
@[expose] noncomputable def pottsEdgeKernelPair {q : ℕ} (β : ℝ) (x y : Simplex (Fin q))
    (p : Fin q × Fin q) : ℝ :=
  ((if p.1 = p.2 then β else 1) * x.1 p.1 * y.1 p.2) /
    ∑ s : Fin q, ∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t

private lemma simplex_le_one {q : ℕ} (x : Simplex (Fin q)) (s : Fin q) : x.1 s ≤ 1 :=
  (Finset.single_le_sum (fun a _ => x.2.1 a) (Finset.mem_univ s)).trans_eq x.2.2

private lemma pottsEdgeNorm_eq {q : ℕ} (β : ℝ) (x y : Simplex (Fin q)) :
    (∑ s : Fin q, ∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) =
      1 - (1 - β) * ∑ s : Fin q, x.1 s * y.1 s := by
  have hrow : ∀ s : Fin q, (∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) =
      x.1 s * (1 - (1 - β) * y.1 s) := fun s => by
    have hsplit : (∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) =
        (∑ t : Fin q, x.1 s * y.1 t) - ∑ t : Fin q, if t = s then (1 - β) * x.1 s * y.1 t else 0 :=
      by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by
          by_cases h : s = t <;> [ (simp only [h, ↓reduceIte]; ring); simp [h, eq_comm] ]
    rw [hsplit, ← Finset.mul_sum, y.2.2, Finset.sum_ite_eq' Finset.univ s]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [hrow, mul_sub, mul_one, Finset.sum_sub_distrib, x.2.2]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private lemma pottsEdgeNorm_bounds {q : ℕ} {β : ℝ} (hβ1 : β ≤ 1)
    (x y : Simplex (Fin q)) :
    β ≤ (∑ s : Fin q, ∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) ∧
      (∑ s : Fin q, ∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) ≤ 1 := by
  rw [pottsEdgeNorm_eq]
  have hnn : 0 ≤ ∑ s : Fin q, x.1 s * y.1 s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (x.2.1 s) (y.2.1 s)
  have hle1 : ∑ s : Fin q, x.1 s * y.1 s ≤ 1 :=
    (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (x.2.1 s) (simplex_le_one y s)).trans_eq
      x.2.2
  constructor <;> nlinarith

private lemma pottsEdgeKernelPair_fst_marginal {q : ℕ} (β : ℝ) (x y : Simplex (Fin q)) (s : Fin q) :
    (∑ t : Fin q, pottsEdgeKernelPair β x y (s, t)) =
      x.1 s * (1 - (1 - β) * y.1 s) /
        ∑ i : Fin q, ∑ j : Fin q, (if i = j then β else 1) * x.1 i * y.1 j := by
  simp only [pottsEdgeKernelPair, ← Finset.sum_div]
  congr 1
  have hsplit : (∑ t : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) =
      (∑ t : Fin q, x.1 s * y.1 t) - ∑ t : Fin q, if t = s then (1 - β) * x.1 s * y.1 t else 0 :=
    by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        by_cases h : s = t <;> [ (simp only [h, ↓reduceIte]; ring); simp [h, eq_comm] ]
  rw [hsplit, ← Finset.mul_sum, y.2.2, Finset.sum_ite_eq' Finset.univ s]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma pottsEdgeKernelPair_snd_marginal {q : ℕ} (β : ℝ) (x y : Simplex (Fin q)) (t : Fin q) :
    (∑ s : Fin q, pottsEdgeKernelPair β x y (s, t)) =
      y.1 t * (1 - (1 - β) * x.1 t) /
        ∑ i : Fin q, ∑ j : Fin q, (if i = j then β else 1) * x.1 i * y.1 j := by
  simp only [pottsEdgeKernelPair, ← Finset.sum_div]
  congr 1
  have hsplit : (∑ s : Fin q, (if s = t then β else 1) * x.1 s * y.1 t) =
      (∑ s : Fin q, x.1 s * y.1 t) - ∑ s : Fin q, if s = t then (1 - β) * x.1 s * y.1 t else 0 :=
    by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        by_cases h : s = t <;> [ (simp only [h, ↓reduceIte]; ring); simp [h] ]
  rw [hsplit, ← Finset.sum_mul, x.2.2, Finset.sum_ite_eq' Finset.univ t]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- **Uniqueness of uniform edge-marginal pairs (Appendix A.3, Step 1)**: for `q ≥ 2` and
`β ∈ (0, 1)`, `(U_q, U_q)` is the unique pair `(x, y) ∈ Δ_q × Δ_q` for which `R_{x,y}` has two
uniform marginals. -/
theorem pottsEdgeKernelPair_uniform_marginals_unique {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {x y : Simplex (Fin q)}
    (hm1 : ∀ s : Fin q, ∑ t : Fin q, pottsEdgeKernelPair β x y (s, t) = 1 / (q : ℝ))
    (hm2 : ∀ t : Fin q, ∑ s : Fin q, pottsEdgeKernelPair β x y (s, t) = 1 / (q : ℝ)) :
    (∀ s : Fin q, x.1 s = 1 / (q : ℝ)) ∧ (∀ t : Fin q, y.1 t = 1 / (q : ℝ)) := by
  set Z : ℝ := ∑ i : Fin q, ∑ j : Fin q, (if i = j then β else 1) * x.1 i * y.1 j
  have hZ : 0 < Z := lt_of_lt_of_le hβ0 (pottsEdgeNorm_bounds hβ1.le x y).1
  have h1 : ∀ i : Fin q, x.1 i * (1 - (1 - β) * y.1 i) = Z / (q : ℝ) := fun i => by
    have hi := hm1 i
    rw [pottsEdgeKernelPair_fst_marginal] at hi
    exact (div_eq_iff hZ.ne').mp hi |>.trans (by ring)
  have h2 : ∀ i : Fin q, y.1 i * (1 - (1 - β) * x.1 i) = Z / (q : ℝ) := fun i => by
    have hi := hm2 i
    rw [pottsEdgeKernelPair_snd_marginal] at hi
    exact (div_eq_iff hZ.ne').mp hi |>.trans (by ring)
  have hxy : ∀ i : Fin q, x.1 i = y.1 i := fun i => by
    have heq : x.1 i * (1 - (1 - β) * y.1 i) = y.1 i * (1 - (1 - β) * x.1 i) :=
      (h1 i).trans (h2 i).symm
    linarith
  have hconst : ∀ i j : Fin q, x.1 i = x.1 j := fun i j => by
    by_cases hij : i = j
    · rw [hij]
    · have hsum_ij : x.1 i + x.1 j ≤ 1 := by
        have hsub : ({i, j} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => x.2.1 k)
        rw [Finset.sum_pair hij, x.2.2] at hle
        exact hle
      have hpos : 0 < 1 - (1 - β) * (x.1 i + x.1 j) := by nlinarith
      have hprod : (x.1 i - x.1 j) * (1 - (1 - β) * (x.1 i + x.1 j)) = 0 := by
        have hi := h1 i; have hj := h1 j; rw [← hxy i] at hi; rw [← hxy j] at hj; nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : ∀ s : Fin q, x.1 s = 1 / (q : ℝ) := fun s => by
    have hsum : (q : ℝ) * x.1 s = 1 := by
      calc (q : ℝ) * x.1 s = ∑ j : Fin q, x.1 s := by simp
        _ = ∑ j : Fin q, x.1 j := Finset.sum_congr rfl fun j _ => hconst s j
        _ = 1 := x.2.2
    field_simp [hq0]; linarith
  exact ⟨hx, fun t => (hxy t).symm.trans (hx t)⟩

private lemma isCompact_simplex_set (q : ℕ) :
    IsCompact {μ : Fin q → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a : Fin q, μ a = 1} := by
  have hclosed : IsClosed {μ : Fin q → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a : Fin q, μ a = 1} := by
    rw [show {μ : Fin q → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a : Fin q, μ a = 1} =
        (⋂ a : Fin q, {μ : Fin q → ℝ | 0 ≤ μ a}) ∩ {μ : Fin q → ℝ | ∑ a : Fin q, μ a = 1} by
      ext μ; simp]
    refine (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  have hsub : {μ : Fin q → ℝ | (∀ a, 0 ≤ μ a) ∧ ∑ a : Fin q, μ a = 1} ⊆
      Set.pi Set.univ fun _ : Fin q => Set.Icc (0 : ℝ) 1 := fun μ ⟨hnn, hsum⟩ a _ =>
    ⟨hnn a, (Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)).trans_eq hsum⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private instance compactSpace_simplex (q : ℕ) : CompactSpace (Simplex (Fin q)) :=
  isCompact_iff_compactSpace.mp (isCompact_simplex_set q)

/-- **Compact `L¹` stability of `R_{x,y}` (Appendix A.3, Step 1)**: for `q ≥ 2`, `β ∈ (0, 1)`,
and every `ε > 0`, there exists `C > 0` such that for all `x, y ∈ Δ_q`,
`‖x - U_q‖₁ + ‖y - U_q‖₁ ≤ ε + C · (d_TV(R₁, U_q) + d_TV(R₂, U_q))`. -/
theorem pottsEdgeKernelPair_stability {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x y : Simplex (Fin q),
      (∑ s : Fin q, |x.1 s - 1 / (q : ℝ)|) + (∑ t : Fin q, |y.1 t - 1 / (q : ℝ)|) ≤
        ε + C * (tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β x y (s, t))
            (fun _ => 1 / (q : ℝ)) +
          tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β x y (s, t))
            (fun _ => 1 / (q : ℝ))) := by
  let f : Simplex (Fin q) × Simplex (Fin q) → ℝ := fun p =>
    (∑ s : Fin q, |p.1.1 s - 1 / (q : ℝ)|) + (∑ t : Fin q, |p.2.1 t - 1 / (q : ℝ)|)
  let g : Simplex (Fin q) × Simplex (Fin q) → ℝ := fun p =>
    tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β p.1 p.2 (s, t)) (fun _ => 1 / (q : ℝ)) +
      tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β p.1 p.2 (s, t)) (fun _ => 1 / (q : ℝ))
  have hg_nn : ∀ p, 0 ≤ g p := fun p =>
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hf_le4 : ∀ p, f p ≤ 4 := fun p => by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ∀ z : Simplex (Fin q), ∑ s : Fin q, |z.1 s - 1 / (q : ℝ)| ≤ 2 := fun z => by
      calc ∑ s : Fin q, |z.1 s - 1 / (q : ℝ)|
          ≤ ∑ s : Fin q, (z.1 s + 1 / (q : ℝ)) := Finset.sum_le_sum fun s _ =>
            (abs_sub _ _).trans (by rw [abs_of_nonneg (z.2.1 s), abs_of_nonneg (by positivity)])
        _ = (∑ s : Fin q, z.1 s) + ∑ _s : Fin q, (1 / (q : ℝ)) := Finset.sum_add_distrib
        _ = 1 + (q : ℝ) * (1 / (q : ℝ)) := by simp [z.2.2]
        _ = 2 := by field_simp [hq0]; ring
    linarith [h1 p.1, h1 p.2]
  have hf_cont : Continuous f :=
    (continuous_finsetSum _ fun s _ =>
      (((continuous_apply s).comp continuous_subtype_val).comp continuous_fst).sub
        continuous_const |>.abs).add
    (continuous_finsetSum _ fun t _ =>
      (((continuous_apply t).comp continuous_subtype_val).comp continuous_snd).sub
        continuous_const |>.abs)
  have hden_cont : Continuous (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      ∑ i : Fin q, ∑ j : Fin q, (if i = j then β else 1) * p.1.1 i * p.2.1 j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (((continuous_apply i).comp continuous_subtype_val).comp
        continuous_fst)).mul (((continuous_apply j).comp continuous_subtype_val).comp
          continuous_snd)
  have hden_ne : ∀ p : Simplex (Fin q) × Simplex (Fin q),
      (∑ i : Fin q, ∑ j : Fin q, (if i = j then β else 1) * p.1.1 i * p.2.1 j) ≠ 0 := fun p =>
    (lt_of_lt_of_le hβ0 (pottsEdgeNorm_bounds hβ1.le p.1 p.2).1).ne'
  have hg_cont : Continuous g := by
    have hR : ∀ s t : Fin q, Continuous (fun p : Simplex (Fin q) × Simplex (Fin q) =>
        pottsEdgeKernelPair β p.1 p.2 (s, t)) := fun s t =>
      ((continuous_const.mul (((continuous_apply s).comp continuous_subtype_val).comp
        continuous_fst)).mul (((continuous_apply t).comp continuous_subtype_val).comp
          continuous_snd)).div hden_cont hden_ne
    refine (continuous_const.mul (continuous_finsetSum _ fun s _ =>
        ((continuous_finsetSum _ fun t _ => hR s t).sub continuous_const).abs)).add
      (continuous_const.mul (continuous_finsetSum _ fun t _ =>
        ((continuous_finsetSum _ fun s _ => hR s t).sub continuous_const).abs))
  have hδ : ∃ δ > 0, ∀ p, g p < δ → f p < ε := by
    let K : Set (Simplex (Fin q) × Simplex (Fin q)) := {p | ε ≤ f p}
    by_cases hK : K.Nonempty
    · have hK_comp : IsCompact K := (isClosed_le continuous_const hf_cont).isCompact
      obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_comp.exists_isMinOn hK hg_cont.continuousOn
      have hgp₀_pos : 0 < g p₀ := by
        refine lt_of_le_of_ne (hg_nn p₀) (fun h0 => ?_)
        have ht1 : tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β p₀.1 p₀.2 (s, t))
            (fun _ => 1 / (q : ℝ)) = 0 := by
          have ha : 0 ≤ tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β p₀.1 p₀.2 (s, t))
              (fun _ => 1 / (q : ℝ)) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have hb : 0 ≤ tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β p₀.1 p₀.2 (s, t))
              (fun _ => 1 / (q : ℝ)) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          dsimp only [g] at h0; linarith
        have ht2 : tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β p₀.1 p₀.2 (s, t))
            (fun _ => 1 / (q : ℝ)) = 0 := by dsimp only [g] at h0; linarith
        have hm1 : ∀ s : Fin q, ∑ t : Fin q, pottsEdgeKernelPair β p₀.1 p₀.2 (s, t) = 1 / (q : ℝ) :=
          fun s => by
            simp only [tvDist, mul_eq_zero, div_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero,
              or_self, false_or] at ht1
            exact sub_eq_zero.mp (abs_eq_zero.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp ht1 s
                (Finset.mem_univ s)))
        have hm2 : ∀ t : Fin q, ∑ s : Fin q, pottsEdgeKernelPair β p₀.1 p₀.2 (s, t) = 1 / (q : ℝ) :=
          fun t => by
            simp only [tvDist, mul_eq_zero, div_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero,
              or_self, false_or] at ht2
            exact sub_eq_zero.mp (abs_eq_zero.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp ht2 t
                (Finset.mem_univ t)))
        obtain ⟨hx, hy⟩ := pottsEdgeKernelPair_uniform_marginals_unique hq hβ0 hβ1 hm1 hm2
        have hf0 : f p₀ = 0 := by simp [f, hx, hy]
        have : ε ≤ f p₀ := hp₀K
        linarith
      exact ⟨g p₀, hgp₀_pos, fun p hlt => by
        by_contra hge; push Not at hge; exact not_lt_of_ge (hp₀_min hge) hlt⟩
    · refine ⟨1, one_pos, fun p _ => ?_⟩
      by_contra hge; push Not at hge; exact hK ⟨p, hge⟩
  obtain ⟨δ, hδ_pos, hδ_imp⟩ := hδ
  refine ⟨4 / δ, by positivity, fun x y => ?_⟩
  by_cases hlt : g (x, y) < δ
  · linarith [hδ_imp (x, y) hlt, mul_nonneg (show 0 ≤ 4 / δ by positivity) (hg_nn (x, y))]
  · push Not at hlt
    have h4 : (4 : ℝ) ≤ (4 / δ) * g (x, y) := by
      have : (4 / δ) * δ = 4 := div_mul_cancel₀ 4 hδ_pos.ne'
      nlinarith [mul_le_mul_of_nonneg_left hlt (show 0 ≤ 4 / δ by positivity)]
    linarith [hf_le4 (x, y)]

/-- Every Potts canonical configuration weight at real `β ≥ 0` has nonnegative real part. -/
theorem normConfigWeight_potts_re_nonneg {V : Type*} [Fintype V]
    (d : ℕ) {q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph V) {β : ℝ} (hβ : 0 ≤ β) (σ : V → Fin q) :
    0 ≤ (normConfigWeight (pottsKernel d q) G (β : ℂ) σ).re := by
  classical
  have hden_nn : 0 ≤ (q : ℝ) - 1 + β := by
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  rcases hden_nn.eq_or_lt with hden0 | hden_pos
  · have hq1 : q = 1 := by
      have hqle : q ≤ 1 := by exact_mod_cast (show (q : ℝ) ≤ 1 by linarith)
      omega
    have hβ0 : β = 0 := by subst hq1; simp at hden0; linarith
    subst hq1; subst hβ0
    have hπ0 : ∀ a : Fin 1, (pottsKernel d 1).π (0 : ℂ) a = 0 := fun a => by
      simp [BetheKernel.π, pottsKernel]
    simp only [normConfigWeight, Complex.ofReal_zero, hπ0]
    by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      rw [Finset.prod_eq_zero (Finset.mem_univ v) rfl, zero_mul, Complex.zero_re]
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have hedge : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        induction e using Sym2.ind with | _ u _ => exact IsEmpty.false u
      simp [hedge]
  · have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hπ : ∀ v : V, (pottsKernel d q).π (β : ℂ) (σ v) = ((1 / (q : ℝ) : ℝ) : ℂ) := fun v => by
      rw [pottsKernel_π d hq hdenC (σ v)]; push_cast; rfl
    have hM : ∀ u v : V, (pottsKernel d q).M (β : ℂ) (σ u) (σ v) =
        (((q : ℝ) * (if σ u = σ v then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) := fun u v => by
      rw [pottsKernel_M d hq hdenC (σ u) (σ v)]
      split_ifs <;> push_cast <;> rfl
    let wE : V → V → ℝ := fun u v => (q : ℝ) * (if σ u = σ v then β else 1) / ((q : ℝ) - 1 + β)
    have hwE_symm : ∀ u v, wE u v = wE v u := fun u v => by
      simp only [wE]; by_cases h : σ u = σ v <;> simp [h, eq_comm]
    have hprod_eq : normConfigWeight (pottsKernel d q) G (β : ℂ) σ =
        (((∏ _v : V, (1 / (q : ℝ))) *
          ∏ e ∈ G.edgeFinset, Sym2.lift ⟨wE, hwE_symm⟩ e : ℝ) : ℂ) := by
      simp only [normConfigWeight, Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1
      · exact Finset.prod_congr rfl fun v _ => hπ v
      · refine Finset.prod_congr rfl fun e _ => ?_
        induction e using Sym2.ind with | _ u v => exact hM u v
    rw [hprod_eq, Complex.ofReal_re]
    refine mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun e _ => ?_)
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, wE]
      split_ifs <;> positivity

/-- Color-permutation invariance of Potts canonical configuration weights. -/
theorem normConfigWeight_potts_comp_perm {V : Type*} [Fintype V]
    (d q : ℕ) (G : SimpleGraph V) (z : ℂ) (π : Equiv.Perm (Fin q)) (σ : V → Fin q) :
    normConfigWeight (pottsKernel d q) G z (π ∘ σ) = normConfigWeight (pottsKernel d q) G z σ := by
  classical
  have hP : ∀ a b : Fin q, (pottsKernel d q).P z (π a) (π b) = (pottsKernel d q).P z a b :=
    fun a b => by simp only [pottsKernel, π.injective.eq_iff]
  have hπ : ∀ a : Fin q, (pottsKernel d q).π z (π a) = (pottsKernel d q).π z a := fun a => by
    simp only [BetheKernel.π]
    exact (Equiv.sum_comp π (fun c => (pottsKernel d q).P z (π a) c)).symm.trans
      (Finset.sum_congr rfl fun c _ => hP a c)
  have hM : ∀ a b : Fin q, (pottsKernel d q).M z (π a) (π b) = (pottsKernel d q).M z a b :=
    fun a b => by simp only [BetheKernel.M, hP, hπ]
  simp only [normConfigWeight]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => hπ (σ v)
  · refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with | _ u v => exact hM (σ u) (σ v)

/-- Color-permutation invariance of the Potts Gibbs distribution `gibbsProb`. -/
theorem gibbsProb_potts_comp_perm {V : Type*} [Fintype V] [DecidableEq V]
    (d q : ℕ) (G : SimpleGraph V) (β : ℝ) (π : Equiv.Perm (Fin q)) (σ : V → Fin q) :
    gibbsProb (pottsKernel d q) G β (π ∘ σ) = gibbsProb (pottsKernel d q) G β σ := by
  simp only [gibbsProb, normConfigWeight_potts_comp_perm]

/-- **Potts color symmetry (Appendix A.3, Step 1)**: every single-vertex Gibbs marginal of the
Potts model on any finite graph `G` is the uniform distribution `U_q`. -/
theorem marginal1_gibbsProb_potts {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) {q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph V) (β : ℝ) (v : V) (a : Fin q) :
    marginal1 (gibbsProb (pottsKernel d q) G β) v a = 1 / (q : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hconst : ∀ b : Fin q,
      marginal1 (gibbsProb (pottsKernel d q) G β) v b =
        marginal1 (gibbsProb (pottsKernel d q) G β) v a := fun b => by
    let π : Equiv.Perm (Fin q) := Equiv.swap b a
    refine Finset.sum_nbij (fun σ : V → Fin q => π ∘ σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [π, hσ]
    · intro σ₁ _ σ₂ _ h
      funext x
      exact π.injective (congrFun h x)
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨π ∘ τ, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        simp [π, hτ]
      · funext x; simp [π]
    · intro σ _
      exact (gibbsProb_potts_comp_perm d q G β π σ).symm
  have hsum : ∑ b : Fin q, marginal1 (gibbsProb (pottsKernel d q) G β) v b = 1 := by
    simp only [marginal1]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Fin q => σ v) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), sum_gibbsProb]
  have hmul : (q : ℝ) * marginal1 (gibbsProb (pottsKernel d q) G β) v a = 1 := by
    calc (q : ℝ) * marginal1 (gibbsProb (pottsKernel d q) G β) v a
        = ∑ _b : Fin q, marginal1 (gibbsProb (pottsKernel d q) G β) v a := by simp
      _ = ∑ b : Fin q, marginal1 (gibbsProb (pottsKernel d q) G β) v b :=
          Finset.sum_congr rfl fun b _ => (hconst b).symm
      _ = 1 := hsum
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hq0]; linarith

end PottsEdgeKernel

/-! ### 2. Bethe-State Decomposition, Cavity Construction, and `[CP19]` Hypothesis -/

section CojaOghlanPerkins

/-- Conditional two-vertex marginal `ν_{u,v}(a, b | E)` given an event `E : Finset (V → Ω)`
(falling back to `ν_{u,v}(a, b)` when `ν(E) = 0`). -/
@[expose] noncomputable def condMarginal2 {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) (E : Finset (V → Ω)) (u v : V) (p : Ω × Ω) : ℝ :=
  if (∑ σ ∈ E, ν σ) = 0 then marginal2 ν u v p.1 p.2
  else (∑ σ ∈ E.filter (fun σ : V → Ω => σ u = p.1 ∧ σ v = p.2), ν σ) / (∑ σ ∈ E, ν σ)

/-- Directed edges `(u, v)` of a simple graph `G` on `Fin n`. -/
@[expose] noncomputable def dirEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := open scoped Classical in
  Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2

/-- Neighborhood `N_G(v)` of a vertex `v` in `G` as a `Finset`. -/
@[expose] noncomputable def adjFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := open scoped Classical in
  Finset.univ.filter fun w : Fin n => G.Adj v w

/-- Bethe-state decomposition of `[q]^n` with at most `L` non-exceptional states `S₁, …, S_ℓ`
(`ℓ ≤ L`), exceptional class `S₀`, and conditional directed-edge cavity messages
`μ_{G, u → v}(· | S_h) ∈ Δ_q` (Coja-Oghlan–Perkins 2019, Theorems 2.5 and 7.4). -/
structure PottsBetheStateDecomp (q n L : ℕ) where
  /-- Number `ℓ ≤ L` of non-exceptional Bethe states. -/
  numStates : ℕ
  /-- Upper bound `ℓ ≤ L` on the number of Bethe states. -/
  numStates_le : numStates ≤ L
  /-- Partition assignment: `0` is the exceptional class `S₀`, `h.succ` is Bethe state `S_h`. -/
  stateOf : (Fin n → Fin q) → Fin (numStates + 1)
  /-- Conditional cavity messages `μ_{G, u → v}(· | S_h) ∈ Δ_q` on directed pairs `(u, v)`. -/
  cavityMsg : Fin numStates → Fin n → Fin n → Simplex (Fin q)

/-- Configuration subset `S_j = {σ | stateOf σ = j}` for class index `j`. -/
@[expose] def PottsBetheStateDecomp.stateEvent {q n L : ℕ} (D : PottsBetheStateDecomp q n L)
    (j : Fin (D.numStates + 1)) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun σ => D.stateOf σ = j

/-- Measure `μ(S_j)` of class `j` under a spin distribution `μ`. -/
@[expose] def PottsBetheStateDecomp.stateMass {q n L : ℕ} (D : PottsBetheStateDecomp q n L)
    (μ : (Fin n → Fin q) → ℝ) (j : Fin (D.numStates + 1)) : ℝ :=
  ∑ σ ∈ D.stateEvent j, μ σ

/-- Deleted vertex set `{u₁, …, u_x}` in the cavity construction. -/
@[expose] def delVerts {x n : ℕ} (u : Fin x → Fin n) : Finset (Fin n) := Finset.univ.image u

/-- Deleted undirected edge set `{v₁ w₁, …, v_y w_y}` in the cavity construction. -/
@[expose] def delEdges {y n : ℕ} (e : Fin y → Fin n × Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun j => s((e j).1, (e j).2)

/-- `G`-neighbors of `v` removed by deleting vertices `u` and edges `e`. -/
@[expose] noncomputable def missingNeighbors {x y n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) (v : Fin n) : Finset (Fin n) :=
  open scoped Classical in
  Finset.univ.filter fun w : Fin n => G.Adj v w ∧ (w ∈ delVerts u ∨ s(v, w) ∈ delEdges e)

/-- Cavity boundary set `𝒞(G)`: surviving vertices with at least one missing `G`-neighbor. -/
@[expose] noncomputable def cavitySet {x y n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) : Finset (Fin n) := open scoped Classical in
  Finset.univ.filter fun v : Fin n => v ∉ delVerts u ∧ (missingNeighbors G u e v).Nonempty

/-- Chosen missing `G`-neighbor `c'` of `c` (the unique one whenever `#(missingNeighbors) = 1`). -/
@[expose] noncomputable def missingNeighbor {x y n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) (v : Fin n) : Fin n :=
  open scoped Classical in
  if h : (missingNeighbors G u e v).Nonempty then h.choose else v

/-- Predicate asserting graph distance at most `2` between `a` and `b` in `G`. -/
@[expose] def GraphDistLe2 {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) : Prop :=
  a = b ∨ G.Adj a b ∨ ∃ z : Fin n, G.Adj a z ∧ G.Adj z b

/-- Distance-`2` overlap event `𝒪_{x,y}`: two deleted objects with distinct draw indices have
graph distance at most `2` in `G` (Appendix A.3, Step 2). -/
@[expose] def HasOverlap {x y n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) : Prop :=
  (∃ i₁ i₂ : Fin x, i₁ ≠ i₂ ∧ GraphDistLe2 G (u i₁) (u i₂)) ∨
  (∃ i : Fin x, ∃ j : Fin y, GraphDistLe2 G (u i) (e j).1 ∨ GraphDistLe2 G (u i) (e j).2) ∨
  (∃ j₁ j₂ : Fin y, j₁ ≠ j₂ ∧
    (GraphDistLe2 G (e j₁).1 (e j₂).1 ∨ GraphDistLe2 G (e j₁).1 (e j₂).2 ∨
      GraphDistLe2 G (e j₁).2 (e j₂).1 ∨ GraphDistLe2 G (e j₁).2 (e j₂).2))

/-- Unnormalized Potts BP vertex factor `∑_σ ∏_{i=1}^d (1 - (1 - β) m_i(σ))`. -/
@[expose] def pottsCPVertexFactor {q d : ℕ} (β : ℝ) (m : Fin d → Simplex (Fin q)) : ℝ :=
  ∑ σ : Fin q, ∏ i : Fin d, (1 - (1 - β) * (m i).1 σ)

/-- Unnormalized Potts BP vertex factor over a neighborhood `Finset` `S`. -/
@[expose] def pottsCPVertexFactorSet {V : Type*} {q : ℕ} (β : ℝ) (S : Finset V)
    (m : V → Simplex (Fin q)) : ℝ :=
  ∑ σ : Fin q, ∏ v ∈ S, (1 - (1 - β) * (m v).1 σ)

/-- Unnormalized Potts BP edge factor `1 - (1 - β) ∑_σ x(σ) y(σ)`. -/
@[expose] def pottsCPEdgeFactor {q : ℕ} (β : ℝ) (x y : Simplex (Fin q)) : ℝ :=
  1 - (1 - β) * ∑ σ : Fin q, x.1 σ * y.1 σ

/-- Reweighted Bethe-state weight `z_{G,h}` after deleting vertices `u` and edges `e`
(Appendix A.3, Step 3). -/
@[expose] noncomputable def pottsCPStateWeight (d : ℕ) {q n L x y : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ)
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) (h : Fin D.numStates) : ℝ :=
  D.stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
    (∏ i : Fin x,
      (pottsCPVertexFactorSet β (adjFinset G (u i)) (fun v => D.cavityMsg h v (u i)))⁻¹) *
    (∏ j : Fin y,
      (pottsCPEdgeFactor β (D.cavityMsg h (e j).1 (e j).2) (D.cavityMsg h (e j).2 (e j).1))⁻¹)

/-- Total reweighted Bethe-state normalization `z_G = ∑_{h=1}^ℓ z_{G,h}` (Appendix A.3, Step 3). -/
@[expose] noncomputable def pottsCPTotalWeight (d : ℕ) {q n L x y : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ)
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) : ℝ :=
  ∑ h : Fin D.numStates, pottsCPStateWeight d G D β u e h

/-- Admissibility event of the cavity deletion `(u, e)`: `𝒞(G) ≠ ∅`, every cavity vertex has a
unique missing `G`-neighbor, and `z_G > 0` (Appendix A.3, Step 3). -/
@[expose] def IsAdmissibleCavity (d : ℕ) {q n L x y : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ)
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) : Prop :=
  (cavitySet G u e).Nonempty ∧
    (∀ c ∈ cavitySet G u e, #(missingNeighbors G u e c) = 1) ∧
    0 < pottsCPTotalWeight d G D β u e

/-- Conditional expectation given `(G, u, e)` of the `[CP19]` Bethe integrand over i.i.d. uniform
cavity boundary samples `c₁, …, c_d ∈ 𝒞(G)`, with fallback `0` outside the admissible event. -/
@[expose] noncomputable def pottsCPCavityIntegrand (d : ℕ) {q n L x y : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ)
    (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) : ℝ := open scoped Classical in
  if IsAdmissibleCavity d G D β u e then
    let C := cavitySet G u e
    let zG := pottsCPTotalWeight d G D β u e
    let w : Fin D.numStates → ℝ := fun h => pottsCPStateWeight d G D β u e h / zG
    (1 / ((#C : ℝ) ^ d)) *
        (∑ c ∈ Fintype.piFinset (fun _ : Fin d => C),
          Real.log (∑ h : Fin D.numStates,
            w h * pottsCPVertexFactor β
              (fun i => D.cavityMsg h (c i) (missingNeighbor G u e (c i))))) -
      ((d : ℝ) / 2) * ((1 / ((#C : ℝ) ^ 2)) *
        (∑ c₁ ∈ C, ∑ c₂ ∈ C,
          Real.log (∑ h : Fin D.numStates,
            w h * pottsCPEdgeFactor β
              (D.cavityMsg h c₁ (missingNeighbor G u e c₁))
              (D.cavityMsg h c₂ (missingNeighbor G u e c₂)))))
  else 0

/-- Conditional expectation of the `[CP19]` Bethe integrand given `(G, X = x, Y = y)` over
uniform vertices `u : Fin x → Fin n` and uniform directed edges `e : Fin y → dirEdgeFinset G`.
Sampling a uniform directed edge `(v, w)` induces the uniform undirected edge `s(v, w) ∈ E(G)`
via the 2-to-1 orientation map. -/
@[expose] noncomputable def pottsCPCavityCondExp (d : ℕ) {q n L : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ) (x y : ℕ) : ℝ :=
  let E := dirEdgeFinset G
  (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
    ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
      pottsCPCavityIntegrand d G D β u e

/-- Poisson probability mass function `e^{-ω} ω^k / k!`. -/
@[expose] noncomputable def poissonPMF (ω : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-ω) * ω ^ k / (Nat.factorial k : ℝ)

/-- Coja-Oghlan–Perkins Bethe free-energy functional `ℬ_CP(G)` at Poisson intensity `ω`
(Appendix A.3, Step 3). -/
@[expose] noncomputable def pottsCPBetheFunctional (d : ℕ) {q n L : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β ω : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, poissonPMF ω p.1 * poissonPMF ω p.2 * pottsCPCavityCondExp d G D β p.1 p.2

/-- Mass `μ_G(S₀)` of the exceptional class `S₀`. -/
@[expose] noncomputable def pottsCPExceptionalMass (d : ℕ) {q n L : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ) : ℝ :=
  D.stateMass (gibbsProb (pottsKernel d q) G β) 0

/-- State-weighted edge-marginal approximation error from `[CP19, Thms. 2.5 & 7.4, eq. (2.4)]`. -/
@[expose] noncomputable def pottsCPEdgeApproxErr (d : ℕ) {q n L : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ) : ℝ :=
  let μ := gibbsProb (pottsKernel d q) G β
  let E := dirEdgeFinset G
  ∑ h : Fin D.numStates, D.stateMass μ h.succ *
    ((1 / (#E : ℝ)) * ∑ p ∈ E,
      tvDist (condMarginal2 μ (D.stateEvent h.succ) p.1 p.2)
        (pottsEdgeKernelPair β (D.cavityMsg h p.1 p.2) (D.cavityMsg h p.2 p.1)))

/-- **External literature hypothesis (Coja-Oghlan–Perkins 2019, Theorems 2.5–2.6 & 7.4–7.5)**:
for `d ≥ 3`, `q ≥ 2`, `β ∈ (0, 1)`, and every diverging state-count budget `L_n → ∞`, there
exists a Bethe-state decomposition `D_n(G)` of `[q]^n` with at most `L_n` states such that:
1. the exceptional class has vanishing expected mass `𝔼[μ_G(S₀)] → 0`;
2. conditional two-point edge marginals match `R_{μ_{u→v}, μ_{v→u}}` in state-and-edge average;
3. the quenched Potts free energy satisfies the Bethe-state cavity formula
   `lim_{n → ∞} n⁻¹ 𝔼[log Z_{G,q}(β)] = liminf_{ω → ∞} liminf_{n → ∞} 𝔼[ℬ_CP(G)]`. -/
@[expose] def CojaOghlanPerkins2019Hyp : Prop :=
  ∀ (d q : ℕ), 3 ≤ d → 2 ≤ q → ∀ (β : ℝ), 0 < β → β < 1 →
    ∀ (L : ℕ → ℕ), Tendsto L atTop atTop →
    ∃ (D : ∀ n, SimpleGraph (Fin n) → PottsBetheStateDecomp q n (L n)),
      Tendsto (fun n => ∫ G, pottsCPExceptionalMass d G (D n G) β ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) ∧
      Tendsto (fun n => ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d)
        (𝓝 (Filter.liminf (fun ω : ℝ =>
          Filter.liminf (fun n : ℕ =>
            ∫ G, pottsCPBetheFunctional d G (D n G) β ω ∂rrgMeasure d n)
            (admissibleFilter d)) atTop))

end CojaOghlanPerkins

/-! ### 3. Step 1: State-Weighted Directed-Edge Cavity Message Convergence -/

section Step1DirectedEdgeMsg

/-- State-weighted directed-edge cavity message `L¹` distance to `U_q` (Eq. 29 / Appendix A.3). -/
@[expose] noncomputable def pottsCPDirEdgeMsgAvg (d : ℕ) {q n L : ℕ}
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) (β : ℝ) : ℝ :=
  let μ := gibbsProb (pottsKernel d q) G β
  let E := dirEdgeFinset G
  ∑ h : Fin D.numStates, D.stateMass μ h.succ *
    ((1 / (#E : ℝ)) * ∑ p ∈ E, ∑ s : Fin q, |(D.cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|)

private lemma sum_condMarginal2_snd {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) (E : Finset (V → Ω)) (u v : V) (s : Ω) :
    (∑ t : Ω, condMarginal2 ν E u v (s, t)) = condMarginal1 ν E u s := by
  unfold condMarginal2 condMarginal1
  split_ifs with h0
  · simp only [marginal2, marginal1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ v) (t := Finset.univ)
      (s := Finset.univ.filter (fun σ : V → Ω => σ u = s)) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr
      (by ext σ; simp) fun _ _ => rfl
  · rw [← Finset.sum_div]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ v) (t := Finset.univ)
      (s := E.filter (fun σ : V → Ω => σ u = s)) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr
      (by ext σ; simp [and_left_comm, and_assoc]) fun _ _ => rfl

private lemma sum_condMarginal2_fst {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    [DecidableEq Ω] (ν : (V → Ω) → ℝ) (E : Finset (V → Ω)) (u v : V) (t : Ω) :
    (∑ s : Ω, condMarginal2 ν E u v (s, t)) = condMarginal1 ν E v t := by
  unfold condMarginal2 condMarginal1
  split_ifs with h0
  · simp only [marginal2, marginal1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ u) (t := Finset.univ)
      (s := Finset.univ.filter (fun σ : V → Ω => σ v = t)) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr
      (by ext σ; simp [and_comm]) fun _ _ => rfl
  · rw [← Finset.sum_div]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Ω => σ u) (t := Finset.univ)
      (s := E.filter (fun σ : V → Ω => σ v = t)) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr
      (by ext σ; simp [and_assoc, and_comm]) fun _ _ => rfl

private lemma tvDist_nonneg' {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma tvDist_comm' {α : Type*} [Fintype α] (p q : α → ℝ) : tvDist p q = tvDist q p := by
  simp only [tvDist]; congr 1; exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

private lemma tvDist_triangle' {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x))
    (by positivity)

private lemma tvDist_fst_marginal_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : α × β → ℝ) :
    tvDist (fun a => ∑ b : β, p (a, b)) (fun a => ∑ b : β, q (a, b)) ≤ tvDist p q := by
  simp only [tvDist, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma tvDist_snd_marginal_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : α × β → ℝ) :
    tvDist (fun b => ∑ a : α, p (a, b)) (fun b => ∑ a : α, q (a, b)) ≤ tvDist p q := by
  simp only [tvDist, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Every vertex in a `d`-regular graph has `d` neighbors in `adjFinset G v`. -/
theorem card_adjFinset_of_mem_prescribedDegreeSet {d n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)) (v : Fin n) :
    #(adjFinset G v) = d := by
  classical
  have hnc : (G.neighborSet v).ncard = d := hG v
  rw [← hnc, Set.ncard_eq_toFinset_card']
  congr 1; ext w; simp [adjFinset, SimpleGraph.mem_neighborSet]

/-- Every `d`-regular graph on `Fin n` has exactly `d * n` directed edges. -/
theorem card_dirEdgeFinset_of_mem_prescribedDegreeSet {d n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)) :
    #(dirEdgeFinset G) = d * n := by
  classical
  have h1 : dirEdgeFinset G = Finset.univ.biUnion fun u : Fin n =>
      (adjFinset G u).image (fun v => (u, v)) := by
    ext ⟨u, v⟩; simp [dirEdgeFinset, adjFinset]
  rw [h1, Finset.card_biUnion (fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm)]
  simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    card_adjFinset_of_mem_prescribedDegreeSet hG, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Directed-edge sums decompose as iterated sums over vertices and their neighborhoods. -/
theorem sum_dirEdgeFinset_eq {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ p ∈ dirEdgeFinset G, f p.1 p.2 = ∑ u : Fin n, ∑ v ∈ adjFinset G u, f u v := by
  classical
  have h1 : dirEdgeFinset G = Finset.univ.biUnion fun u : Fin n =>
      (adjFinset G u).image (fun v => (u, v)) := by
    ext ⟨u, v⟩; simp [dirEdgeFinset, adjFinset]
  rw [h1, Finset.sum_biUnion (fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm)]
  exact Finset.sum_congr rfl fun u _ =>
    Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2

/-- Reversing orientation preserves sums over `dirEdgeFinset G`. -/
theorem sum_dirEdgeFinset_swap {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ p ∈ dirEdgeFinset G, f p.2 p.1 = ∑ p ∈ dirEdgeFinset G, f p.1 p.2 := by
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [dirEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (G.adj_comm p.1 p.2).mp hp
  · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [dirEdgeFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (G.adj_comm p.1 p.2).mp hp
  · intro _ _; rfl

/-- Summing a function of the source vertex over `dirEdgeFinset G` gives `d` times the vertex
sum on a `d`-regular graph. -/
theorem sum_dirEdgeFinset_fst {d n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)) (g : Fin n → ℝ) :
    ∑ p ∈ dirEdgeFinset G, g p.1 = (d : ℝ) * ∑ u : Fin n, g u := by
  rw [sum_dirEdgeFinset_eq G (fun u _ => g u)]
  simp only [Finset.sum_const, card_adjFinset_of_mem_prescribedDegreeSet hG, nsmul_eq_mul,
    ← Finset.mul_sum]

/-- Summing a function of the target vertex over `dirEdgeFinset G` gives `d` times the vertex
sum on a `d`-regular graph. -/
theorem sum_dirEdgeFinset_snd {d n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)) (g : Fin n → ℝ) :
    ∑ p ∈ dirEdgeFinset G, g p.2 = (d : ℝ) * ∑ u : Fin n, g u := by
  rw [← sum_dirEdgeFinset_swap G (fun _ v => g v)]
  exact sum_dirEdgeFinset_fst hG g

/-- Nonnegativity of Bethe-state class mass `μ(S_j)` under a nonnegative distribution `μ`. -/
theorem stateMass_nonneg {q n L : ℕ} (D : PottsBetheStateDecomp q n L)
    {μ : (Fin n → Fin q) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (j : Fin (D.numStates + 1)) :
    0 ≤ D.stateMass μ j := Finset.sum_nonneg fun σ _ => hμ σ

/-- The class masses `μ(S_j)` over `j = 0, …, ℓ` sum to `1`. -/
theorem sum_stateMass_eq_one {q n L : ℕ} (D : PottsBetheStateDecomp q n L)
    {μ : (Fin n → Fin q) → ℝ} (hμ : ∑ σ : Fin n → Fin q, μ σ = 1) :
    ∑ j : Fin (D.numStates + 1), D.stateMass μ j = 1 := by
  simp only [PottsBetheStateDecomp.stateMass, PottsBetheStateDecomp.stateEvent]
  rw [Finset.sum_fiberwise_of_maps_to (g := D.stateOf) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), hμ]

/-- The non-exceptional Bethe-state masses `∑_{h=1}^ℓ μ(S_h)` sum to at most `1`. -/
theorem sum_stateMass_succ_le_one {q n L : ℕ} (D : PottsBetheStateDecomp q n L)
    {μ : (Fin n → Fin q) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ : Fin n → Fin q, μ σ = 1) :
    ∑ h : Fin D.numStates, D.stateMass μ h.succ ≤ 1 := by
  have htot := sum_stateMass_eq_one D hμ1
  rw [Fin.sum_univ_succ] at htot
  linarith [stateMass_nonneg D hμ0 0]

/-- Non-`d`-regular graphs have zero measure under `rrgMeasure d n`. -/
theorem rrgMeasure_real_prescribedDegreeSet_compl (d n : ℕ) :
    (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ = 0 := by
  rw [Measure.real, rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def,
    ProbabilityTheory.uniformOn, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (Set.toFinite _).measurableSet, Set.compl_inter_self, measure_empty,
    smul_zero, ENNReal.toReal_zero]

/-- Almost every graph under `rrgMeasure d n` is `d`-regular. -/
theorem ae_mem_prescribedDegreeSet_rrgMeasure (d n : ℕ) :
    ∀ᵐ G ∂rrgMeasure d n, G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d) := by
  rw [ae_iff]
  change rrgMeasure d n (SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ = 0
  rw [rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond, smul_apply, Measure.restrict_apply (Set.toFinite _).measurableSet,
    Set.compl_inter_self, measure_empty, smul_zero]

/-- For any nonnegative sequence `a n → 0` along `admissibleFilter d`, there exists a diverging
integer budget `L n → ∞` with `(L n + 1) * a n → 0`. -/
theorem exists_slow_growth_of_tendsto_zero {d : ℕ} {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha : Tendsto a (admissibleFilter d) (𝓝 0)) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      Tendsto (fun n => ((L n : ℝ) + 1) * a n) (admissibleFilter d) (𝓝 0) := by
  classical
  let b : ℕ → ℝ := fun n => max (a n) (1 / ((n : ℝ) + 1))
  let L : ℕ → ℕ := fun n => if AdmissibleN d n then Nat.floor (1 / Real.sqrt (b n)) else n
  have hb_pos : ∀ n, 0 < b n := fun n => lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hb_tendsto : Tendsto b (admissibleFilter d) (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (admissibleFilter d) (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left inf_le_left)
    simpa [b, max_self] using ha.max hinv
  refine ⟨L, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro M
    have hMpos : (0 : ℝ) < 1 / (((M : ℝ) + 1) ^ 2) := by positivity
    obtain ⟨N₁, hN₁⟩ := (tendsto_admissibleFilter_iff.mp hb_tendsto)
      (Set.Iio (1 / (((M : ℝ) + 1) ^ 2))) (Iio_mem_nhds hMpos)
    refine ⟨max N₁ M, fun n hn => ?_⟩
    by_cases hadm : AdmissibleN d n
    · simp only [L, hadm, ↓reduceIte]
      have hbn_lt : b n < 1 / (((M : ℝ) + 1) ^ 2) := hN₁ n (le_trans (le_max_left _ _) hn) hadm
      have hsq_lt : Real.sqrt (b n) < 1 / ((M : ℝ) + 1) := by
        calc Real.sqrt (b n) < Real.sqrt (1 / (((M : ℝ) + 1) ^ 2)) :=
              Real.sqrt_lt_sqrt (hb_pos n).le hbn_lt
          _ = 1 / ((M : ℝ) + 1) := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      have hgt : (M : ℝ) ≤ 1 / Real.sqrt (b n) := by
        have h1 : (M : ℝ) + 1 < 1 / Real.sqrt (b n) := by
          rw [lt_div_iff₀ (Real.sqrt_pos.mpr (hb_pos n))]
          have := (lt_div_iff₀ (show (0 : ℝ) < (M : ℝ) + 1 by positivity)).mp hsq_lt
          linarith
        linarith
      exact Nat.le_floor hgt
    · simp only [L, hadm, ↓reduceIte]
      exact le_trans (le_max_right _ _) hn
  · have hlim : Tendsto (fun n => Real.sqrt (b n) + b n) (admissibleFilter d) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hb_tendsto).add hb_tendsto
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (ha0 n)) ?_ hlim
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hadm
    simp only [L, hadm, ↓reduceIte]
    have hfl : (Nat.floor (1 / Real.sqrt (b n)) : ℝ) ≤ 1 / Real.sqrt (b n) :=
      Nat.floor_le (by positivity)
    have hmul : (1 / Real.sqrt (b n) + 1) * b n = Real.sqrt (b n) + b n := by
      rw [add_mul, one_mul, one_div, inv_mul_eq_div, Real.div_sqrt]
    calc ((Nat.floor (1 / Real.sqrt (b n)) : ℝ) + 1) * a n
        ≤ (1 / Real.sqrt (b n) + 1) * b n :=
          mul_le_mul (by linarith) (le_max_left _ _) (ha0 n) (by positivity)
      _ = Real.sqrt (b n) + b n := hmul

private lemma integral_sqrt_le_sqrt_integral' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    (hsqrt : Integrable (fun ω => Real.sqrt (f ω)) μ) :
    ∫ ω, Real.sqrt (f ω) ∂μ ≤ Real.sqrt (∫ ω, f ω ∂μ) := by
  have hI_nn : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg hf_nn
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hae' : (fun ω => Real.sqrt (f ω)) =ᵐ[μ] fun _ => (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg hf_nn hf).mp hI0.symm).mono fun _ hω => by
        simpa using congrArg Real.sqrt hω
    rw [integral_congr_ae hae', integral_zero, ← hI0, Real.sqrt_zero]
  · set t : ℝ := Real.sqrt (∫ ω, f ω ∂μ)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hI_pos
    have hint : ∫ ω, Real.sqrt (f ω) ∂μ ≤ ∫ ω, (f ω + t ^ 2) / (2 * t) ∂μ :=
      integral_mono hsqrt ((hf.add (integrable_const (t ^ 2))).div_const (2 * t)) fun ω => by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt (f ω) - t), Real.sq_sqrt (hf_nn ω)]
    rw [integral_div, integral_add hf (integrable_const (t ^ 2)), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    exact hint.trans_eq (by rw [← Real.sq_sqrt hI_pos.le]; field_simp [ht_pos.ne']; ring)

/-- **Step 1 of Lemma 4.12 (Eq. 29 / Appendix A.3)**: under geometric replica symmetry for the
Potts model at `β ∈ (0, 1)`, any Bethe-state decomposition with budget `L_n` satisfying
`(L_n + 1) 𝔼[‖Σ_G‖_op / n] → 0` and vanishing edge-approximation error has conditional cavity
messages converging to `U_q` in the state-weighted directed-edge average. -/
theorem step1_potts_directed_edge_message_avg {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {L : ℕ → ℕ}
    (hL_op : Tendsto (fun n => ((L n : ℝ) + 1) *
        ∫ G, covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0))
    (D : ∀ n, SimpleGraph (Fin n) → PottsBetheStateDecomp q n (L n))
    (hedge : Tendsto (fun n => ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0)) :
    Tendsto (fun n => ∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hmarg_zero : Tendsto (fun n => ∫ G, (∑ h : Fin (D n G).numStates,
      (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
        ((1 / (n : ℝ)) * ∑ v : Fin n,
          tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
            ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
    have hqL : Tendsto (fun n => (q : ℝ) * (((L n : ℝ) + 1) *
        ∫ G, covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ) ∂rrgMeasure d n))
        (admissibleFilter d) (𝓝 0) := by
      simpa only [mul_zero] using hL_op.const_mul (q : ℝ)
    have hupper : Tendsto (fun n => (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * (((L n : ℝ) + 1) *
        ∫ G, covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ) ∂rrgMeasure d n)))
        (admissibleFilter d) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hqL).const_mul (1 / 2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun G =>
        Finset.sum_nonneg fun h _ => mul_nonneg
          (stateMass_nonneg _ (gibbsProb_nonneg _ G β (normConfigWeight_potts_re_nonneg d
            (by omega) G hβ0.le)) _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tvDist_nonneg' _ _)))
      ?_ hupper
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
      eventually_isProbabilityMeasure_rrgMeasure hd] with n hadm hprob
    have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
    have hpt : ∀ G : SimpleGraph (Fin n),
        (∑ h : Fin (D n G).numStates,
          (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
            ((1 / (n : ℝ)) * ∑ v : Fin n,
              tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
                ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ≤
        (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * ((L n : ℝ) + 1) *
          (covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ))) := fun G => by
      let μ := gibbsProb (pottsKernel d q) G β
      have hμ : IsSpinPMF μ :=
        isSpinPMF_gibbsProb (pottsKernel d q) G β (normConfigWeight_potts_re_nonneg d (by omega) G
          hβ0.le)
      have hsp := state_partition_marginals_bound (V := Fin n) (Ω := Fin q)
        (by simpa using hn1) hμ (D n G).stateOf
      dsimp only at hsp
      have hrew_lhs : (∑ h : Fin (D n G).numStates,
            (D n G).stateMass μ h.succ * ((1 / (n : ℝ)) * ∑ v : Fin n,
              tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ≤
          (1 / (n : ℝ)) * ∑ v : Fin n, ∑ j : Fin ((D n G).numStates + 1),
            (D n G).stateMass μ j * tvDist (condMarginal1 μ ((D n G).stateEvent j) v)
              (marginal1 μ v) := by
        have hswap : (∑ h : Fin (D n G).numStates,
              (D n G).stateMass μ h.succ * ((1 / (n : ℝ)) * ∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) =
            (1 / (n : ℝ)) * ∑ v : Fin n, ∑ h : Fin (D n G).numStates,
              (D n G).stateMass μ h.succ *
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (marginal1 μ v) := by
          simp_rw [mul_left_comm _ (1 / (n : ℝ)), ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ => by
            congr 1; congr 1; funext a; exact (marginal1_gibbsProb_potts d (by omega) G β v a).symm
        rw [hswap]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
        rw [Fin.sum_univ_succ]
        linarith [mul_nonneg (stateMass_nonneg (D n G) hμ.1 0)
          (tvDist_nonneg' (condMarginal1 μ ((D n G).stateEvent 0) v) (marginal1 μ v))]
      have hcard_le : (((D n G).numStates + 1 : ℕ) : ℝ) ≤ (L n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (D n G).numStates_le 1
      have hsp' : (1 / (n : ℝ)) * ∑ v : Fin n, ∑ j : Fin ((D n G).numStates + 1),
            (D n G).stateMass μ j * tvDist (condMarginal1 μ ((D n G).stateEvent j) v)
              (marginal1 μ v) ≤
          (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) * ((L n : ℝ) + 1) * (covOpNorm μ / (n : ℝ))) := by
        simp only [Fintype.card_fin] at hsp
        refine hsp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg q))
          (div_nonneg (covOpNorm_nonneg μ) (Nat.cast_nonneg n))
      exact hrew_lhs.trans hsp'
    have hint1 := integral_mono (μ := rrgMeasure d n) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const_mul] at hint1
    have hjens := integral_sqrt_le_sqrt_integral' (μ := rrgMeasure d n)
      (f := fun G => (q : ℝ) * ((L n : ℝ) + 1) *
        (covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ)))
      (fun G => mul_nonneg (by positivity) (div_nonneg (covOpNorm_nonneg _) (Nat.cast_nonneg _)))
      Integrable.of_finite Integrable.of_finite
    rw [integral_const_mul, mul_assoc] at hjens
    exact hint1.trans (mul_le_mul_of_nonneg_left hjens (by positivity))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC_pos, hstab⟩ := pottsEdgeKernelPair_stability hq hβ0 hβ1 (half_pos hε)
  have h1 : ∀ᶠ n in admissibleFilter d,
      ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n < ε / (4 * C) :=
    (Metric.tendsto_nhds.mp hedge (ε / (4 * C)) (by positivity)).mono fun n hn => by
      have hnn : 0 ≤ ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n :=
        integral_nonneg fun G => Finset.sum_nonneg fun h _ => mul_nonneg
          (stateMass_nonneg _ (gibbsProb_nonneg _ G β (normConfigWeight_potts_re_nonneg d
            (by omega) G hβ0.le)) _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tvDist_nonneg' _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn; exact hn
  have h2 : ∀ᶠ n in admissibleFilter d,
      ∫ G, (∑ h : Fin (D n G).numStates,
        (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
          ((1 / (n : ℝ)) * ∑ v : Fin n,
            tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
              ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ∂rrgMeasure d n <
        ε / (4 * C) :=
    (Metric.tendsto_nhds.mp hmarg_zero (ε / (4 * C)) (by positivity)).mono fun n hn => by
      have hnn : 0 ≤ ∫ G, (∑ h : Fin (D n G).numStates,
          (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
            ((1 / (n : ℝ)) * ∑ v : Fin n,
              tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
                ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ∂rrgMeasure d n :=
        integral_nonneg fun G => Finset.sum_nonneg fun h _ => mul_nonneg
          (stateMass_nonneg _ (gibbsProb_nonneg _ G β (normConfigWeight_potts_re_nonneg d
            (by omega) G hβ0.le)) _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tvDist_nonneg' _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn; exact hn
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    eventually_isProbabilityMeasure_rrgMeasure hd, h1, h2] with n hadm hprob he1 he2
  have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d),
      2 * pottsCPDirEdgeMsgAvg d G (D n G) β ≤
        ε / 2 + 2 * C * pottsCPEdgeApproxErr d G (D n G) β +
          2 * C * (∑ h : Fin (D n G).numStates,
            (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
              ((1 / (n : ℝ)) * ∑ v : Fin n,
                tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
                  ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) := fun G hG => by
    let μ := gibbsProb (pottsKernel d q) G β
    have hμ0 := gibbsProb_nonneg (pottsKernel d q) G β
      (normConfigWeight_potts_re_nonneg d (by omega) G hβ0.le)
    have hμ1 := sum_gibbsProb (pottsKernel d q) G β
    have hEcard : (#(dirEdgeFinset G) : ℝ) = (d : ℝ) * (n : ℝ) := by
      exact_mod_cast card_dirEdgeFinset_of_mem_prescribedDegreeSet hG
    have hstate_le : ∀ h : Fin (D n G).numStates,
        2 * ((1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
            ∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|) ≤
          ε / 2 + 2 * C * ((1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
            tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
              (pottsEdgeKernelPair β ((D n G).cavityMsg h p.1 p.2)
                ((D n G).cavityMsg h p.2 p.1))) +
          2 * C * ((1 / (n : ℝ)) * ∑ v : Fin n,
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))) := by
      intro h
      have h2sum : 2 * ∑ p ∈ dirEdgeFinset G,
            ∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)| =
          ∑ p ∈ dirEdgeFinset G,
            ((∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|) +
              (∑ t : Fin q, |((D n G).cavityMsg h p.2 p.1).1 t - 1 / (q : ℝ)|)) := by
        rw [Finset.sum_add_distrib, sum_dirEdgeFinset_swap G
          (fun u v => ∑ t : Fin q, |((D n G).cavityMsg h u v).1 t - 1 / (q : ℝ)|), two_mul]
      have hedge_pt : ∀ p ∈ dirEdgeFinset G,
          (∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|) +
            (∑ t : Fin q, |((D n G).cavityMsg h p.2 p.1).1 t - 1 / (q : ℝ)|) ≤
          ε / 2 + C * (2 * tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
              (pottsEdgeKernelPair β ((D n G).cavityMsg h p.1 p.2) ((D n G).cavityMsg h p.2 p.1)) +
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.1) (fun _ => 1 / (q : ℝ)) +
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.2) (fun _ => 1 / (q : ℝ))) := by
        intro p _
        let x := (D n G).cavityMsg h p.1 p.2
        let y := (D n G).cavityMsg h p.2 p.1
        have hs1 := hstab x y
        have ht1 : tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β x y (s, t))
              (fun _ => 1 / (q : ℝ)) ≤
            tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
              (pottsEdgeKernelPair β x y) +
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.1) (fun _ => 1 / (q : ℝ)) := by
          calc tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β x y (s, t))
                (fun _ => 1 / (q : ℝ))
              ≤ tvDist (fun s => ∑ t : Fin q, pottsEdgeKernelPair β x y (s, t))
                  (condMarginal1 μ ((D n G).stateEvent h.succ) p.1) +
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.1)
                  (fun _ => 1 / (q : ℝ)) := tvDist_triangle' _ _ _
            _ ≤ tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β x y) +
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.1)
                  (fun _ => 1 / (q : ℝ)) := by
                refine add_le_add ?_ le_rfl
                rw [tvDist_comm']
                simpa only [sum_condMarginal2_snd] using tvDist_fst_marginal_le
                  (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β x y)
        have ht2 : tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β x y (s, t))
              (fun _ => 1 / (q : ℝ)) ≤
            tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
              (pottsEdgeKernelPair β x y) +
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.2) (fun _ => 1 / (q : ℝ)) := by
          calc tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β x y (s, t))
                (fun _ => 1 / (q : ℝ))
              ≤ tvDist (fun t => ∑ s : Fin q, pottsEdgeKernelPair β x y (s, t))
                  (condMarginal1 μ ((D n G).stateEvent h.succ) p.2) +
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.2)
                  (fun _ => 1 / (q : ℝ)) := tvDist_triangle' _ _ _
            _ ≤ tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β x y) +
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) p.2)
                  (fun _ => 1 / (q : ℝ)) := by
                refine add_le_add ?_ le_rfl
                rw [tvDist_comm']
                simpa only [sum_condMarginal2_fst] using tvDist_snd_marginal_le
                  (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β x y)
        exact hs1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le))
      have hsum_le : 2 * ∑ p ∈ dirEdgeFinset G,
            ∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)| ≤
          (#(dirEdgeFinset G) : ℝ) * (ε / 2) +
            C * (2 * (∑ p ∈ dirEdgeFinset G,
                tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β ((D n G).cavityMsg h p.1 p.2)
                    ((D n G).cavityMsg h p.2 p.1))) +
              (d : ℝ) * (∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))) +
              (d : ℝ) * (∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v)
                  (fun _ => 1 / (q : ℝ)))) := by
        rw [h2sum]
        refine (Finset.sum_le_sum hedge_pt).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_dirEdgeFinset_fst hG (fun v =>
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))),
          sum_dirEdgeFinset_snd hG (fun v =>
            tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))]
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (show (0 : ℝ) ≤ 1 / (#(dirEdgeFinset G) : ℝ) by positivity)
      calc 2 * ((1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
              ∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|)
          = (1 / (#(dirEdgeFinset G) : ℝ)) * (2 * ∑ p ∈ dirEdgeFinset G,
              ∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|) := by ring
        _ ≤ (1 / (#(dirEdgeFinset G) : ℝ)) * ((#(dirEdgeFinset G) : ℝ) * (ε / 2) +
              C * (2 * (∑ p ∈ dirEdgeFinset G,
                tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β ((D n G).cavityMsg h p.1 p.2)
                    ((D n G).cavityMsg h p.2 p.1))) +
              (d : ℝ) * (∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))) +
              (d : ℝ) * (∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))))) :=
            hmul
        _ = ε / 2 + 2 * C * ((1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
              tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                (pottsEdgeKernelPair β ((D n G).cavityMsg h p.1 p.2)
                  ((D n G).cavityMsg h p.2 p.1))) +
            2 * C * ((1 / (n : ℝ)) * ∑ v : Fin n,
              tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))) := by
            rw [hEcard]; field_simp [hd_pos.ne', hn_pos.ne']; ring
    calc 2 * pottsCPDirEdgeMsgAvg d G (D n G) β
        = ∑ h : Fin (D n G).numStates, (D n G).stateMass μ h.succ *
            (2 * ((1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
              ∑ s : Fin q, |((D n G).cavityMsg h p.1 p.2).1 s - 1 / (q : ℝ)|)) := by
          dsimp only [μ, pottsCPDirEdgeMsgAvg]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ h : Fin (D n G).numStates, (D n G).stateMass μ h.succ *
            (ε / 2 + 2 * C * ((1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
                tvDist (condMarginal2 μ ((D n G).stateEvent h.succ) p.1 p.2)
                  (pottsEdgeKernelPair β ((D n G).cavityMsg h p.1 p.2)
                    ((D n G).cavityMsg h p.2 p.1))) +
              2 * C * ((1 / (n : ℝ)) * ∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hstate_le h)
            (stateMass_nonneg (D n G) hμ0 h.succ)
      _ = (∑ h : Fin (D n G).numStates, (D n G).stateMass μ h.succ) * (ε / 2) +
            2 * C * pottsCPEdgeApproxErr d G (D n G) β +
            2 * C * (∑ h : Fin (D n G).numStates, (D n G).stateMass μ h.succ *
              ((1 / (n : ℝ)) * ∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v)
                  (fun _ => 1 / (q : ℝ)))) := by
          dsimp only [μ, pottsCPEdgeApproxErr]
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 1 * (ε / 2) + 2 * C * pottsCPEdgeApproxErr d G (D n G) β +
            2 * C * (∑ h : Fin (D n G).numStates, (D n G).stateMass μ h.succ *
              ((1 / (n : ℝ)) * ∑ v : Fin n,
                tvDist (condMarginal1 μ ((D n G).stateEvent h.succ) v)
                  (fun _ => 1 / (q : ℝ)))) := by
          linarith [mul_le_mul_of_nonneg_right (sum_stateMass_succ_le_one (D n G) hμ0 hμ1)
            (show 0 ≤ ε / 2 by positivity)]
      _ = _ := by ring
  let f1 : SimpleGraph (Fin n) → ℝ := fun _ => ε / 2
  let f2 : SimpleGraph (Fin n) → ℝ := fun G => 2 * C * pottsCPEdgeApproxErr d G (D n G) β
  let f3 : SimpleGraph (Fin n) → ℝ := fun G =>
    2 * C * (∑ h : Fin (D n G).numStates,
      (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
        ((1 / (n : ℝ)) * ∑ v : Fin n,
          tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
            ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ))))
  have hint_le : ∫ G, 2 * pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n ≤
      ∫ G, (f1 G + f2 G + f3 G) ∂rrgMeasure d n :=
    integral_mono_ae Integrable.of_finite Integrable.of_finite
      ((ae_mem_prescribedDegreeSet_rrgMeasure d n).mono hpt)
  rw [integral_const_mul,
    integral_add (f := fun G => f1 G + f2 G) (g := f3) Integrable.of_finite Integrable.of_finite,
    integral_add (f := f1) (g := f2) Integrable.of_finite Integrable.of_finite] at hint_le
  have hf1 : ∫ G, f1 G ∂rrgMeasure d n = ε / 2 := by
    simp [f1, integral_const, probReal_univ]
  have hf2 : ∫ G, f2 G ∂rrgMeasure d n =
      2 * C * ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n :=
    integral_const_mul _ _
  have hf3 : ∫ G, f3 G ∂rrgMeasure d n = 2 * C * ∫ G, (∑ h : Fin (D n G).numStates,
      (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
        ((1 / (n : ℝ)) * ∑ v : Fin n,
          tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
            ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ∂rrgMeasure d n :=
    integral_const_mul _ _
  rw [hf1, hf2, hf3] at hint_le
  have hnn : 0 ≤ ∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n :=
    integral_nonneg fun G => Finset.sum_nonneg fun h _ => mul_nonneg
      (stateMass_nonneg _ (gibbsProb_nonneg _ G β (normConfigWeight_potts_re_nonneg d
        (by omega) G hβ0.le)) _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hc1 : 2 * C * ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n < ε / 2 := by
    have := mul_lt_mul_of_pos_left he1 (show 0 < 2 * C by positivity)
    exact this.trans_eq (by field_simp [hC_pos.ne']; ring)
  have hc2 : 2 * C * ∫ G, (∑ h : Fin (D n G).numStates,
      (D n G).stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
        ((1 / (n : ℝ)) * ∑ v : Fin n,
          tvDist (condMarginal1 (gibbsProb (pottsKernel d q) G β)
            ((D n G).stateEvent h.succ) v) (fun _ => 1 / (q : ℝ)))) ∂rrgMeasure d n < ε / 2 := by
    have := mul_lt_mul_of_pos_left he2 (show 0 < 2 * C by positivity)
    exact this.trans_eq (by field_simp [hC_pos.ne']; ring)
  linarith

end Step1DirectedEdgeMsg

end Papers.arxiv_2610_40510
