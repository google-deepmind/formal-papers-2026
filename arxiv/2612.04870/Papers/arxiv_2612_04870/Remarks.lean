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

public import Papers.arxiv_2612_04870.Counterexample
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Remark 3.4

(a) `G_{s,k}` is the line graph of a loopless multigraph (a tree in which each edge `r x_i` is
replaced by `k` parallel edges), but for `s, k ≥ 2` it is not the line graph of a simple graph.

(b) With cliques `B_i` of size `⌈ck⌉` and `s = k → ∞`, `R(G)/|V(G)| → (c²+c+1)/(2(c+1)(2c+1))`;
this limit is `< 1/4` iff `c > 1`, equals `13/56` at `c = 3`, and has minimum `√3 - 3/2`,
attained at `c = 1 + √3`.

(c) Every connected graph of order `n ≥ 2` with `Δ(G) ≤ 4` satisfies `R(G) > n/4`; hence every
counterexample to Conjecture 1.2 has maximum degree at least `5`.

## Main declarations

- `multiLineGraph`: the line graph of a multigraph given by an end map `ι : E → Sym2 V`.
- `gGraph_eq_multiLineGraph`, `not_isLineGraph`: Remark 3.4(a).
- `tendsto_randic_div_card`, `limitRatio_lt_quarter_iff`, `limitRatio_three`,
  `limitRatio_min`: Remark 3.4(b).
- `randic_gt_quarter_of_maxDegree_le_four`, `five_le_maxDegree_of_counterexample`:
  Remark 3.4(c).

## Source correspondence

`arXiv:2612.04870v1`, Remark 3.4.
-/

public section

namespace Papers.arxiv_2612_04870

open Finset SimpleGraph Filter Topology

/-! ### Remark 3.4(a) -/

/-- The line graph of a multigraph with edge set `E` and end map `ι : E → Sym2 V` (parallel edges
are distinct elements of `E` with the same ends): distinct edges are adjacent iff they share an
end. -/
@[expose] def multiLineGraph {E V : Type*} (ι : E → Sym2 V) : SimpleGraph E where
  Adj e f := e ≠ f ∧ ∃ v, v ∈ ι e ∧ v ∈ ι f
  symm := ⟨fun _ _ ⟨hne, hv⟩ => ⟨hne.symm, hv.imp fun _ hv => hv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Vertices of the tree of Remark 3.4(a): `r`, `x_i`, `y_{ij}`, `z_{ij}`. -/
abbrev TVert (s m : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin m)

/-- The multigraph of Remark 3.4(a): the edge `(i, j) ∈ C_i` is the `j`-th of the `k` parallel
copies of `r x_i`, the edge `(i, j) ∈ B_i` is `x_i y_{ij}`, and the pendant edge `(i, j)` is
`y_{ij} z_{ij}`. -/
@[expose] def treeEnds {s k m : ℕ} : GVert s k m → Sym2 (TVert s m)
  | .inl x => s(.inl (), .inr (.inl x.fst))
  | .inr (.inl x) => s(.inr (.inl x.fst), .inr (.inr (.inl x)))
  | .inr (.inr x) => s(.inr (.inr (.inl x)), .inr (.inr (.inr x)))

/-- **Remark 3.4(a)**, first part: `G_{s,k}` (with `|B_i| = m`) is the line graph of the loopless
multigraph `treeEnds`. -/
theorem gGraph_eq_multiLineGraph (s k m : ℕ) :
    (∀ e : GVert s k m, ¬ (treeEnds e).IsDiag) ∧ gGraph s k m = multiLineGraph treeEnds := by
  refine ⟨fun e => ?_, ?_⟩
  · rcases e with x | x | x <;> simp [treeEnds]
  · ext u v
    rcases u with x | x | x <;> rcases v with y | y | y <;>
      simp only [adj_cc, adj_cb, adj_cp, adj_bc, adj_bb, adj_bp, adj_pc, adj_pb, adj_pp,
        multiLineGraph, treeEnds, ne_eq, Prod.ext_iff, not_and, Sum.exists, Prod.exists,
        Sum.inl.injEq, Sum.inr.injEq, Sym2.mem_iff, reduceCtorEq, or_false, false_or, or_self,
        and_self, and_false, false_and, and_true, true_and, true_or, exists_const,
        exists_eq_left, exists_false, not_false_eq_true, exists_eq_right_right, exists_eq_right,
        false_iff] <;> tauto

/-- Three-edge lemma: if `e₁ ≠ e₂` are edges of a simple graph through `p`, an edge avoiding `p`
that meets both `e₁` and `e₂` is determined. -/
theorem eq_of_meet_two {W : Type*} {e₁ e₂ f g : Sym2 W} {p : W} (h₁ : ¬ e₁.IsDiag)
    (h₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) (hp₁ : p ∈ e₁) (hp₂ : p ∈ e₂)
    (hf₁ : ∃ v, v ∈ f ∧ v ∈ e₁) (hf₂ : ∃ v, v ∈ f ∧ v ∈ e₂)
    (hg₁ : ∃ v, v ∈ g ∧ v ∈ e₁) (hg₂ : ∃ v, v ∈ g ∧ v ∈ e₂) (hf : p ∉ f) (hg : p ∉ g) :
    f = g := by
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hp₁
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hp₂
  have hxy : x ≠ y := fun h => hne (h ▸ rfl)
  have key : ∀ h : Sym2 W, (∃ v, v ∈ h ∧ v ∈ s(p, x)) → (∃ v, v ∈ h ∧ v ∈ s(p, y)) →
      p ∉ h → h = s(x, y) := by
    rintro h ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ hph
    rw [Sym2.mem_iff] at hv' hw'
    rcases hv' with rfl | rfl
    · exact absurd hv hph
    rcases hw' with rfl | rfl
    · exact absurd hw hph
    exact (Sym2.mem_and_mem_iff hxy).mp ⟨hv, hw⟩
  rw [key f hf₁ hf₂ hf, key g hg₁ hg₂ hg]

/-- **Remark 3.4(a)**, second part: for `s, k ≥ 2`, `G_{s,k}` is not the line graph of any simple
graph. -/
theorem not_isLineGraph {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k) {W : Type*} (F : SimpleGraph W) :
    IsEmpty (counterexampleGraph s k ≃g F.lineGraph) := by
  refine ⟨fun φ => ?_⟩
  set G := counterexampleGraph s k
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let l₀ : Fin (3 * k) := ⟨0, by omega⟩
  let l₁ : Fin (3 * k) := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hl : l₀ ≠ l₁ := by simp [l₀, l₁, Fin.ext_iff]
  let E : GVert s k (3 * k) → Sym2 W := fun v => (φ v : Sym2 W)
  have hdiag : ∀ v, ¬ (E v).IsDiag := fun v => F.not_isDiag_of_mem_edgeSet (φ v).prop
  have hadj : ∀ {u v}, G.Adj u v ↔ u ≠ v ∧ ∃ x, x ∈ E u ∧ x ∈ E v := by
    intro u v
    rw [← φ.map_adj_iff, lineGraph_adj_iff_exists, φ.injective.ne_iff]
  have hEinj : ∀ {u v}, E u = E v → u = v := fun h => φ.injective (Subtype.ext h)
  set c₁ : GVert s k (3 * k) := .inl (i₀, j₀)
  set c₂ : GVert s k (3 * k) := .inl (i₀, j₁)
  obtain ⟨-, p, hp₁, hp₂⟩ := hadj.mp (show G.Adj c₁ c₂ from adj_cc.mpr (by simp [hj]))
  have hc : E c₁ ≠ E c₂ := fun h => by simpa [c₁, c₂, hj] using hEinj h
  have meet : ∀ {u v}, G.Adj u v → ∃ x, x ∈ E u ∧ x ∈ E v := fun h => by
    obtain ⟨-, hx⟩ := hadj.mp h
    exact hx
  -- among two distinct vertices adjacent to `c₁, c₂`, one edge contains `p`
  have hA : ∀ u w, G.Adj u c₁ → G.Adj u c₂ → G.Adj w c₁ → G.Adj w c₂ → u ≠ w →
      p ∈ E u ∨ p ∈ E w := by
    intro u w hu₁ hu₂ hw₁ hw₂ huw
    by_contra hcon
    obtain ⟨hcon₁, hcon₂⟩ := not_or.mp hcon
    exact huw (hEinj (eq_of_meet_two (hdiag c₁) (hdiag c₂) hc hp₁ hp₂ (meet hu₁) (meet hu₂)
      (meet hw₁) (meet hw₂) hcon₁ hcon₂))
  have hcross : ∀ u w, ¬ G.Adj u w → u ≠ w → p ∈ E u → p ∉ E w :=
    fun u w hn hne hu hw => hn (hadj.mpr ⟨hne, p, hu, hw⟩)
  have hd := hA (.inl (i₁, j₀)) (.inl (i₁, j₁)) (adj_cc.mpr (by simp [hi.symm]))
    (adj_cc.mpr (by simp [hi.symm])) (adj_cc.mpr (by simp [hi.symm]))
    (adj_cc.mpr (by simp [hi.symm])) (by simp [hj])
  have hb := hA (.inr (.inl (i₀, l₀))) (.inr (.inl (i₀, l₁))) (adj_bc.mpr rfl) (adj_bc.mpr rfl)
    (adj_bc.mpr rfl) (adj_bc.mpr rfl) (by simp [hl])
  rcases hd with hd | hd <;> rcases hb with hb | hb <;>
    exact hcross _ _ (fun h => hi (adj_cb.mp h).symm) (by simp) hd hb

/-! ### Remark 3.4(b) -/

/-- The limit `(c² + c + 1)/(2(c+1)(2c+1))` of Remark 3.4(b). -/
@[expose] noncomputable def limitRatio (c : ℝ) : ℝ := (c ^ 2 + c + 1) / (2 * (c + 1) * (2 * c + 1))

/-- The ratio `R(G)/|V(G)|` as a function of `u = m/k` and `t = 1/√k` (for `s = k`). -/
@[expose] noncomputable def ratioF (u t : ℝ) : ℝ :=
  ((1 - t ^ 4) / (2 * (1 - t ^ 4 + u * t ^ 2)) +
      u * t / Real.sqrt ((1 - t ^ 4 + u * t ^ 2) * (u + 1)) +
      u * (u - t ^ 2) / (2 * (u + 1)) + u * t / Real.sqrt (u + 1)) / (1 + 2 * u)

theorem randic_div_card_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    randic (gGraph k k m) / Fintype.card (GVert k k m) =
      ratioF ((m : ℝ) / k) (1 / Real.sqrt k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk'
  have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk'.le
  have ha : 0 < (k : ℝ) * k - 1 + m := by nlinarith
  have hb : 0 < (m : ℝ) + k := by linarith
  have hA : 0 < Real.sqrt (((k : ℝ) * k - 1 + m) * (m + k)) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hB : 0 < Real.sqrt ((m : ℝ) + k) := Real.sqrt_pos.mpr hb
  have hc : (0 : ℝ) < k + 2 * m := by linarith
  have ht2 : (1 / Real.sqrt k) ^ 2 = 1 / k := by rw [div_pow, hsk2, one_pow]
  have ht4 : (1 / Real.sqrt k) ^ 4 = 1 / (k * k) := by
    rw [show (1 / Real.sqrt k) ^ 4 = ((1 / Real.sqrt k) ^ 2) ^ 2 by ring, ht2]
    ring
  have e1 : 1 - (1 / Real.sqrt k) ^ 4 + m / k * (1 / Real.sqrt k) ^ 2 =
      (k * k - 1 + m) / (k * k) := by
    rw [ht4, ht2, add_div, sub_div, div_self (mul_pos hk' hk').ne']
    ring
  have e2 : (m : ℝ) / k + 1 = (m + k) / k := div_add_one hk'.ne'
  have s1 : Real.sqrt ((1 - (1 / Real.sqrt k) ^ 4 + m / k * (1 / Real.sqrt k) ^ 2) *
      (m / k + 1)) = Real.sqrt (((k : ℝ) * k - 1 + m) * (m + k)) / (k * Real.sqrt k) := by
    rw [e1, e2, show ((k : ℝ) * k - 1 + m) / (k * k) * ((m + k) / k) =
      ((k * k - 1 + m) * (m + k)) / (k * Real.sqrt k) ^ 2 by rw [mul_pow, hsk2]; ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  have s2 : Real.sqrt ((m : ℝ) / k + 1) = Real.sqrt (m + k) / Real.sqrt k := by
    rw [e2, Real.sqrt_div' _ hk'.le]
  unfold ratioF
  rw [s1, s2, e1, e2, ht4, ht2, randic_gGraph hk hk hm, card_gVert]
  push_cast
  field_simp

/-- **Remark 3.4(b).** Replacing `3k` by `⌈ck⌉` (`c > 0`) and letting `s = k → ∞`,
`R(G)/|V(G)| → (c² + c + 1)/(2(c+1)(2c+1))`. -/
theorem tendsto_randic_div_card {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => randic (gGraph k k ⌈c * k⌉₊) / Fintype.card (GVert k k ⌈c * k⌉₊))
      atTop (𝓝 (limitRatio c)) := by
  have hu : Tendsto (fun k : ℕ => ((⌈c * k⌉₊ : ℕ) : ℝ) / k) atTop (𝓝 c) :=
    (tendsto_nat_ceil_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => 1 / Real.sqrt k) atTop (𝓝 0) := by
    simpa [Real.sqrt_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  have hcont : ContinuousAt (fun p : ℝ × ℝ => ratioF p.fst p.snd) (c, 0) := by
    unfold ratioF
    fun_prop (disch := (norm_num <;> first | linarith | exact ne_of_gt (by linarith) |
      exact (Real.sqrt_pos.mpr (by linarith)).ne'))
  have hval : ratioF c 0 = limitRatio c := by
    unfold ratioF limitRatio
    norm_num
    field_simp
    ring
  have hlim : Tendsto (fun p : ℝ × ℝ => ratioF p.fst p.snd) (𝓝 (c, 0)) (𝓝 (limitRatio c)) :=
      by
    rw [← hval]
    exact hcont.tendsto
  refine (hlim.comp (hu.prodMk_nhds ht)).congr' (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
  have hk0 : 0 < k := by omega
  have hm0 : 0 < ⌈c * k⌉₊ := Nat.ceil_pos.mpr (mul_pos hc (Nat.cast_pos.mpr hk0))
  exact (randic_div_card_eq hk0 hm0).symm

/-- **Remark 3.4(b).** For `c > 0`, the limit is less than `1/4` exactly when `c > 1`. -/
theorem limitRatio_lt_quarter_iff {c : ℝ} (hc : 0 < c) : limitRatio c < 1 / 4 ↔ 1 < c := by
  rw [limitRatio, div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- **Remark 3.4(b).** The limit equals `13/56` for `c = 3`. -/
theorem limitRatio_three : limitRatio 3 = 13 / 56 := by
  norm_num [limitRatio]

/-- **Remark 3.4(b).** The limit attains its minimum `√3 - 3/2` over `c > 0` at `c = 1 + √3`
(uniquely). -/
theorem limitRatio_min :
    limitRatio (1 + Real.sqrt 3) = Real.sqrt 3 - 3 / 2 ∧
      ∀ c : ℝ, 0 < c → Real.sqrt 3 - 3 / 2 ≤ limitRatio c ∧
        (limitRatio c = Real.sqrt 3 - 3 / 2 → c = 1 + Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h7 : 0 < 7 - 4 * Real.sqrt 3 := by nlinarith
  have key : ∀ c : ℝ, 0 < c →
      limitRatio c - (Real.sqrt 3 - 3 / 2) =
        (7 - 4 * Real.sqrt 3) * (c - 1 - Real.sqrt 3) ^ 2 / (2 * (c + 1) * (2 * c + 1)) := by
    intro c hc
    rw [limitRatio, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith
  refine ⟨?_, fun c hc => ⟨?_, fun h => ?_⟩⟩
  · have := key (1 + Real.sqrt 3) (by positivity)
    simp only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div] at this
    linarith
  · have := key c hc
    have : 0 ≤ (7 - 4 * Real.sqrt 3) * (c - 1 - Real.sqrt 3) ^ 2 / (2 * (c + 1) * (2 * c + 1)) :=
      by positivity
    linarith
  · have hk := key c hc
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at hk
    rcases hk with hk | hk
    · rcases mul_eq_zero.mp hk with hk | hk
      · linarith
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk
        linarith
    · exfalso; have : 0 < 2 * (c + 1) * (2 * c + 1) := by positivity
      linarith

/-! ### Remark 3.4(c) -/

section MaxDegree

variable {V : Type*} [Fintype V]

theorem degree_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨_, h⟩

/-- **Remark 3.4(c).** Every connected graph `G` of order `n ≥ 2` with `Δ(G) ≤ 4` satisfies
`R(G) > n/4`. -/
theorem randic_gt_quarter_of_maxDegree_le_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (hΔ : G.maxDegree ≤ 4) :
    (Fintype.card V : ℝ) / 4 < randic G := by
  classical
  have hpos := degree_pos_of_connected G hG hn
  have hle : ∀ v, (G.degree v : ℝ) ≤ 4 := fun v => by
    exact_mod_cast (G.degree_le_maxDegree v).trans hΔ
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have h2 := two_mul_randic G
  by_cases hd : ∃ v, 2 ≤ G.degree v
  · -- `2R ≥ ∑_v √d(v)/2 > n/2`
    have hterm : ∀ v, Real.sqrt (G.degree v) / 2 ≤
        ∑ u ∈ G.neighborFinset v, 1 / Real.sqrt ((G.degree v : ℝ) * G.degree u) := by
      intro v
      have hv : (0 : ℝ) < G.degree v := by exact_mod_cast hpos v
      have hsv := Real.sqrt_pos.mpr hv
      calc Real.sqrt (G.degree v) / 2 =
            ∑ _u ∈ G.neighborFinset v, 1 / (2 * Real.sqrt (G.degree v)) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div,
              eq_div_iff (mul_pos two_pos hsv).ne']
            linarith [Real.mul_self_sqrt hv.le]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hu : (0 : ℝ) < G.degree u := by exact_mod_cast hpos u
            rw [one_div_le_one_div (by positivity) (Real.sqrt_pos.mpr (by positivity)),
              Real.sqrt_mul hv.le, mul_comm]
            gcongr
            rw [Real.sqrt_le_left (by norm_num)]
            linarith [hle u]
    obtain ⟨v₀, hv₀⟩ := hd
    have hlt : (Fintype.card V : ℝ) / 2 < ∑ v, Real.sqrt (G.degree v) / 2 := by
      rw [Finset.card_univ.symm.trans rfl, Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_div]
      refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, mem_univ _, ?_⟩
      · have : (1 : ℝ) ≤ G.degree v := by exact_mod_cast hpos v
        have := Real.one_le_sqrt.mpr this
        push_cast; linarith
      · have : (1 : ℝ) < G.degree v₀ := by exact_mod_cast hv₀
        have := Real.lt_sqrt (by norm_num) |>.mpr (by linarith : (1 : ℝ) ^ 2 < G.degree v₀)
        push_cast; linarith
    have := Finset.sum_le_sum fun v (_ : v ∈ univ) => hterm v
    linarith
  · -- all degrees equal `1`, so `R = n/2`
    simp only [not_exists, not_le] at hd
    have h1 : ∀ v, G.degree v = 1 := fun v => by have := hpos v; have := hd v; omega
    simp only [h1, Nat.cast_one, mul_one, Real.sqrt_one, div_one, Finset.sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, Finset.card_univ] at h2
    linarith

/-- **Remark 3.4(c).** Every counterexample to Conjecture 1.2 has maximum degree at least `5`. -/
theorem five_le_maxDegree_of_counterexample (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (hR : randic G ≤ Fintype.card V / 4) :
    5 ≤ G.maxDegree := by
  by_contra h
  have := randic_gt_quarter_of_maxDegree_le_four G hG hn (by omega)
  linarith

end MaxDegree

end Papers.arxiv_2612_04870
