/-
Copyright (c) 2026 Chunyang Wang.
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The bounded-degree tester is extracted from the construction in
`annals_good_lt_codes/Submission/Work/LT/Final.lean` of SkidanovAlex/leaneval-deepseek.
See NOTICE for the original source revision.
-/
module

public import TauCeti.InformationTheory.Coding.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.InformationTheory.Coding.SpherePacking
import Papers.arxiv_2609_32357.GoodLocallyTestableCode.GoodBaseCode
import Papers.arxiv_2609_32357.GoodLocallyTestableCode.LrDistance
import Papers.arxiv_2609_32357.GoodLocallyTestableCode.LrExpanderFamily
import Papers.arxiv_2609_32357.GoodLocallyTestableCode.LrRate
import Papers.arxiv_2609_32357.GoodLocallyTestableCode.LrSound
import Mathlib.Tactic
import TauCeti.InformationTheory.Hamming

/-! # Uniform bounded-degree testers for good binary linear codes -/

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

public section

open scoped BigOperators

/-- A uniform bounded-query tester for a binary linear code. Occurrences are indexed
separately even when their scopes or acceptance predicates coincide. -/
structure UniformBinaryLinearTester {n : ℕ} (P : TauCeti.LinearCode (ZMod 2) (Fin n))
    (m q D : ℕ) (κ : ℝ) where
  /-- There is at least one occurrence to sample. -/
  tests_pos : 0 < m
  /-- Each occurrence reads a finite set of distinct coordinates. -/
  scope : Fin m → Finset (Fin n)
  /-- The local views accepted by each test. -/
  allowed : (i : Fin m) → Finset (↥(scope i) → ZMod 2)
  /-- The upper bound on queries in one occurrence. -/
  query_count : ∀ i, (scope i).card ≤ q
  /-- Each coordinate is read in at most `D` occurrences. -/
  degree : ∀ j, (Finset.univ.filter fun i => j ∈ scope i).card ≤ D
  /-- Every codeword passes every occurrence. -/
  completeness : ∀ (x : P) (i : Fin m), (fun j : ↥(scope i) => x.val j.val) ∈ allowed i
  /-- Rejection probability bounds the relative distance from the code. -/
  soundness : ∀ w : Fin n → ZMod 2,
    κ * (TauCeti.hammingDistInf w (P : Set (Fin n → ZMod 2)) : ℝ) / n ≤
      ((Finset.univ.filter fun i => (fun j : ↥(scope i) => w j.val) ∉ allowed i).card : ℝ) / m

/-- Existence of binary linear LTCs of unbounded lengths with constant positive rate,
relative distance and soundness, and bounded query count and coordinate degree. -/
@[expose] def HasGoodBoundedDegreeBinaryLTCFamily : Prop :=
  ∃ (r δ κ : ℝ) (q D : ℕ), 0 < r ∧ 0 < δ ∧ 0 < κ ∧ 0 < q ∧ 0 < D ∧
    ∀ N : ℕ, ∃ (n m : ℕ) (P : TauCeti.LinearCode (ZMod 2) (Fin n)),
      N ≤ n ∧ r * n ≤ Module.finrank (ZMod 2) P ∧
        (∀ x y : P, x ≠ y → δ * n ≤ (hammingDist x.val y.val : ℝ)) ∧
        Nonempty (UniformBinaryLinearTester P m q D κ)

private theorem card_filter_reindex {T U : Type*} [Fintype T] [Fintype U]
    (e : T ≃ U) (p : T → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u => p (e.symm u)).card = (Finset.univ.filter p).card := by
  classical
  rw [← Finset.card_map e.symm.toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · exact fun hi => ⟨e i, by simpa only [Equiv.symm_apply_apply], e.symm_apply_apply i⟩

private theorem uniform_test_transport {X T : Type*} [Fintype X] [Fintype T] [Nonempty T]
    [DecidableEq X]
    {n m q D : ℕ} (e : X ≃ Fin n) (v : T ≃ Fin m)
    (C : Submodule (ZMod 2) (X → ZMod 2)) (κ : ℝ) (hκ : 0 ≤ κ)
    (S : T → Finset X) (hS : ∀ t, (S t).card ≤ q)
    (hdeg : ∀ x, (Finset.univ.filter (fun t => x ∈ S t)).card ≤ D)
    (accept : T → (X → ZMod 2) → Prop)
    (hloc : ∀ t (f g : X → ZMod 2), (∀ x ∈ S t, f x = g x) → (accept t f ↔ accept t g))
    (hC : ∀ f ∈ C, ∀ t, accept t f)
    (hsound : ∀ f : X → ZMod 2, ∃ c ∈ C,
      κ * (hammingDist f c : ℝ) / n ≤
        ((open scoped Classical in Finset.univ.filter (fun t => ¬ accept t f)).card : ℝ) / m) :
    Nonempty (UniformBinaryLinearTester (transportCode e C) m q D κ) := by
  classical
  let Q (i : Fin m) := (S (v.symm i)).map e.toEmbedding
  let extend (i : Fin m) (a : ↥(Q i) → ZMod 2) (x : X) : ZMod 2 :=
    if hx : x ∈ S (v.symm i) then a ⟨e x, Finset.mem_map_of_mem _ hx⟩ else 0
  let L (i : Fin m) : Finset (↥(Q i) → ZMod 2) :=
    Finset.univ.filter fun a => accept (v.symm i) (extend i a)
  have hL (w : Fin n → ZMod 2) (i : Fin m) :
      (fun j : ↥(Q i) => w j.val) ∈ L i ↔ accept (v.symm i) (w ∘ e) := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    apply hloc
    intro x hx
    simp [extend, hx]
  have hQ (i : Fin m) (j : Fin n) : j ∈ Q i ↔ e.symm j ∈ S (v.symm i) := by
    change j ∈ (S (v.symm i)).map e.toEmbedding ↔ _
    constructor
    · intro hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
      simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hx
    · exact fun hj => Finset.mem_map.mpr ⟨e.symm j, hj, e.apply_symm_apply j⟩
  have hm : 0 < m := by
    have he := Fintype.card_congr v
    have ht : 0 < Fintype.card T := Fintype.card_pos
    rw [he, Fintype.card_fin] at ht
    exact ht
  refine ⟨⟨hm, Q, L, fun i => (Finset.card_map _).trans_le (hS (v.symm i)), ?_, ?_, ?_⟩⟩
  · intro j
    simp_rw [hQ]
    rw [card_filter_reindex v (fun t => e.symm j ∈ S t)]
    exact hdeg (e.symm j)
  · intro w i
    apply (hL w.val i).mpr
    exact hC (w.val ∘ e) w.property _
  · intro w
    simp_rw [hL]
    rw [card_filter_reindex v (fun t => ¬ accept t (w ∘ e))]
    obtain ⟨c, hc, hbound⟩ := hsound (w ∘ e)
    let z := c ∘ e.symm
    have hz' : z ∘ e = c := by
      funext x
      simp [z]
    have hz : z ∈ transportCode e C := by
      change z ∘ e ∈ C
      rwa [hz']
    have hd : hammingDist w z = hammingDist (w ∘ e) c := by
      rw [← hz', Equiv.hammingDist_comp]
    have hmin := TauCeti.hammingDistInf_le (y := w) hz
    rw [hd] at hmin
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmin) hκ) (Nat.cast_nonneg n)).trans hbound

private theorem lr_test_degree {G : Type*} [Group G] [Fintype G] [DecidableEq G] {Δ : ℕ}
    (A B : Fin Δ → G) (x : G × Fin Δ × Fin Δ) :
    (Finset.univ.filter (fun t : Fin 2 × Fin 2 × G => x ∈ Finset.univ.image
      (fun ij : Fin Δ × Fin Δ => lrSq A B t.1 t.2.1 t.2.2 ij.1 ij.2))).card ≤ 4 := by
  classical
  let S := Finset.univ.filter (fun t : Fin 2 × Fin 2 × G => x ∈ Finset.univ.image
    (fun ij : Fin Δ × Fin Δ => lrSq A B t.1 t.2.1 t.2.2 ij.1 ij.2))
  have hdeg : S.card ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun _ _ => by simp) ?_
    intro t ht u hu he
    have hα : t.1 = u.1 := congrArg (fun z : Fin 2 × Fin 2 => z.1) he
    have hβ : t.2.1 = u.2.1 := congrArg (fun z : Fin 2 × Fin 2 => z.2) he
    obtain ⟨ij, _, hij⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).2
    obtain ⟨kl, _, hkl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).2
    have h := hij.trans hkl.symm
    have hpair : ij = kl := congrArg Prod.snd h
    subst kl
    have hg := congrArg Prod.fst h
    simp only [lrSq, hα, hβ] at hg
    exact Prod.ext hα (Prod.ext hβ (mul_left_cancel (mul_right_cancel hg)))
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul] using hdeg

private theorem transport_finrank {X : Type*} {n : ℕ} (e : X ≃ Fin n)
    (C : Submodule (ZMod 2) (X → ZMod 2)) :
    Module.finrank (ZMod 2) (transportCode e C) = Module.finrank (ZMod 2) C := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hmap : transportCode e C = C.map (φ : (X → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := by
    ext v
    rw [transportCode, Submodule.mem_comap, Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨_, hv, ?_⟩
      funext i
      simp [φ]
    · rintro ⟨w, hw, rfl⟩
      convert hw using 1
      funext i
      simp [φ]
  rw [hmap]
  exact LinearEquiv.finrank_map_eq φ C

private theorem norm_sub_eq_dist {X : Type*} [Fintype X] (x y : X → ZMod 2) :
    hammingNorm (x - y) = hammingDist x y := by
  simp [hammingNorm, hammingDist, sub_ne_zero]

/-- The quadripartite left-right Cayley construction supplies a bounded-degree uniform
binary linear LTC family. The tester counts one occurrence for each typed vertex. -/
theorem hasGoodBoundedDegreeBinaryLTCFamily_of_leftRightCayley :
    HasGoodBoundedDegreeBinaryLTCFamily := by
  classical
  let r₀ : ℝ := 7 / 8
  obtain ⟨δ₀, hδ₀, hδ₁, κ₀, hκ₀, D₀, hbase⟩ := good_base_code r₀ (by norm_num [r₀])
  let c := κ₀ * δ₀ / (8 + κ₀)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcδ : c < δ₀ := by
    dsimp [c]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  let μ := c / 2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨Δ, hΔ, hD, hfam⟩ := lr_expander_family μ hμ D₀
  obtain ⟨CA, CB, hkA, hkB, hdA, hdB, hagr⟩ := hbase Δ hD
  let κ := (c - μ) / (16 * (Δ + 1))
  have hκ : 0 < κ := by
    dsimp [κ, μ]
    exact div_pos (by linarith) (by positivity)
  let δ := δ₀ ^ 2 * (δ₀ - μ)
  have hδ : 0 < δ := by
    dsimp [δ, μ]
    exact mul_pos (by positivity) (by linarith)
  refine ⟨1/2, δ, κ, Δ * Δ, 4, by norm_num, hδ, hκ, Nat.mul_pos hΔ hΔ, by decide, ?_⟩
  intro N
  obtain ⟨G, hGrp, hFin, hcard, A, hAl, hAr⟩ := hfam N
  let X := G × Fin Δ × Fin Δ
  let T := Fin 2 × Fin 2 × G
  let n := Fintype.card X
  let m := Fintype.card T
  let e := Fintype.equivFin X
  let v := Fintype.equivFin T
  let C := lrCode A A CA CB
  let P := transportCode e C
  have hn : (n : ℝ) = Fintype.card G * Δ * Δ := by
    simp [n, X, Fintype.card_prod, mul_assoc]
  have hm : (m : ℝ) = 4 * Fintype.card G := by
    simp [m, T, Fintype.card_prod]
    ring
  have hN : N ≤ n := by
    apply hcard.trans
    simpa only [n, X, Fintype.card_prod, Fintype.card_fin] using
      Nat.le_mul_of_pos_right (Fintype.card G) (Nat.mul_pos hΔ hΔ)
  have hRate : (1 / 2 : ℝ) * n ≤ Module.finrank (ZMod 2) P := by
    rw [transport_finrank, hn]
    apply (mul_le_mul_of_nonneg_right _ (by positivity)).trans
      (lr_rate A A CA CB r₀ (by norm_num [r₀]) hkA hkB)
    norm_num [r₀]
  have hDist : ∀ x y : P, x ≠ y → δ * n ≤ (hammingDist x.val y.val : ℝ) := by
    intro x y hxy
    let f : X → ZMod 2 := x.val ∘ e
    let g : X → ZMod 2 := y.val ∘ e
    have hf : f ∈ C := x.property
    have hg : g ∈ C := y.property
    have hne : f - g ≠ 0 := by
      intro hz
      exact hxy (Subtype.ext (e.surjective.injective_comp_right (sub_eq_zero.mp hz)))
    have hd := lr_distance A A CA CB δ₀ μ hμ.le hAr hdA hdB (f - g) (C.sub_mem hf hg) hne
    rw [norm_sub_eq_dist] at hd
    simpa only [hn, δ, f, g, Equiv.hammingDist_comp] using hd
  refine ⟨n, m, P, hN, hRate, hDist, ?_⟩
  let S (t : T) := Finset.univ.image (fun ij : Fin Δ × Fin Δ =>
    lrSq A A t.1 t.2.1 t.2.2 ij.1 ij.2)
  let accept (t : T) (f : X → ZMod 2) := lrView A A t.1 t.2.1 t.2.2 f ∈ tensorCode CA CB
  refine uniform_test_transport e v C κ hκ.le S ?_ ?_ accept ?_ ?_ ?_
  · intro t
    exact Finset.card_image_le.trans_eq (by simp [Fintype.card_prod])
  · intro x
    simpa only [S] using lr_test_degree A A x
  · intro t f g hfg
    have he : lrView A A t.1 t.2.1 t.2.2 f = lrView A A t.1 t.2.1 t.2.2 g := by
      funext ij
      exact hfg _ (Finset.mem_image.mpr ⟨ij, Finset.mem_univ _, rfl⟩)
    change lrView A A t.1 t.2.1 t.2.2 f ∈ tensorCode CA CB ↔
      lrView A A t.1 t.2.1 t.2.2 g ∈ tensorCode CA CB
    rw [he]
  · intro f hf t
    simp only [C, lrCode, Submodule.mem_iInf, Submodule.mem_comap] at hf
    exact hf t.1 t.2.1 t.2.2
  · intro f
    obtain ⟨w, hw, hbound⟩ := lr_sound hΔ A A CA CB δ₀ κ₀ μ hκ₀ hδ₁ hμ.le
      hdA hdB hagr hAl hAr f
    refine ⟨w, hw, ?_⟩
    rw [hn, hm, mul_div_assoc]
    exact hbound



end

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
