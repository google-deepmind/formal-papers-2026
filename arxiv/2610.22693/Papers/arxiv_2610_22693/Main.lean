/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.CoefficientRetrieval
public import Papers.arxiv_2610_22693.Monomials
public import Papers.arxiv_2610_22693.Localization
public import Papers.arxiv_2610_22693.MedianSmoothing
public import Papers.arxiv_2610_22693.NetFamily
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Sym.Card

/-!
# Optimal approximation (arXiv:2610.22693v1, Theorem 3.1)

ReLU networks of width `O(N)`, depth `O(L)`, and parameter magnitude `1` approximate the
Hölder ball `𝓗₁^s([0,1]^D)` uniformly at rate `ε_{N,L} = (N² L² log N)^{-s/D}`.

## Differences from the paper's proof

* Grid: `K = K₁ K₂` with `K₁ = ⌊(N² L)^{1/D}⌋` and `K₂ = ⌊(L q)^{1/D}⌋` for every `D`, instead
  of separate choices for `D = 1` and `D ≥ 2`. Then `K₁, K₂ ≤ N² L` and `K^D ≤ N² L² q ≤ (4K)^D`.
* Coefficient times monomial: with `c = (clip_{[-1,1]}(a) + 1)/2`,
  `(2c - 1) u^α = 2 (u, c)^{(α,1)} - (u, c)^{(α,0)}`, so only the statement of Proposition 4.6
  is used (the paper's `φ_prod` uses the multiplication network from its proof and `φ_mon ≥ 0`).
* The monomial networks use depth parameter `⌈5s⌉ L` instead of `⌈5s/D⌉ L`.
* The hypotheses of Propositions 4.7 and 4.8 are checked explicitly (the width constant is at
  least `D + 1`). For `s > 1`, the Hölder bound `|f(x) - f(y)| ≤ D ‖x - y‖_∞` comes from first-order
  Taylor along the segment.
-/


public section

noncomputable section

open ReluNetwork

namespace Papers.arxiv_2610_22693

/-! ### Multi-indices and Taylor expansion -/

/-- Multi-indices of order at most `m`. -/
private def mIdx (D m : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.range (m + 1)).filter fun α ↦ multiIndexOrder α ≤ m

private lemma mem_mIdx {D m : ℕ} {α : Fin D → ℕ} : α ∈ mIdx D m ↔ multiIndexOrder α ≤ m := by
  simp only [mIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have : α j ≤ multiIndexOrder α :=
    Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- There are at most `binom(D + m, m)` multi-indices of order at most `m`. -/
private lemma card_mIdx_le (D m : ℕ) : (mIdx D m).card ≤ (D + m).choose m := by
  obtain ⟨e, he⟩ := exists_multiIndex_injective D m
  have := Fintype.card_le_of_injective (fun α : mIdx D m ↦ e ⟨α.1, mem_mIdx.1 α.2⟩)
    fun a b hab ↦ Subtype.ext (by simpa using he hab)
  simpa using this

/-- The point `p + τ • (x - p)`, `τ ∈ [0, 1]`, of a segment in the cube lies in the cube. -/
private lemma segment_mem_unitCube {D : ℕ} {p x : Fin D → ℝ} (hp : p ∈ unitCube D)
    (hx : x ∈ unitCube D) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    p + τ • (x - p) ∈ unitCube D := by
  have : p + τ • (x - p) = (1 - τ) • p + τ • x := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [this]
  exact (convex_Icc (0 : Fin D → ℝ) 1) hp hx (by linarith [hτ.2]) hτ.1 (by ring)

/-- The restriction of `f` to the segment from `p` to `x`, parametrized by `[0, 1]`, is `C^m`, and
its derivatives are the directional derivatives of `f` along `x - p`. -/
private lemma exists_segment_restrict {D m : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : ContDiffOn ℝ m f (unitCube D)) {p x : Fin D → ℝ} (hp : p ∈ unitCube D)
    (hx : x ∈ unitCube D) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ m g (Set.Icc 0 1) ∧ g 1 = f x ∧
      ∀ k ≤ m, ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin k g (Set.Icc 0 1) t =
        iteratedFDerivWithin ℝ k f (unitCube D) (p + t • (x - p)) (fun _ ↦ x - p) := by
  set S := unitCube D
  set h := x - p with hh
  let A : ℝ →ᴬ[ℝ] (Fin D → ℝ) :=
    { toAffineMap := AffineMap.lineMap p x
      cont := (AffineMap.lineMap_continuous) }
  have hA : ∀ t : ℝ, A t = p + t • h := fun t ↦ by
    -- `A` is `lineMap p x` as a continuous affine map
    change AffineMap.lineMap p x t = _
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hAl : A.contLinear 1 = h := by
    -- the linear part of `A` is that of `lineMap p x`
    change (AffineMap.lineMap p x : ℝ →ᵃ[ℝ] _).linear 1 = h
    rw [AffineMap.lineMap_linear]
    simp [hh]
  set I : Set ℝ := Set.Icc 0 1 with hI
  have hIS : I ⊆ A ⁻¹' S := fun t ht ↦ by
    rw [Set.mem_preimage, hA]
    exact segment_mem_unitCube hp hx ht
  have Hg :=
    ((hf.ftaylorSeriesWithin (uniqueDiffOn_unitCube D)).comp_continuousAffineMap A).mono hIS
  refine ⟨f ∘ A, Hg.contDiffOn, ?_, fun k hk t ht ↦ ?_⟩
  · simp only [Function.comp_apply, hA, one_smul, hh, add_sub_cancel]
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    ← Hg.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk)
      (uniqueDiffOn_Icc zero_lt_one) ht]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ftaylorSeriesWithin]
  rw [hA, hAl]

/-- Taylor's theorem with Lagrange remainder along the segment from `p` to `x` in the cube. -/
private lemma segment_taylor {D m : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : ContDiffOn ℝ m f (unitCube D)) {p x : Fin D → ℝ} (hp : p ∈ unitCube D)
    (hx : x ∈ unitCube D) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, f x =
      ∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ *
          iteratedFDerivWithin ℝ k f (unitCube D) p (fun _ ↦ x - p) +
        (m.factorial : ℝ)⁻¹ *
          iteratedFDerivWithin ℝ m f (unitCube D) (p + τ • (x - p)) (fun _ ↦ x - p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp
  obtain ⟨g, hgc, hx1, hderiv⟩ := exists_segment_restrict hf hp hx
  set I : Set ℝ := Set.Icc 0 1 with hI
  have hI' : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have huI : Set.uIcc (0 : ℝ) 1 = I := Set.uIcc_of_le zero_le_one
  obtain ⟨τ, hτ, hτeq⟩ := taylor_mean_remainder_lagrange (f := g) (x₀ := 0) (x := 1)
    (n := m - 1) zero_ne_one (by rw [huI]; exact hgc.of_le (by exact_mod_cast Nat.sub_le m 1))
    (by
      rw [huI]
      refine (hgc.differentiableOn_iteratedDerivWithin ?_ hI').mono ?_
      · exact_mod_cast Nat.sub_lt hm one_pos
      · intro t ht
        exact Set.Ioo_subset_Icc_self (by simpa [Set.uIoo] using ht))
  have hτI : τ ∈ I := Set.Ioo_subset_Icc_self (by simpa [Set.uIoo] using hτ)
  refine ⟨τ, hτI, ?_⟩
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [huI, taylor_within_apply, hm1] at hτeq
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hsum : ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹ * (1 - 0) ^ k) •
      iteratedDerivWithin k g I 0 = ∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ k f (unitCube D) p (fun _ ↦ x - p) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hderiv k (Finset.mem_range.1 hk).le 0 h0I, zero_smul, add_zero, smul_eq_mul]
    ring
  rw [hsum, hderiv m le_rfl τ hτI, hx1, sub_eq_iff_eq_add] at hτeq
  rw [hτeq]
  simp only [sub_zero, one_pow, mul_one]
  ring

/-- Iterated directional derivatives within the cube along a list of directions. -/
private def alongW {D : ℕ} (S : Set (Fin D → ℝ)) :
    List (Fin D → ℝ) → ((Fin D → ℝ) → ℝ) → (Fin D → ℝ) → ℝ
  | [], g => g
  | v :: vs, g => fun x ↦ fderivWithin ℝ (alongW S vs g) S x v

private lemma cube_mem_closure_interior {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ unitCube D) :
    x ∈ closure (interior (unitCube D)) := by
  have hne : (interior (unitCube D)).Nonempty := by
    refine ⟨fun _ ↦ 1 / 2, ?_⟩
    have hU : IsOpen (Set.univ.pi fun _ : Fin D ↦ Set.Ioo (0 : ℝ) 1) :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hsub : (Set.univ.pi fun _ : Fin D ↦ Set.Ioo (0 : ℝ) 1) ⊆ unitCube D := by
      intro z hz
      exact ⟨fun i ↦ (Set.mem_univ_pi.1 hz i).1.le, fun i ↦ (Set.mem_univ_pi.1 hz i).2.le⟩
    refine interior_maximal hsub hU ?_
    intro i _
    norm_num
  rw [(convex_Icc (𝕜 := ℝ) (0 : Fin D → ℝ) 1).closure_interior_eq_closure_of_nonempty_interior
    hne,
    isClosed_Icc.closure_eq]
  exact hx

private lemma alongW_contDiffOn {D : ℕ} {ls : List (Fin D → ℝ)} {m : ℕ}
    {g : (Fin D → ℝ) → ℝ} (hg : ContDiffOn ℝ (m + ls.length : ℕ) g (unitCube D)) :
    ContDiffOn ℝ m (alongW (unitCube D) ls g) (unitCube D) := by
  induction ls generalizing m with
  | nil => simpa [alongW] using hg
  | cons v ls ih =>
    have h1 := ih (m := m + 1) (by
      simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using hg)
    exact
      (h1.fderivWithin (uniqueDiffOn_unitCube D) (m := m) (by push_cast; exact le_rfl)).clm_apply
        contDiffOn_const

private lemma alongW_ofFn {D k : ℕ} {g : (Fin D → ℝ) → ℝ}
    (hg : ContDiffOn ℝ k g (unitCube D)) {x : Fin D → ℝ} (hx : x ∈ unitCube D)
    (v : Fin k → (Fin D → ℝ)) :
    alongW (unitCube D) (List.ofFn v) g x = iteratedFDerivWithin ℝ k g (unitCube D) x v := by
  induction k generalizing x with
  | zero => simp [alongW]
  | succ k ih =>
    have heq : Set.EqOn (alongW (unitCube D) (List.ofFn fun i : Fin k ↦ v i.succ) g)
        (fun z ↦ iteratedFDerivWithin ℝ k g (unitCube D) z (fun i ↦ v i.succ)) (unitCube D) :=
      fun z hz ↦ ih (hg.of_le (by exact_mod_cast Nat.le_succ k)) hz _
    simp only [List.ofFn_succ, alongW]
    rw [fderivWithin_congr' heq hx,
      fderivWithin_continuousMultilinear_apply_const_apply (uniqueDiffOn_unitCube D x hx)
        ((hg.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self k)
          (uniqueDiffOn_unitCube D)) x hx),
      iteratedFDerivWithin_succ_apply_left]
    rfl

private lemma alongW_perm {D : ℕ} {vs ws : List (Fin D → ℝ)} (hp : vs.Perm ws)
    {g : (Fin D → ℝ) → ℝ} (hg : ContDiffOn ℝ (vs.length : ℕ) g (unitCube D)) :
    ∀ x ∈ unitCube D, alongW (unitCube D) vs g x = alongW (unitCube D) ws g x := by
  induction hp with
  | nil => intro _ _; rfl
  | @cons v l₁ l₂ _ ih =>
    intro x hx
    have := ih (hg.of_le (by simp))
    simp only [alongW]
    rw [fderivWithin_congr' this hx]
  | swap v w ls =>
    intro x hx
    set H := alongW (unitCube D) ls g
    have hl : 2 + ls.length = (w :: v :: ls).length := by simp only [List.length_cons]; omega
    have h2 : ContDiffOn ℝ 2 H (unitCube D) := alongW_contDiffOn (m := 2) (by rw [hl]; exact hg)
    have hfd (z : Fin D → ℝ) : fderivWithin ℝ (fun y ↦ fderivWithin ℝ H (unitCube D) y z)
        (unitCube D) x =
          (fderivWithin ℝ (fderivWithin ℝ H (unitCube D)) (unitCube D) x).flip z := by
      rw [fderivWithin_clm_apply (uniqueDiffOn_unitCube D x hx)
        (((h2.fderivWithin (uniqueDiffOn_unitCube D) (m := 1) (by norm_num)).differentiableOn
          (by norm_num)) x hx) (differentiableWithinAt_const z)]
      simp [ContinuousLinearMap.flip]
    simp only [alongW]
    rw [hfd v, hfd w, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
    exact ContDiffWithinAt.isSymmSndFDerivWithinAt (h2 x hx) (by simp) (uniqueDiffOn_unitCube D)
      (cube_mem_closure_interior hx) hx w v
  | trans h₁₂ _ ih₁ ih₂ =>
    intro x hx
    exact (ih₁ hg x hx).trans (ih₂ (h₁₂.length_eq ▸ hg) x hx)

/-- Number of entries of `w` equal to each coordinate. -/
private def cnt {D k : ℕ} (w : Fin k → Fin D) : Fin D → ℕ :=
  fun j ↦ (Finset.univ.filter fun p : Fin k ↦ w p = j).card

private lemma perm_dirs {D k : ℕ} (w : Fin k → Fin D) :
    (List.ofFn w).Perm (multiIndexDirs (cnt w)) := by
  rw [List.perm_iff_count]
  intro j
  simp [multiIndexDirs, List.count_flatMap, List.count_ofFn, List.count_replicate, cnt,
    Function.comp_def, ← List.ofFn_eq_map, List.sum_ofFn]

private lemma card_cnt_mul {D i : ℕ} (s : Fin D → ℕ)
    (hs : ∑ j : Fin D, s j = i) : (Finset.univ.filter fun w : Fin i → Fin D ↦
      cnt w = s).card * ∏ j : Fin D, (s j).factorial = i.factorial := by
  induction i generalizing s with
  | zero =>
    obtain rfl : s = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hs.le)
    simp [show ∀ w : Fin 0 → Fin D, cnt w = 0 from fun _ ↦ rfl]
  | succ i ih =>
    let S := Finset.univ.filter fun w : Fin (i + 1) → Fin D ↦ cnt w = s
    have hcs (w : Fin (i + 1) → Fin D) j : cnt w j =
        cnt (w ∘ Fin.succ) j + if w 0 = j then 1 else 0 := by
      simp only [cnt, Function.comp_apply, Finset.card_filter, Fin.sum_univ_succ]; omega
    have hterm (j₀ : Fin D) :
        (S.filter fun w ↦ w 0 = j₀).card * ∏ j, (s j).factorial = s j₀ * i.factorial := by
      rcases Nat.eq_zero_or_pos (s j₀) with hsj | hsj
      · rw [Finset.filter_eq_empty_iff.mpr fun w hw h0 ↦ by
          have := congrFun (Finset.mem_filter.mp hw).2 j₀
          have : 0 < cnt w j₀ := Finset.card_pos.mpr ⟨0, by simp [h0]⟩; omega]; simp [hsj]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hsj.ne'; let s' := Function.update s j₀ m
        have hs' : ∑ j, s' j = i := by
          have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j₀)
          rw [Finset.sum_update_of_mem (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
          omega
        have hbij : (S.filter fun w ↦ w 0 = j₀).card =
            (Finset.univ.filter fun u : Fin i → Fin D ↦ cnt u = s').card :=
          Finset.card_bij' (fun w _ ↦ w ∘ Fin.succ) (fun u _ ↦ Fin.cons j₀ u)
            (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ by
              have hj := congrFun (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 j
              rw [hcs, (Finset.mem_filter.mp hw).2] at hj
              by_cases h : j₀ = j <;> simp_all [s', Function.update]; omega⟩)
            (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              funext fun j ↦ by
                rw [hcs, show Fin.cons j₀ u ∘ Fin.succ = u from rfl, Fin.cons_zero,
                  (Finset.mem_filter.mp hu).2]
                by_cases h : j = j₀ <;> simp [s', hm, h, Ne.symm]⟩, rfl⟩)
            (fun w hw ↦ funext <| Fin.cases (Finset.mem_filter.mp hw).2.symm fun _ ↦ rfl)
            fun _ _ ↦ rfl
        have hprod : ∏ j, (s j).factorial = (m + 1) * ∏ j, (s' j).factorial := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hm,
            show s' j₀ = m from Function.update_self _ _ _, Nat.factorial_succ,
            Finset.prod_congr rfl fun j hj ↦ congrArg Nat.factorial
              (Function.update_of_ne (Finset.mem_erase.mp hj).1 m s).symm]; ring
        rw [hbij, hprod, mul_comm (m + 1), ← mul_assoc, ih s' hs', hm, Nat.succ_eq_add_one,
          mul_comm]
    rw [show S.card = ∑ j₀, (S.filter fun w ↦ w 0 = j₀).card by
      simpa [S] using Finset.card_eq_sum_card_fiberwise (s := S) (f := fun w ↦ w 0)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.sum_mul,
      Finset.sum_congr rfl fun j₀ _ ↦ hterm j₀, ← Finset.sum_mul, hs, ← Nat.factorial_succ]

/-- The `k`-th derivative along `h` as a sum over direction words `w`, grouped by their counts. -/
private lemma iteratedFDerivWithin_eq_sum_cnt {D k : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hfk : ContDiffOn ℝ k f (unitCube D)) {y : Fin D → ℝ} (hy : y ∈ unitCube D)
    (h : Fin D → ℝ) :
    iteratedFDerivWithin ℝ k f (unitCube D) y (fun _ ↦ h) = ∑ w : Fin k → Fin D,
      multiIndexPartial (cnt w) f (unitCube D) y * monomial (cnt w) h := by
  let e : Fin D → (Fin D → ℝ) := fun j ↦ Pi.single j 1
  let M := (iteratedFDerivWithin ℝ k f (unitCube D) y).toMultilinearMap
  have hpart (w : Fin k → Fin D) : iteratedFDerivWithin ℝ k f (unitCube D) y (fun p ↦ e (w p)) =
      multiIndexPartial (cnt w) f (unitCube D) y := by
    have hp := (perm_dirs w).map e
    have hlen : (multiIndexDirs (cnt w)).length = k := by
      simpa using (perm_dirs w).length_eq.symm
    rw [← alongW_ofFn hfk hy, multiIndexPartial,
      ← alongW_ofFn (by rw [hlen]; exact hfk) hy]
    have h1 : List.ofFn (fun p ↦ e (w p)) = List.map e (List.ofFn w) := by
      rw [List.map_ofFn]; rfl
    have h2 : List.ofFn (fun r ↦ Pi.single ((multiIndexDirs (cnt w)).get r) (1 : ℝ)) =
        List.map e (multiIndexDirs (cnt w)) := by
      conv_rhs => rw [← List.ofFn_get (multiIndexDirs (cnt w))]
      rw [List.map_ofFn]; rfl
    rw [h1, h2]
    exact alongW_perm hp (by simpa using hfk) y hy
  conv_lhs => rw [show (fun _ : Fin k ↦ h) = fun _ ↦ ∑ j : Fin D, h j • e j from
    funext fun _ ↦ by ext j; simp [e, Finset.sum_apply, Pi.single_apply]]
  -- the `k`-th derivative at `y` is the multilinear map `M`
  change M _ = _
  rw [M.map_sum_finset, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [M.map_smul_univ, smul_eq_mul, mul_comm]
  congr 1
  · exact hpart w
  · simpa [Finset.prod_const, cnt, monomial] using (Finset.prod_fiberwise_of_maps_to'
      (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ) (g := w)
      (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ h j)).symm

/-- Expansion of `D^k f(y)[h, …, h] / k!` into multi-index partial derivatives (uses the
symmetry of iterated derivatives of `C^n` functions on the cube). -/
private lemma iteratedFDerivWithin_expand {D n k : ℕ} (_hD : 1 ≤ D) {f : (Fin D → ℝ) → ℝ}
    (hf : ContDiffOn ℝ n f (unitCube D)) (hk : k ≤ n) {y : Fin D → ℝ} (hy : y ∈ unitCube D)
    (h : Fin D → ℝ) :
    (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k f (unitCube D) y (fun _ ↦ h) =
      ∑ α ∈ (mIdx D k).filter (fun α ↦ multiIndexOrder α = k),
        multiIndexPartial α f (unitCube D) y / multiIndexFactorial α * monomial α h := by
  have hfk : ContDiffOn ℝ k f (unitCube D) := hf.of_le (by exact_mod_cast hk)
  have hsum_w := iteratedFDerivWithin_eq_sum_cnt hfk hy h
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin k → Fin D)), cnt w ∈
      (mIdx D k).filter fun α ↦ multiIndexOrder α = k := fun w _ ↦ by
    have hcw : multiIndexOrder (cnt w) = k := by
      simp only [multiIndexOrder, cnt, Finset.card_filter]; rw [Finset.sum_comm]; simp
    exact Finset.mem_filter.mpr ⟨mem_mIdx.mpr hcw.le, hcw⟩
  rw [hsum_w, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hc : ((Finset.univ.filter fun w : Fin k → Fin D ↦ cnt w = α).card : ℝ) *
      (multiIndexFactorial α : ℝ) = k.factorial := by
    rw [multiIndexFactorial]
    exact_mod_cast card_cnt_mul α (Finset.mem_filter.mp hα).2
  rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]), Finset.sum_const,
    nsmul_eq_mul]
  have hF : (multiIndexFactorial α : ℝ) ≠ 0 := by
    rw [multiIndexFactorial]
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.factorial_ne_zero _
  have hcard : ((Finset.univ.filter fun w : Fin k → Fin D ↦ cnt w = α).card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact Nat.factorial_ne_zero k (by exact_mod_cast hc.symm)
  rw [← hc]
  field_simp

private lemma abs_monomial_le_norm {D : ℕ} (α : Fin D → ℕ) (h : Fin D → ℝ) :
    |monomial α h| ≤ ‖h‖ ^ multiIndexOrder α := by
  rw [monomial, Finset.abs_prod, multiIndexOrder, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm h j) _

/-- The Taylor polynomial regrouped by order. -/
private lemma taylor_poly_group {D m : ℕ} (hD : 1 ≤ D) {f : (Fin D → ℝ) → ℝ}
    (hfc : ContDiffOn ℝ m f (unitCube D)) {p : Fin D → ℝ} (hp : p ∈ unitCube D)
    (h : Fin D → ℝ) :
    ∑ α ∈ mIdx D m, multiIndexPartial α f (unitCube D) p / multiIndexFactorial α *
      monomial α h = ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ k f (unitCube D) p (fun _ ↦ h) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := multiIndexOrder) (t := Finset.range (m + 1))
    (fun α hα ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (mem_mIdx.1 hα)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [iteratedFDerivWithin_expand hD hfc hk' hp h]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext α
  simp only [Finset.mem_filter, mem_mIdx]
  constructor
  · rintro ⟨_, rfl⟩; exact ⟨le_rfl, rfl⟩
  · rintro ⟨_, rfl⟩; exact ⟨hk', rfl⟩

/-- One top-order term of the Taylor remainder is bounded by `‖h‖ ^ s`. -/
private lemma abs_taylor_term_le {s : ℝ} {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) (hsm : 0 < s - ((⌈s⌉₊ - 1 : ℕ) : ℝ))
    {α : Fin D → ℕ} (hαo : multiIndexOrder α = ⌈s⌉₊ - 1) {ξ p h : Fin D → ℝ}
    (hξm : ξ ∈ unitCube D) (hp : p ∈ unitCube D) (hξp : ‖ξ - p‖ ≤ ‖h‖) :
    |multiIndexPartial α f (unitCube D) ξ / multiIndexFactorial α * monomial α h -
      multiIndexPartial α f (unitCube D) p / multiIndexFactorial α * monomial α h| ≤
        ‖h‖ ^ s := by
  set m := ⌈s⌉₊ - 1
  rw [← sub_mul, ← sub_div, abs_mul, abs_div]
  have hF : (1 : ℝ) ≤ multiIndexFactorial α := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.factorial_ne_zero _)
  have hdiff : |multiIndexPartial α f (unitCube D) ξ - multiIndexPartial α f (unitCube D) p| ≤
      ‖h‖ ^ (s - m) := by
    by_cases hξp' : ξ = p
    · rw [hξp', sub_self, abs_zero]; positivity
    · have := holder_of_mem_holderClass hf α hαo ξ hξm p hp hξp'
      have hpos : 0 < ‖ξ - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hξp')
      rw [div_le_one (Real.rpow_pos_of_pos hpos _)] at this
      exact this.trans (Real.rpow_le_rpow (norm_nonneg _) hξp hsm.le)
  have hmon : |monomial α h| ≤ ‖h‖ ^ (m : ℝ) := by
    rw [Real.rpow_natCast, ← hαo]; exact abs_monomial_le_norm α h
  rw [abs_of_pos (by linarith : (0 : ℝ) < multiIndexFactorial α)]
  calc _ ≤ ‖h‖ ^ (s - m) * ‖h‖ ^ (m : ℝ) := by
        gcongr
        exact div_le_self (abs_nonneg _) hF |>.trans hdiff
    _ = ‖h‖ ^ s := by
        rw [← Real.rpow_add' (norm_nonneg _) (by linarith)]; ring_nf

/-- Multivariate Taylor theorem with Hölder remainder for `𝓗₁^s([0,1]^D)`. -/
private lemma taylor_holderClass (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) ∧
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1, ∀ p ∈ unitCube D, ∀ x ∈ unitCube D,
        |f x - ∑ α ∈ mIdx D (⌈s⌉₊ - 1), multiIndexPartial α f (unitCube D) p /
            multiIndexFactorial α * monomial α (x - p)| ≤ C * ‖x - p‖ ^ s := by
  set m := ⌈s⌉₊ - 1 with hm
  refine ⟨(mIdx D m).card, by positivity, by exact_mod_cast card_mIdx_le D m,
    fun f hf p hp x hx ↦ ?_⟩
  have hfc : ContDiffOn ℝ m f (unitCube D) :=
    contDiffOn_of_mem_holderClass hf
  obtain ⟨τ, hτ, hfx⟩ := segment_taylor hfc hp hx
  set h := x - p with hh
  set ξ := p + τ • h with hξ
  have hξm : ξ ∈ unitCube D := segment_mem_unitCube hp hx hτ
  have hgroup := taylor_poly_group hD hfc hp h
  rw [hgroup, Finset.sum_range_succ, hfx, iteratedFDerivWithin_expand hD hfc le_rfl hξm h,
    iteratedFDerivWithin_expand hD hfc le_rfl hp h, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  have hsm : 0 < s - m := by
    have h1 : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : ((⌈s⌉₊ - 1 : ℕ) : ℝ) = (⌈s⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hm, this]
    linarith [Nat.ceil_lt_add_one hs.le]
  have hξp : ‖ξ - p‖ ≤ ‖h‖ := by
    rw [hξ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (‖h‖ ^ s) fun α hα ↦ ?_).trans ?_
  · exact abs_taylor_term_le hf hsm (Finset.mem_filter.1 hα).2 hξm hp hξp
  · rw [nsmul_eq_mul]
    gcongr
    exact Finset.filter_subset _ _

/-! ### The stages of the construction -/

/-- Clipped and shifted coefficient `(clip_{[-1,1]}(t) + 1) / 2 ∈ [0, 1]`. -/
private def cs (t : ℝ) : ℝ := (clip (-1) 1 t + 1) / 2

private lemma order_snoc {D : ℕ} (α : Fin D → ℕ) (t : ℕ) :
    multiIndexOrder (Fin.snoc (α := fun _ ↦ ℕ) α t) = multiIndexOrder α + t := by
  simp [multiIndexOrder, Fin.sum_univ_castSucc]

private lemma monomial_snoc {D : ℕ} (α : Fin D → ℕ) (t : ℕ) (u : Fin D → ℝ) (c : ℝ) :
    monomial (Fin.snoc (α := fun _ ↦ ℕ) α t) (Fin.snoc (α := fun _ ↦ ℝ) u c) =
      monomial α u * c ^ t := by
  simp [monomial, Fin.prod_univ_castSucc]

/-- Networks approximating the monomials `x^α · t^τ`, `τ ≤ 1`, on `[0, 1]^(D+1)`. -/
private lemma exists_monomial_nets {D k c N L : ℕ} (hk1 : 1 ≤ k) (hN : 2 ≤ N)
    (hL' : 1 ≤ c * L) (α : Fin D → ℕ) :
    ∃ M : ℕ → (Fin (D + 1) → ℝ) → Fin 1 → ℝ,
      multiIndexOrder α ≤ k - 1 → ∀ t ≤ 1, IsNet N L (D + 7 + 4 * k * c) (M t) ∧
        ∀ w ∈ unitCube (D + 1), |M t w 0 - monomial (Fin.snoc (α := fun _ ↦ ℕ) α t) w| ≤
          3 * k * ((N : ℝ) ^ (c * L))⁻¹ := by
  set am := D + 7 + 4 * k * c with ham
  by_cases hα : multiIndexOrder α ≤ k - 1
  · have h := fun t : ℕ ↦ fun ht : t ≤ 1 ↦ monomialApprox (D := D + 1) (k := k) (by omega)
      hk1 hN hL' (Fin.snoc (α := fun _ ↦ ℕ) α t) (by rw [order_snoc]; omega)
    choose! M hM hMb using h
    refine ⟨M, fun _ t ht ↦ ⟨?_, fun w hw ↦ (hMb t ht w hw).2⟩⟩
    unfold IsNet
    have h7 : D + 7 ≤ am := by omega
    have h4 : 4 * k * c ≤ am := by omega
    refine fnnClass_le (by nlinarith) (by nlinarith) ?_ (by nlinarith) (by
      have : (1 : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * N)
      exact this) (hM t ht)
    exact_mod_cast (by nlinarith : 4 * N ≤ am * N)
  · exact ⟨fun _ _ _ ↦ 0, fun h ↦ absurd h hα⟩

private lemma abs_affComb_sub_le {a b m c ε : ℝ} (e1 : |a - m * c| ≤ ε) (e0 : |b - m| ≤ ε) :
    |2 * a + -1 * b - (2 * c - 1) * m| ≤ 3 * ε := by
  calc |2 * a + -1 * b - (2 * c - 1) * m| = |2 * (a - m * c) - (b - m)| := by ring_nf
    _ ≤ 2 * ε + ε := by
        refine (abs_sub _ _).trans (add_le_add ?_ e0)
        rw [abs_mul, abs_two]
        linarith
    _ = 3 * ε := by ring

private lemma polyBd_card_mIdx {m : ℕ} {G : ℕ → ℕ} (hGp : PolyBd G) :
    PolyBd fun D ↦ (mIdx D m).card * G D + (mIdx D m).card + 1 := by
  refine PolyBd.of_le (G := fun D ↦ (D + m).choose m * G D + (D + m).choose m + 1) ?_
    fun D _ ↦ ?_
  · exact ((PolyBd.choose _).mul hGp).add (PolyBd.choose _) |>.add (PolyBd.const 1)
  · have := card_mIdx_le D m
    gcongr

/-- The coordinate selection `(z_1, …, z_D, z_{D+i})` of `z : Fin (D + n) → ℝ`. -/
private def selMap (D n : ℕ) (i : Fin n) : Fin (D + 1) → Fin (D + n) :=
  Fin.snoc (α := fun _ ↦ Fin (D + n)) (fun j ↦ Fin.castAdd n j) (Fin.natAdd D i)

private lemma comp_selMap {D n : ℕ} (z : Fin (D + n) → ℝ) (i : Fin n) :
    z ∘ selMap D n i = Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ z (Fin.castAdd n j))
      (z (Fin.natAdd D i)) := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [selMap]

/-- The error estimate of `sumNet`. -/
private lemma sumNet_error {D n m : ℕ} {ε : ℝ}
    (M : (Fin D → ℕ) → ℕ → (Fin (D + 1) → ℝ) → Fin 1 → ℝ)
    (hM : ∀ α, multiIndexOrder α ≤ m → ∀ t ≤ 1, ∀ w ∈ unitCube (D + 1),
      |M α t w 0 - monomial (Fin.snoc (α := fun _ ↦ ℕ) α t) w| ≤ ε)
    (e : (Fin D → ℕ) → Fin n) (z : Fin (D + n) → ℝ)
    (hu : ∀ j, z (Fin.castAdd n j) ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ α ∈ mIdx D m, z (Fin.natAdd D (e α)) ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ α ∈ mIdx D m, ((2 : ℝ) • M α 1 (z ∘ selMap D n (e α)) +
        (-1 : ℝ) • M α 0 (z ∘ selMap D n (e α)) + fun _ ↦ 0 : Fin 1 → ℝ)) 0 -
      ∑ α ∈ mIdx D m,
        (2 * z (Fin.natAdd D (e α)) - 1) * monomial α (fun j ↦ z (Fin.castAdd n j))| ≤
      (mIdx D m).card * (3 * ε) := by
  have hw : ∀ α ∈ mIdx D m, z ∘ selMap D n (e α) ∈ unitCube (D + 1) := by
    intro α hα
    rw [comp_selMap]
    constructor <;> intro j <;> refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
      simp [(hu _).1, (hu _).2, (hc _ hα).1, (hc _ hα).2]
  simp only [Finset.sum_apply]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α hα ↦ ?_
  have hα' := mem_mIdx.1 hα
  have e1 := hM α hα' 1 le_rfl _ (hw α hα)
  have e0 := hM α hα' 0 (by norm_num) _ (hw α hα)
  rw [comp_selMap, monomial_snoc] at e1 e0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, pow_one, pow_zero,
    mul_one] at e1 e0 ⊢
  rw [comp_selMap]
  exact abs_affComb_sub_le e1 e0

/-- Sum of the products of shifted coefficients and monomials. -/
private lemma sumNet (s : ℝ) (hs : 0 < s) :
    ∃ a : ℕ → ℕ, PolyBd a ∧ ∀ D : ℕ, 1 ≤ D → 1 ≤ a D ∧
      ∀ N L n : ℕ, 2 ≤ N → 1 ≤ L → ∀ e : (Fin D → ℕ) → Fin n,
      ∃ Ψ : (Fin (D + n) → ℝ) → Fin 1 → ℝ, IsNet N L (a D) Ψ ∧
        ∀ z : Fin (D + n) → ℝ, (∀ j, z (Fin.castAdd n j) ∈ Set.Icc (0 : ℝ) 1) →
          (∀ α ∈ mIdx D (⌈s⌉₊ - 1), z (Fin.natAdd D (e α)) ∈ Set.Icc (0 : ℝ) 1) →
          |Ψ z 0 - ∑ α ∈ mIdx D (⌈s⌉₊ - 1),
              (2 * z (Fin.natAdd D (e α)) - 1) * monomial α (fun j ↦ z (Fin.castAdd n j))| ≤
            (mIdx D (⌈s⌉₊ - 1)).card * (9 * ⌈s⌉₊ * ((N : ℝ) ^ (⌈5 * s⌉₊ * L))⁻¹) := by
  set k := ⌈s⌉₊ with hk
  set c₅ := ⌈5 * s⌉₊ with hc₅
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc1 : 1 ≤ c₅ := Nat.one_le_iff_ne_zero.2 (by positivity)
  set G : ℕ → ℕ := fun D ↦ 2 * (2 * (1 + (D + 1) + (D + 7 + 4 * k * c₅) + (D + 1) + 1 + 1) + 4)
    with hG
  have hGp : PolyBd G := by
    repeat' first | exact PolyBd.const _ | exact PolyBd.id | apply PolyBd.add | apply PolyBd.mul
  refine ⟨fun D ↦ (mIdx D (k - 1)).card * G D + (mIdx D (k - 1)).card + 1,
    polyBd_card_mIdx hGp, fun D hD ↦ ?_⟩
  set am := D + 7 + 4 * k * c₅ with ham
  set ap := 1 + (D + 1) + am + (D + 1) + 1 + 1 with hap
  set ag := 2 * (ap + ap + 1 + 2 + 1) with hag
  have hGD : G D = ag := by rw [hG, hag]; ring
  refine ⟨Nat.le_add_left _ _, ?_⟩
  simp only [hGD]
  intro N L n hN hL e
  set ε : ℝ := 3 * k * ((N : ℝ) ^ (c₅ * L))⁻¹ with hε
  have hL' : 1 ≤ c₅ * L := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- monomial networks
  have hmon := fun α : Fin D → ℕ ↦ exists_monomial_nets (c := c₅) hk1 hN hL' α
  simp only [← ham, ← hε] at hmon
  choose M hM using hmon
  -- the selection maps
  let π : (Fin D → ℕ) → Fin (D + 1) → Fin (D + n) := fun α ↦ selMap D n (e α)
  let g : (Fin D → ℕ) → (Fin (D + n) → ℝ) → Fin 1 → ℝ := fun α z ↦
    (2 : ℝ) • M α 1 (z ∘ π α) + (-1 : ℝ) • M α 0 (z ∘ π α) + fun _ ↦ 0
  have hg : ∀ α ∈ mIdx D (k - 1), IsNet N L ag (g α) := by
    intro α hα
    rw [mem_mIdx] at hα
    have h1 := (hM α hα 1 le_rfl).1.precomp hN hL (by omega) (π α)
    have h0 := (hM α hα 0 (by norm_num)).1.precomp hN hL (by omega) (π α)
    exact IsNet.affComb (M := 2) hN hL (by omega) (by omega) h1 h0 2 (-1) 0
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun z ↦ ∑ α ∈ mIdx D (k - 1), g α z,
    IsNet.sum hN hL (by omega) _ ⟨0, mem_mIdx.2 (by simp [multiIndexOrder])⟩ g hg, ?_⟩
  intro z hu hc
  exact (sumNet_error M (fun α hα t ht ↦ (hM α hα t ht).2) e z hu hc).trans_eq
    (by rw [hε]; ring)

private lemma abs_clip_sub_le {t c : ℝ} (hc : |c| ≤ 1) : |clip (-1) 1 t - c| ≤ |t - c| := by
  rw [abs_le] at hc
  unfold clip
  rcases le_total t (-1) with h | h
  · rw [max_eq_right h, min_eq_left (by norm_num)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left h]
    rcases le_total t 1 with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma cs_mem (t : ℝ) : cs t ∈ Set.Icc (0 : ℝ) 1 := by
  have := clip_mem t
  unfold cs
  constructor <;> linarith [this.1, this.2]

/-- Cells of the grid away from the trifling region. -/
private lemma grid_cell {D K : ℕ} (hK : 1 ≤ K) {δ : ℝ} {x : Fin D → ℝ} (hx : x ∈ unitCube D)
    (hxΩ : x ∉ triflingRegion D K δ) (j : Fin D) :
    ∃ k < K, x j ∈ Set.Icc ((k : ℝ) / K)
      (((k : ℝ) + 1) / K - δ * (if k + 2 ≤ K then 1 else 0)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h0 : 0 ≤ x j := hx.1 j
  have h1 : x j ≤ 1 := hx.2 j
  set k₀ := ⌊(K : ℝ) * x j⌋₊ with hk₀
  have hlo : (k₀ : ℝ) ≤ K * x j := Nat.floor_le (by positivity)
  have hhi : (K : ℝ) * x j < k₀ + 1 := Nat.lt_floor_add_one _
  by_cases hk : k₀ + 2 ≤ K
  · refine ⟨k₀, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hK0]; linarith
    · simp only [hk, ↓reduceIte, mul_one]
      by_contra hcon
      replace hcon := lt_of_not_ge hcon
      apply hxΩ
      refine ⟨hx, j, k₀ + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; rw [lt_div_iff₀ hK0]; linarith
  · refine ⟨K - 1, by omega, ?_, ?_⟩
    · have hk' : ((K - 1 : ℕ) : ℝ) ≤ k₀ := by exact_mod_cast (by omega : K - 1 ≤ k₀)
      rw [div_le_iff₀ hK0]; linarith
    · have hn : ¬ (K - 1 + 2 ≤ K) := by omega
      simp only [hn, ↓reduceIte]
      rw [mul_zero, sub_zero, Nat.cast_sub hK, Nat.cast_one, sub_add_cancel,
        div_self hK0.ne']
      exact h1

private lemma gridPoint_mem {D K : ℕ} (β : Fin D → Fin K) : gridPoint β ∈ unitCube D := by
  constructor <;> intro j <;> simp only [gridPoint, Pi.zero_apply, Pi.one_apply]
  · positivity
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · simp [hK]
    · rw [div_le_one (by exact_mod_cast hK)]
      exact_mod_cast (β j).2.le

private lemma rpow_neg_le_inv {K r : ℕ} {c : ℝ} (hc : 1 ≤ c) (hcK : c ≤ K) (hr : 2 ≤ r) :
    ((K : ℝ)) ^ (-(r : ℝ)) ≤ 1 / (c * K) := by
  have hK1 : (1 : ℝ) ≤ K := hc.trans hcK
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  apply inv_anti₀ (by positivity)
  calc c * K ≤ (K : ℝ) * K := by gcongr
    _ = (K : ℝ) ^ 2 := by ring
    _ ≤ (K : ℝ) ^ r := pow_le_pow_right₀ hK1 hr

/-- The identity as a scalar network. -/
private lemma isNet_id1 {N L : ℕ} (hN2 : 2 ≤ N) (hL : 1 ≤ L) :
    IsNet N L 2 (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ (fun t : ℝ ↦ 1 * t) (x 0)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h := exists_fnnClass_amplification hN2 (le_refl (1 : ℝ))
  rw [Real.logb_one, Nat.ceil_zero, add_zero] at h
  refine IsNet.scalar (a := 2) hN2 (by norm_num) h (by omega) (by omega) ?_ ?_
  · push_cast; linarith
  · norm_num; linarith

/-- `t ↦ t - S t` as a scalar network. -/
private lemma isNet_sub_self {N L A₂ : ℕ} {S : ℝ → ℝ} (hN2 : 2 ≤ N) (hL : 1 ≤ L) (hA₂ : 0 < A₂)
    (hSn : IsNet N L A₂ (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ S (x 0))) :
    IsNet N L (2 * (2 + A₂ + 1 + 1 + 1))
      (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ (fun t ↦ t - S t) (x 0)) := by
  have h := IsNet.affComb (M := 1) hN2 hL (by norm_num) hA₂ (isNet_id1 hN2 hL) hSn 1 (-1) 0
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  funext x i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The shifted clip `cs` as a scalar network. -/
private lemma isNet_cs1 {N L : ℕ} (hN2 : 2 ≤ N) (hL : 1 ≤ L) :
    IsNet N L (2 * (2 + 2 + 1 + 1 + 1)) (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ cs (x 0)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hcl : IsNet N L 2 (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ clip (-1) 1 (x 0)) := by
    have h := exists_fnnClass_clip (show (-1 : ℝ) ≤ 1 by norm_num)
    rw [show max (1 : ℝ) (max |(-1 : ℝ)| |1|) = 1 by norm_num] at h
    refine IsNet.scalar hN2 (by norm_num) h (by omega) (by omega) ?_ le_rfl
    push_cast; linarith
  have h := IsNet.affComb (M := 1) hN2 hL (by norm_num) (by norm_num) hcl hcl (1 / 2) 0 (1 / 2)
    (by norm_num [abs_of_pos]) (by norm_num) (by norm_num [abs_of_pos])
  convert h using 1
  funext x i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cs]
  ring

/-- The coefficient network of Lemma 5.6 is a network of size `n * A₀`. -/
private lemma isNet_of_coef {D n A₀ N L : ℕ} (hA₀ : 0 < A₀) (hn1 : 1 ≤ n) (hN2 : 2 ≤ N)
    {φ : (Fin D → ℝ) → Fin n → ℝ}
    (hφ : φ ∈ fnnClass D n (n * A₀ * N) (A₀ * L) ((A₀ * N : ℕ) : ℝ)) :
    IsNet N L (n * A₀) φ := by
  refine fnnClass_le le_rfl ?_ ?_ ?_ ?_ hφ
  · rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hn1
  · exact_mod_cast (show A₀ * N ≤ n * A₀ * N by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hn1)
  · rw [mul_assoc, mul_comm 2]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- A point in the `k`-th cell, minus the left end point of the cell. -/
private lemma sub_gridPoint_mem {D K : ℕ} (hK1 : 1 ≤ K) (β : Fin D → Fin K) (j : Fin D)
    {δ : ℝ} (hδ0 : 0 ≤ δ) {t : ℝ}
    (h : t ∈ Set.Icc (((β j : ℕ) : ℝ) / K)
      ((((β j : ℕ) : ℝ) + 1) / K - δ * (if (β j : ℕ) + 2 ≤ K then 1 else 0))) :
    t - gridPoint β j ∈ Set.Icc (0 : ℝ) (1 / (K : ℕ)) := by
  simp only [gridPoint, Set.mem_Icc] at h ⊢
  have hK0 : (0 : ℝ) < ((K : ℕ) : ℝ) := by exact_mod_cast hK1
  have hi : 0 ≤ δ * (if (β j : ℕ) + 2 ≤ K then (1 : ℝ) else 0) := by positivity
  constructor
  · linarith
  · rw [one_div]
    have : (((β j : ℕ) : ℝ) + 1) / K = (β j : ℕ) / K + (K : ℝ)⁻¹ := by field_simp
    linarith

/-- Normalized partial derivatives of `f ∈ 𝓗₁^s` are bounded by one. -/
private lemma abs_coef_le_one {s : ℝ} {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) {α : Fin D → ℕ}
    (hα : multiIndexOrder α ≤ ⌈s⌉₊ - 1) {y : Fin D → ℝ} (hy : y ∈ unitCube D) :
    |multiIndexPartial α f (unitCube D) y / multiIndexFactorial α| ≤ 1 := by
  have hp := abs_partial_le_of_mem_holderClass hf α hα y hy
  have hF : (1 : ℝ) ≤ multiIndexFactorial α := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.factorial_ne_zero _)
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < multiIndexFactorial α)]
  exact div_le_one_of_le₀ (hp.trans hF) (by linarith)

/-- The clipped and shifted coefficients approximate the normalized partial derivatives. -/
private lemma coef_bound {s : ℝ} {D K n : ℕ} {C₁ : ℝ} {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) {α : Fin D → ℕ}
    (hα' : multiIndexOrder α ≤ ⌈s⌉₊ - 1) {φc : (Fin D → ℝ) → Fin n → ℝ}
    {e₀ : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1} → Fin n} {β : Fin D → Fin K}
    (hφce : ∀ (α : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1}) (β : Fin D → Fin K),
      |φc (gridPoint β) (e₀ α) - multiIndexPartial α.1 f (unitCube D) (gridPoint β) /
        multiIndexFactorial α.1| ≤ C₁ * (K : ℝ) ^ (-(s - multiIndexOrder α.1))) :
    cs (φc (gridPoint β) (e₀ ⟨α, hα'⟩)) ∈ Set.Icc (0 : ℝ) 1 ∧
      |(2 * cs (φc (gridPoint β) (e₀ ⟨α, hα'⟩)) - 1) -
          multiIndexPartial α f (unitCube D) (gridPoint β) / multiIndexFactorial α| ≤
        max C₁ 0 * (K : ℝ) ^ (-(s - multiIndexOrder α)) := by
  refine ⟨cs_mem _, ?_⟩
  have h2 : 2 * cs (φc (gridPoint β) (e₀ ⟨α, hα'⟩)) - 1 =
      clip (-1) 1 (φc (gridPoint β) (e₀ ⟨α, hα'⟩)) := by unfold cs; ring
  rw [h2]
  refine (abs_clip_sub_le (abs_coef_le_one hf hα' (gridPoint_mem β))).trans
    ((hφce ⟨α, hα'⟩ β).trans ?_)
  gcongr
  exact le_max_left _ _

/-- The network `x ↦ (x - S(x), cs(φc(S(x))))` assembled from the localization network `S` and the
coefficient network `φc`. -/
private lemma assembleNet {D n N L A₁ A₂ : ℕ} (hD : 1 ≤ D) (hn1 : 1 ≤ n) (hN2 : 2 ≤ N)
    (hL : 1 ≤ L) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) {S : ℝ → ℝ}
    (hS : S ∈ scalarFnnClass (A₂ * N) (A₂ * L) ((A₂ * N : ℕ) : ℝ))
    {φc : (Fin D → ℝ) → Fin n → ℝ} (hφc : IsNet N L A₁ φc) :
    ∃ Φ : (Fin D → ℝ) → Fin (D + n) → ℝ,
      IsNet N L (2 * (D * (2 * (2 + A₂ + 1 + 1 + 1)) + D * A₂ + D + D) +
        2 * (D * 2 + (A₁ + n * (2 * (2 + 2 + 1 + 1 + 1)) + n + n + 1) + D + n) + (D + D) +
        (D + n) + 1) Φ ∧
      ∀ x, Φ x = Fin.append (fun j ↦ x j - S (x j)) (fun i ↦ cs (φc (fun j ↦ S (x j)) i)) := by
  have hSn : IsNet N L A₂ (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ S (x 0)) :=
    IsNet.scalar hN2 hA₂ hS le_rfl le_rfl le_rfl
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by positivity) : 1 ≤ A₂ * N))
  have hid := isNet_id1 hN2 hL
  have hU := isNet_sub_self hN2 hL hA₂ hSn
  have hcs := isNet_cs1 hN2 hL
  have hUc := IsNet.coordwise (g := fun t ↦ t - S t) hN2 (by omega) hU D hD
  have hSc := IsNet.coordwise (g := S) hN2 hA₂ hSn D hD
  have hΦ₁ := IsNet.par (d := D) hN2 hL (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_pos (by omega) hA₂) hUc hSc id id Function.injective_id Function.injective_id
  have hCS := IsNet.coordwise (a := 2 * (2 + 2 + 1 + 1 + 1)) (g := cs) hN2 (by norm_num) hcs
    n hn1
  have hco := IsNet.comp hN2 hL hA₁ (Nat.mul_pos (by omega) (by norm_num)) hφc hCS
  have hidc := IsNet.coordwise (a := 2) (g := fun t ↦ 1 * t) hN2 (by norm_num) hid D hD
  have hΦ₂ := IsNet.par hN2 hL (Nat.mul_pos (by omega) (by norm_num)) (by omega) hidc hco
    (Fin.castAdd D) (Fin.natAdd D) (Fin.castAdd_injective _ _) (Fin.natAdd_injective _ _)
  refine ⟨_, IsNet.comp hN2 hL (by omega) (by omega) hΦ₁ hΦ₂, fun x ↦ ?_⟩
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [Function.comp_def, -Fin.natAdd_eq_addNat]

/-- The size of the network of `featNet`. -/
private def featA (s : ℝ) (A₀ A₂ D : ℕ) : ℕ :=
  2 * (D * (2 * (2 + A₂ + 1 + 1 + 1)) + D * A₂ + D + D) +
    2 * (D * 2 + ((D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) * A₀ +
      (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) * (2 * (2 + 2 + 1 + 1 + 1)) +
      (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) + (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) + 1) + D +
      (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1)) + (D + D) +
    (D + (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1)) + 1

private lemma polyBd_featA (s : ℝ) (A₀ A₂ : ℕ) : PolyBd (featA s A₀ A₂) := by
  unfold featA
  repeat' first | exact PolyBd.const _ | exact PolyBd.id | exact PolyBd.choose _ |
    apply PolyBd.add | apply PolyBd.mul

private lemma two_mul_pow_sub_le {K D N L c : ℕ} (hK : 1 ≤ K) (hKD : K ^ D ≤ N ^ 2 * L ^ 2 * c) :
    2 * K ^ D - K + 1 ≤ 3 * N ^ 2 * L ^ 2 * c := by
  have hX1 : 1 ≤ K ^ D := Nat.one_le_pow _ _ (by omega)
  have : 3 * N ^ 2 * L ^ 2 * c = 3 * (N ^ 2 * L ^ 2 * c) := by ring
  omega

/-- Extension of an indexing of the multi-indices of order at most `m` to all multi-indices. -/
private def extE {D m n : ℕ} (e₀ : {α : Fin D → ℕ // multiIndexOrder α ≤ m} → Fin n)
    (α : Fin D → ℕ) : Fin n :=
  if h : multiIndexOrder α ≤ m then e₀ ⟨α, h⟩ else e₀ ⟨0, by simp [multiIndexOrder]⟩

/-- The properties of the network of `featNet` at a point away from the trifling region. -/
private lemma featNet_cell {s : ℝ} {D K n : ℕ} {C₁ : ℝ} {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) (hK1 : 1 ≤ K) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {S : ℝ → ℝ} (hSx : ∀ k, k < K → ∀ x ∈ Set.Icc ((k : ℝ) / K)
      (((k : ℝ) + 1) / K - δ * (if k + 2 ≤ K then 1 else 0)), S x = (k : ℝ) / K)
    {φc : (Fin D → ℝ) → Fin n → ℝ}
    {e₀ : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1} → Fin n}
    (hφce : ∀ (α : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1}) (β : Fin D → Fin K),
      |φc (gridPoint β) (e₀ α) - multiIndexPartial α.1 f (unitCube D) (gridPoint β) /
        multiIndexFactorial α.1| ≤ C₁ * (K : ℝ) ^ (-(s - multiIndexOrder α.1)))
    {Φ : (Fin D → ℝ) → Fin (D + n) → ℝ}
    (hΦx : ∀ x, Φ x = Fin.append (fun j ↦ x j - S (x j)) (fun i ↦ cs (φc (fun j ↦ S (x j)) i)))
    {x : Fin D → ℝ} (hx : x ∈ unitCube D) (hxΩ : x ∉ triflingRegion D K δ) :
    ∃ β : Fin D → Fin K,
      (∀ j, Φ x (Fin.castAdd _ j) = x j - gridPoint β j ∧
        x j - gridPoint β j ∈ Set.Icc (0 : ℝ) (1 / (K : ℕ))) ∧
      ∀ α ∈ mIdx D (⌈s⌉₊ - 1), Φ x (Fin.natAdd D (extE e₀ α)) ∈ Set.Icc (0 : ℝ) 1 ∧
        |(2 * Φ x (Fin.natAdd D (extE e₀ α)) - 1) -
            multiIndexPartial α f (unitCube D) (gridPoint β) / multiIndexFactorial α| ≤
          max C₁ 0 * (K : ℝ) ^ (-(s - multiIndexOrder α)) := by
  have hcell := fun j ↦ grid_cell hK1 hx hxΩ j
  choose kk hkk hkx using hcell
  let β : Fin D → Fin K := fun j ↦ ⟨kk j, hkk j⟩
  have hSβ : ∀ j, S (x j) = gridPoint β j := fun j ↦ hSx (kk j) (hkk j) (x j) (hkx j)
  refine ⟨β, fun j ↦ ⟨?_, ?_⟩, fun α hα ↦ ?_⟩
  · simp [hΦx, hSβ]
  · exact sub_gridPoint_mem hK1 β j hδ0 (hkx j)
  · have hgp : (fun j ↦ S (x j)) = gridPoint β := funext hSβ
    simp only [hΦx, Fin.append_right, hgp]
    have hα' := mem_mIdx.1 hα
    have he : extE e₀ α = e₀ ⟨α, hα'⟩ := by simp only [extE, hα', ↓reduceDIte]
    rw [he]
    exact coef_bound hf hα' hφce

/-- Localization followed by coefficient retrieval. -/
private lemma featNet (s : ℝ) (hs : 0 < s) :
    ∃ (a : ℕ → ℕ) (C : ℝ), PolyBd a ∧ 0 ≤ C ∧ ∀ D : ℕ, 1 ≤ D → 1 ≤ a D ∧
      ∀ N L K₁ K₂ : ℕ, 2 ^ (⌈s⌉₊ + 3) + 2 ≤ N → 1 ≤ L →
      1 ≤ K₁ → K₁ ≤ N ^ 2 * L → 1 ≤ K₂ → K₂ ≤ N ^ 2 * L → 2 * D + 1 ≤ K₁ * K₂ →
      (K₁ * K₂) ^ D ≤ N ^ 2 * L ^ 2 * Nat.log (2 ^ (⌈s⌉₊ + 3) + 2) N →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
        ∃ (e : (Fin D → ℕ) → Fin ((D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1)))
          (Φ : (Fin D → ℝ) → Fin (D + (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1)) → ℝ),
          IsNet N L (a D) Φ ∧ ∀ x ∈ unitCube D \ triflingRegion D (K₁ * K₂)
              (((K₁ * K₂ : ℕ) : ℝ) ^ (-((max 2 ⌈s⌉₊ : ℕ) : ℝ))),
            ∃ β : Fin D → Fin (K₁ * K₂),
              (∀ j, Φ x (Fin.castAdd _ j) = x j - gridPoint β j ∧
                x j - gridPoint β j ∈ Set.Icc (0 : ℝ) (1 / (K₁ * K₂ : ℕ))) ∧
              ∀ α ∈ mIdx D (⌈s⌉₊ - 1), Φ x (Fin.natAdd D (e α)) ∈ Set.Icc (0 : ℝ) 1 ∧
                |(2 * Φ x (Fin.natAdd D (e α)) - 1) -
                    multiIndexPartial α f (unitCube D) (gridPoint β) / multiIndexFactorial α| ≤
                  C * ((K₁ * K₂ : ℕ) : ℝ) ^ (-(s - multiIndexOrder α)) := by
  obtain ⟨A₀, C₁, hA₀, hcoef₀⟩ := coefficientRetrieval s hs
  obtain ⟨A₂, hA₂, hloc⟩ := localization (max 2 ⌈s⌉₊) (by omega)
  refine ⟨featA s A₀ A₂, max C₁ 0, polyBd_featA s A₀ A₂, le_max_right _ _,
    fun D hD ↦ ⟨Nat.le_add_left _ _, ?_⟩⟩
  set A₁ := (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) * A₀ with hA₁def
  have hA₁ : 0 < A₁ := Nat.mul_pos (Nat.choose_pos (by omega)) hA₀
  set m := ⌈s⌉₊ - 1 with hm
  set n := (D + m).choose m with hn
  have hn1 : 1 ≤ n := Nat.choose_pos (by omega)
  intro N L K₁ K₂ hN hL hK₁ hK₁N hK₂ hK₂N hK hKD f hf
  set K := K₁ * K₂ with hKdef
  set δ : ℝ := ((K : ℕ) : ℝ) ^ (-((max 2 ⌈s⌉₊ : ℕ) : ℝ)) with hδ
  have hN2 : 2 ≤ N := le_trans le_add_self hN
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hK3 : (3 : ℝ) ≤ ((K : ℕ) : ℝ) := by
    have : 3 ≤ K := by omega
    exact_mod_cast this
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- localization
  obtain ⟨S, hS, hSx⟩ := hloc N L K₁ K₂ hN2 hL hK₁ hK₁N hK₂ hK₂N δ le_rfl
    (rpow_neg_le_inv (by norm_num) hK3 (by omega))
  -- coefficient retrieval
  obtain ⟨φc, hφc, e₀, -, hφce⟩ :=
    hcoef₀ D hD N K L hN2 hK2 hL hN (two_mul_pow_sub_le hK1 hKD) f hf
  replace hφc := isNet_of_coef (L := L) hA₀ hn1 hN2 hφc
  refine ⟨extE e₀, ?_⟩
  obtain ⟨Φ, hΦ, hΦx⟩ := assembleNet hD hn1 hN2 hL hA₁ hA₂ hS hφc
  exact ⟨Φ, hΦ, fun x ⟨hx, hxΩ⟩ ↦ featNet_cell hf hK1 hδ0 hSx hφce hΦx hx hxΩ⟩

private lemma abs_monomial_le {D K : ℕ} (hK : 1 ≤ K) (α : Fin D → ℕ) {u : Fin D → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) (1 / K)) :
    |monomial α u| ≤ (K : ℝ) ^ (-(multiIndexOrder α : ℝ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [Real.rpow_neg hK0.le, Real.rpow_natCast, ← inv_pow, monomial, Finset.abs_prod,
    multiIndexOrder, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [abs_of_nonneg (hu j).1, ← one_div]
  exact (hu j).2

private lemma rpow_sub_mul {K : ℕ} (hK : 1 ≤ K) (s o : ℝ) :
    (K : ℝ) ^ (-(s - o)) * (K : ℝ) ^ (-o) = (K : ℝ) ^ (-s) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [← Real.rpow_add hK0]
  ring_nf

private lemma inv_pow_le_rpow {s : ℝ} (hs : 0 < s) {D N L K q : ℕ} (hD : 1 ≤ D) (hN : 2 ≤ N)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hq : q ≤ N) (hKD : K ^ D ≤ N ^ 2 * L ^ 2 * q) :
    ((N : ℝ) ^ (⌈5 * s⌉₊ * L))⁻¹ ≤ (K : ℝ) ^ (-s) := by
  have hLN : L ≤ N ^ L := (Nat.lt_pow_self (by omega)).le
  have h1 : K ^ D ≤ N ^ (5 * L) := by
    calc K ^ D ≤ N ^ 2 * L ^ 2 * q := hKD
      _ ≤ N ^ 2 * (N ^ L) ^ 2 * N := by gcongr
      _ = N ^ (2 * L + 3) := by ring
      _ ≤ N ^ (5 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (K : ℝ) ^ s ≤ (N : ℝ) ^ (⌈5 * s⌉₊ * L) := by
    have e1 : (K : ℝ) ^ s = ((K : ℝ) ^ D) ^ (s / D) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      congr 1
      field_simp
    have e2 : (((N : ℝ) ^ (5 * L)) ^ (s / D)) = (N : ℝ) ^ ((5 * L : ℕ) * (s / D)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [e1, ← Real.rpow_natCast (N : ℝ) (⌈5 * s⌉₊ * L)]
    calc ((K : ℝ) ^ D) ^ (s / D) ≤ (((N : ℝ) ^ (5 * L)) ^ (s / D)) := by
          gcongr
          exact_mod_cast h1
      _ = (N : ℝ) ^ ((5 * L : ℕ) * (s / D)) := e2
      _ ≤ (N : ℝ) ^ (((⌈5 * s⌉₊ * L : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          push_cast
          have hc : 5 * s ≤ ⌈5 * s⌉₊ := Nat.le_ceil _
          have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
          have : s / D ≤ s := div_le_self hs.le (by exact_mod_cast hD)
          nlinarith
  rw [Real.rpow_neg hK0.le]
  exact inv_anti₀ (by positivity) h2

/-- The error from replacing the normalized partial derivatives by the network coefficients. -/
private lemma coef_sum_error {s CF : ℝ} {D K n m : ℕ} (hCF : 0 ≤ CF) (hK1 : 1 ≤ K)
    {f : (Fin D → ℝ) → ℝ} {β : Fin D → Fin K} {z : Fin (D + n) → ℝ} {e : (Fin D → ℕ) → Fin n}
    {u : Fin D → ℝ}
    (huK : ∀ j, u j ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)))
    (hco : ∀ α ∈ mIdx D m, |(2 * z (Fin.natAdd D (e α)) - 1) -
      multiIndexPartial α f (unitCube D) (gridPoint β) / multiIndexFactorial α| ≤
        CF * (K : ℝ) ^ (-(s - multiIndexOrder α))) :
    |∑ α ∈ mIdx D m, (2 * z (Fin.natAdd D (e α)) - 1) * monomial α u -
      ∑ α ∈ mIdx D m, multiIndexPartial α f (unitCube D) (gridPoint β) /
        multiIndexFactorial α * monomial α u| ≤
      ((mIdx D m).card : ℝ) * (CF * (K : ℝ) ^ (-s)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α hα ↦ ?_
  rw [← sub_mul, abs_mul]
  calc _ ≤ (CF * (K : ℝ) ^ (-(s - multiIndexOrder α))) *
        (K : ℝ) ^ (-(multiIndexOrder α : ℝ)) := by
        gcongr
        · exact hco α hα
        · exact abs_monomial_le hK1 α huK
    _ = CF * (K : ℝ) ^ (-s) := by rw [mul_assoc, rpow_sub_mul hK1]

private lemma norm_rpow_le_of_mem {s : ℝ} (hs : 0 < s) {D K : ℕ} (hK1 : 1 ≤ K) {u : Fin D → ℝ}
    (huK : ∀ j, u j ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ))) :
    ‖u‖ ^ s ≤ (K : ℝ) ^ (-s) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hnorm : ‖u‖ ≤ 1 / (K : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (huK j).1]
    exact (huK j).2
  calc ‖u‖ ^ s ≤ (1 / (K : ℝ)) ^ s := by gcongr
    _ = (K : ℝ) ^ (-s) := by rw [Real.rpow_neg hK0.le, one_div, Real.inv_rpow hK0.le]

/-- Combining the network, coefficient and Taylor errors in `localNet`. -/
private lemma localNet_combine {P Q R F card CF CT t r : ℝ} {n c : ℕ} (hCF : 0 ≤ CF)
    (hr : 0 ≤ r) (hcard0 : 0 ≤ card) (hcardn : card ≤ n) (hCT : CT ≤ n) (ht : t ≤ r)
    (e1 : |P - Q| ≤ card * (9 * c * t)) (e2 : |Q - R| ≤ card * (CF * r))
    (e3 : |F - R| ≤ CT * r) :
    |P - F| ≤ ((n * (⌈CF⌉₊ + 9 * c + 1) + 1 : ℕ) : ℝ) * r := by
  have e1' : |P - Q| ≤ card * (9 * c * r) := e1.trans (by gcongr)
  calc |P - F| ≤ card * (9 * c * r) + card * (CF * r) + CT * r := by
        have := abs_sub_le P Q F
        have := abs_sub_le Q R F
        rw [abs_sub_comm] at e3
        linarith
    _ ≤ (CT + card * (CF + 9 * c) + 1) * r := by nlinarith
    _ ≤ _ := by
        gcongr
        have hCFc : CF ≤ ⌈CF⌉₊ := Nat.le_ceil CF
        have h1 : card * (CF + 9 * c) ≤ n * (⌈CF⌉₊ + 9 * c) :=
          mul_le_mul hcardn (by linarith) (by positivity) (by positivity)
        push_cast
        nlinarith

/-- The local Taylor network: accurate away from the trifling region. -/
private lemma localNet (s : ℝ) (hs : 0 < s) :
    ∃ (a C : ℕ → ℕ), PolyBd a ∧ PolyBd C ∧ ∀ D : ℕ, 1 ≤ D → D + 1 ≤ a D ∧ 0 < C D ∧
      ∀ N L K₁ K₂ : ℕ, 2 ^ (⌈s⌉₊ + 3) + 2 ≤ N → 1 ≤ L →
      1 ≤ K₁ → K₁ ≤ N ^ 2 * L → 1 ≤ K₂ → K₂ ≤ N ^ 2 * L → 2 * D + 1 ≤ K₁ * K₂ →
      (K₁ * K₂) ^ D ≤ N ^ 2 * L ^ 2 * Nat.log (2 ^ (⌈s⌉₊ + 3) + 2) N →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1, ∃ φ : (Fin D → ℝ) → Fin 1 → ℝ,
        IsNet N L (a D) φ ∧ ∀ x ∈ unitCube D \ triflingRegion D (K₁ * K₂)
            (((K₁ * K₂ : ℕ) : ℝ) ^ (-((max 2 ⌈s⌉₊ : ℕ) : ℝ))),
          |φ x 0 - f x| ≤ (C D : ℝ) * ((K₁ * K₂ : ℕ) : ℝ) ^ (-s) := by
  obtain ⟨aF, CF, haFp, hCF, hfeat⟩ := featNet s hs
  obtain ⟨aS, haSp, hsum⟩ := sumNet s hs
  set m := ⌈s⌉₊ - 1 with hm
  refine ⟨fun D ↦ aF D + aS D + (D + (D + m).choose m) + 1 + 1,
    fun D ↦ (D + m).choose m * (⌈CF⌉₊ + 9 * ⌈s⌉₊ + 1) + 1, ?_, ?_, fun D hD ↦ ?_⟩
  · exact (((haFp.add haSp).add (PolyBd.id.add (PolyBd.choose m))).add (PolyBd.const 1)).add
      (PolyBd.const 1)
  · exact ((PolyBd.choose m).mul (PolyBd.const _)).add (PolyBd.const 1)
  obtain ⟨haF, hfeat⟩ := hfeat D hD
  obtain ⟨haS, hsum⟩ := hsum D hD
  obtain ⟨CT, hCT, hCTb, htay⟩ := taylor_holderClass s hs D hD
  set n := (D + m).choose m with hn
  have hcardn : ((mIdx D m).card : ℝ) ≤ n := by exact_mod_cast card_mIdx_le D m
  refine ⟨by beta_reduce; omega, Nat.succ_pos _, ?_⟩
  intro N L K₁ K₂ hN hL hK₁ hK₁N hK₂ hK₂N hK hKD f hf
  set K := K₁ * K₂ with hKdef
  have hN2 : 2 ≤ N := le_trans le_add_self hN
  have hK1 : 1 ≤ K := by omega
  obtain ⟨e, Φ, hΦ, hΦx⟩ := hfeat N L K₁ K₂ hN hL hK₁ hK₁N hK₂ hK₂N hK hKD f hf
  obtain ⟨Ψ, hΨ, hΨz⟩ := hsum N L n hN2 hL e
  refine ⟨Ψ ∘ Φ, IsNet.comp hN2 hL haF haS hΦ hΨ, ?_⟩
  intro x hxΩ
  obtain ⟨β, hu, hco⟩ := hΦx x hxΩ
  set z := Φ x with hz
  set u : Fin D → ℝ := fun j ↦ z (Fin.castAdd n j) with hudef
  have hux : u = x - gridPoint β := funext fun j ↦ (hu j).1
  have huK : ∀ j, u j ∈ Set.Icc (0 : ℝ) (1 / ((K : ℕ) : ℝ)) := fun j ↦ by
    rw [show u j = _ from (hu j).1]; exact (hu j).2
  have hu1 : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨(huK j).1, (huK j).2.trans (by rw [div_le_one (by positivity)]; exact_mod_cast hK1)⟩
  -- network error
  have e1 := hΨz z hu1 fun α hα ↦ (hco α hα).1
  -- coefficient error
  have e2 := coef_sum_error (z := z) (e := e) hCF hK1 huK fun α hα ↦ (hco α hα).2
  -- Taylor error
  have e3 := htay f hf (gridPoint β) (gridPoint_mem β) x hxΩ.1
  rw [← hux] at e3
  have hus := norm_rpow_le_of_mem hs hK1 huK
  -- combine
  exact localNet_combine hCF (by positivity) (by positivity) hcardn hCTb
    (inv_pow_le_rpow hs hD hN2 hL hK1 (Nat.log_le_self _ _) hKD) e1 e2 (e3.trans (by gcongr))

private lemma exists_root {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    ∃ k, 1 ≤ k ∧ k ≤ M ∧ k ^ D ≤ M ∧ M < (2 * k) ^ D := by
  classical
  set k := Nat.findGreatest (fun k ↦ k ^ D ≤ M) M with hk
  have P1 : (fun k ↦ k ^ D ≤ M) 1 := by dsimp only; rw [one_pow]; exact hM
  have h1 : 1 ≤ k := Nat.le_findGreatest hM P1
  refine ⟨k, h1, Nat.findGreatest_le M, Nat.findGreatest_spec (P := fun k ↦ k ^ D ≤ M) hM P1,
    ?_⟩
  have hlt : M < (k + 1) ^ D := by
    by_cases hkM : k + 1 ≤ M
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k ↦ k ^ D ≤ M) (k := k + 1)
        (by omega) hkM)
    · calc M < k + 1 := by omega
        _ = (k + 1) ^ 1 := (pow_one _).symm
        _ ≤ (k + 1) ^ D := Nat.pow_le_pow_right (by omega) hD
  exact hlt.trans_le (Nat.pow_le_pow_left (by omega) D)

/-- There are at most `D` multi-indices of order one. -/
private lemma card_order_one_le (D : ℕ) :
    ((mIdx D 1).filter fun α ↦ multiIndexOrder α = 1).card ≤ D := by
  have h0 : (0 : Fin D → ℕ) ∈ mIdx D 1 := mem_mIdx.2 (by simp [multiIndexOrder])
  have hsub : ((mIdx D 1).filter fun α ↦ multiIndexOrder α = 1) ⊆ (mIdx D 1).erase 0 := by
    intro α hα
    obtain ⟨hα1, hα2⟩ := Finset.mem_filter.1 hα
    refine Finset.mem_erase.2 ⟨?_, hα1⟩
    rintro rfl
    simp [multiIndexOrder] at hα2
  have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem h0)
  have h2 := card_mIdx_le D 1
  rw [Nat.choose_one_right] at h2
  omega

/-- Every `f ∈ 𝓗₁^s([0,1]^D)` is `min{s,1}`-Hölder on the cube with constant `D` (sup norm):
for `s ≤ 1` this is the Hölder condition on `∂⁰f = f`, and for `s > 1` it follows from the mean
value theorem along the segment from `y` to `x` together with `|∂ⱼ f| ≤ 1`. -/
private lemma holder_min {s : ℝ} (hs : 0 < s) {D : ℕ} (hD : 1 ≤ D)
    {f : (Fin D → ℝ) → ℝ} (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1)
    {x y : Fin D → ℝ} (hx : x ∈ unitCube D) (hy : y ∈ unitCube D) :
    |f x - f y| ≤ D * ‖x - y‖ ^ min s 1 := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rcases le_or_gt s 1 with hs1 | hs1
  · -- `m = 0`: the Hölder condition of order `s` on `∂⁰f = f`
    have hc : ⌈s⌉₊ = 1 := le_antisymm (Nat.ceil_le.2 (by exact_mod_cast hs1))
      (Nat.one_le_iff_ne_zero.2 (by positivity))
    rw [min_eq_left hs1]
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero]; positivity
    have h := holder_of_mem_holderClass hf 0 (by simp [multiIndexOrder, hc]) x hx y hy hxy
    rw [multiIndexPartial_zero, multiIndexPartial_zero, hc, Nat.sub_self, Nat.cast_zero, sub_zero,
      div_le_one (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) _)] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) hDr)
  · -- `m ≥ 1`: the mean value theorem along the segment from `y` to `x`
    rw [min_eq_right hs1.le, Real.rpow_one]
    have hm : 1 ≤ ⌈s⌉₊ - 1 := by
      have : 1 < ⌈s⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hs1)
      omega
    have hf1 : ContDiffOn ℝ 1 f (unitCube D) :=
      (contDiffOn_of_mem_holderClass hf).of_le (by exact_mod_cast hm)
    obtain ⟨τ, hτ, hfx⟩ := segment_taylor hf1 hy hx
    set h := x - y with hh
    set ξ := y + τ • h with hξ
    have hξm : ξ ∈ unitCube D := segment_mem_unitCube hy hx hτ
    rw [Finset.sum_range_one, iteratedFDerivWithin_expand hD hf1 le_rfl hξm h] at hfx
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedFDerivWithin_zero_apply] at hfx
    rw [hfx, add_sub_cancel_left]
    -- there are `D` first-order partial derivatives, each bounded by `1`
    have hcard : (((mIdx D 1).filter fun α ↦ multiIndexOrder α = 1).card : ℝ) ≤ D := by
      exact_mod_cast card_order_one_le D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ‖h‖ fun α hα ↦ ?_).trans ?_
    · obtain ⟨-, hα1⟩ := Finset.mem_filter.1 hα
      have hF : (1 : ℝ) ≤ multiIndexFactorial α := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2
          (Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.factorial_ne_zero _)
      rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < multiIndexFactorial α)]
      have hp := abs_partial_le_of_mem_holderClass hf α (by omega) ξ hξm
      have hmon := abs_monomial_le_norm α h
      rw [hα1, pow_one] at hmon
      simpa using mul_le_mul (div_le_one_of_le₀ (hp.trans hF) (by linarith)) hmon
        (abs_nonneg _) zero_le_one
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)

private lemma modulus_le {D : ℕ} {f : (Fin D → ℝ) → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ unitCube D, ∀ y ∈ unitCube D, ‖x - y‖ ≤ t → |f x - f y| ≤ M) :
    modulusOfContinuity f t ≤ M := by
  unfold modulusOfContinuity
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simpa using ht, rfl⟩
  · rintro b ⟨x, hx, y, hy, hxy, rfl⟩
    exact h x hx y hy hxy

/-- Conversion of `K^{-s}` into the rate `ε_{N,L}`. -/
private lemma rate_bound {s : ℝ} (hs : 0 < s) {D N L K q ζ : ℕ} (hD : 1 ≤ D) (hN : 2 ≤ N)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hq : 1 ≤ q) (hζ : 2 ≤ ζ) (hNζ : N < ζ ^ (q + 1))
    (hKq : N ^ 2 * L ^ 2 * q ≤ (4 * K) ^ D) :
    (K : ℝ) ^ (-s) ≤ (2 * Real.log ζ * 4 ^ D) ^ (s / D) * approxRate s D N L := by
  unfold approxRate
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hζ1 : (1 : ℝ) < ζ := by exact_mod_cast (by omega : 1 < ζ)
  have hlζ : 0 < Real.log ζ := Real.log_pos hζ1
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : Real.log N ≤ 2 * q * Real.log ζ := by
    have h1 : Real.log N < Real.log ((ζ : ℝ) ^ (q + 1)) :=
      Real.log_lt_log hN0 (by exact_mod_cast hNζ)
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  set B : ℝ := 2 * Real.log ζ * 4 ^ D with hB
  have hB0 : 0 < B := by positivity
  have hR : (N : ℝ) ^ 2 * L ^ 2 * Real.log N ≤ B * (K : ℝ) ^ D := by
    have h1 : ((N : ℝ) ^ 2 * L ^ 2 * q) ≤ (4 * K : ℝ) ^ D := by exact_mod_cast hKq
    calc (N : ℝ) ^ 2 * L ^ 2 * Real.log N ≤ (N : ℝ) ^ 2 * L ^ 2 * (2 * q * Real.log ζ) := by
          gcongr
      _ = 2 * Real.log ζ * ((N : ℝ) ^ 2 * L ^ 2 * q) := by ring
      _ ≤ 2 * Real.log ζ * (4 * K : ℝ) ^ D := by gcongr
      _ = B * (K : ℝ) ^ D := by rw [hB, mul_pow]; ring
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hexp : -s / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hR hexp
  rw [Real.mul_rpow hB0.le (by positivity), ← Real.rpow_natCast (K : ℝ) D,
    ← Real.rpow_mul hK0.le] at h2
  have e1 : (D : ℝ) * (-s / D) = -s := by field_simp
  rw [e1] at h2
  have e2 : B ^ (s / D) * B ^ (-s / D) = 1 := by
    rw [← Real.rpow_add hB0]; ring_nf; exact Real.rpow_zero _
  calc (K : ℝ) ^ (-s) = B ^ (s / D) * (B ^ (-s / D) * (K : ℝ) ^ (-s)) := by
        rw [← mul_assoc, e2, one_mul]
    _ ≤ B ^ (s / D) * ((N : ℝ) ^ 2 * L ^ 2 * Real.log N) ^ (-s / D) := by gcongr

/-- The constant of `approximation_core` is polynomial in `D`. -/
private lemma const_poly_bound {s : ℝ} (hs : 0 < s) {D ζ c : ℕ} (hD : 1 ≤ D) (hζ2 : 2 ≤ ζ) :
    max ((2 * D + 1 : ℝ) ^ s) ((c : ℝ) + (D : ℝ) ^ 2) * (2 * Real.log ζ * 4 ^ D) ^ (s / D) ≤
      ((((2 * D + 1) ^ ⌈s⌉₊ + c + D ^ 2) * (8 * ζ) ^ ⌈s⌉₊ : ℕ) : ℝ) := by
  set C : ℝ := (c : ℝ) with hCdef
  set B : ℝ := 2 * Real.log ζ * 4 ^ D with hB
  have hB0 : 0 < B := by
    have : 0 < Real.log ζ := Real.log_pos (by exact_mod_cast (by omega : 1 < ζ))
    positivity
  have hBs : 0 < B ^ (s / D) := Real.rpow_pos_of_pos hB0 _
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set C₁ : ℝ := (2 * D + 1 : ℝ) ^ s with hC₁
  set C₂ : ℝ := C + (D : ℝ) ^ 2 with hC₂
  have hs' : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have hζr : (2 : ℝ) ≤ ζ := by exact_mod_cast hζ2
  have hBle : B ≤ ((8 * ζ : ℕ) : ℝ) ^ D := by
    have hlog : Real.log ζ ≤ ζ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2ζ : (2 * ζ : ℝ) ≤ (2 * ζ : ℝ) ^ D := le_self_pow₀ (by linarith) (by omega)
    calc B ≤ 2 * ζ * 4 ^ D := by rw [hB]; gcongr
      _ ≤ (2 * ζ : ℝ) ^ D * 4 ^ D := by gcongr
      _ = ((8 * ζ : ℕ) : ℝ) ^ D := by rw [← mul_pow]; push_cast; ring_nf
  have h8 : (1 : ℝ) ≤ ((8 * ζ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 8 * ζ)
  have hBs' : B ^ (s / D) ≤ ((8 * ζ : ℕ) : ℝ) ^ ⌈s⌉₊ := by
    calc B ^ (s / D) ≤ (((8 * ζ : ℕ) : ℝ) ^ D) ^ (s / D) := by gcongr
      _ = ((8 * ζ : ℕ) : ℝ) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        field_simp
      _ ≤ ((8 * ζ : ℕ) : ℝ) ^ (⌈s⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h8 hs'
      _ = _ := Real.rpow_natCast _ _
  have hC₁' : C₁ ≤ ((2 * D + 1 : ℕ) : ℝ) ^ ⌈s⌉₊ := by
    rw [hC₁, ← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hs'
  have hmx : max C₁ C₂ ≤ ((2 * D + 1 : ℕ) : ℝ) ^ ⌈s⌉₊ + C + (D : ℝ) ^ 2 := by
    refine max_le ?_ ?_
    · have : 0 ≤ (D : ℝ) ^ 2 := by positivity
      linarith
    · have : 0 ≤ ((2 * D + 1 : ℕ) : ℝ) ^ ⌈s⌉₊ := by positivity
      linarith
  have hm0 : 0 ≤ max C₁ C₂ := le_max_of_le_right (by positivity)
  calc max C₁ C₂ * B ^ (s / D) ≤ (((2 * D + 1 : ℕ) : ℝ) ^ ⌈s⌉₊ + C + (D : ℝ) ^ 2) *
        ((8 * ζ : ℕ) : ℝ) ^ ⌈s⌉₊ :=
        mul_le_mul hmx hBs' hBs.le (by positivity)
    _ = _ := by push_cast; ring

/-- Choice of `K₁ ≈ (N² L)^{1/D}` and `K₂ ≈ (L q)^{1/D}`. -/
private lemma exists_K_split {D N L q : ℕ} (hD : 1 ≤ D) (hN2 : 2 ≤ N) (hL : 1 ≤ L) (hq1 : 1 ≤ q)
    (hqN : q ≤ N) :
    ∃ K₁ K₂ : ℕ, 1 ≤ K₁ ∧ K₁ ≤ N ^ 2 * L ∧ 1 ≤ K₂ ∧ K₂ ≤ N ^ 2 * L ∧
      (K₁ * K₂) ^ D ≤ N ^ 2 * L ^ 2 * q ∧ N ^ 2 * L ^ 2 * q ≤ (4 * (K₁ * K₂)) ^ D := by
  obtain ⟨K₁, hK₁, hK₁N, hK₁D, hK₁lt⟩ :=
    exists_root hD (Nat.one_le_iff_ne_zero.2 (by positivity) : 1 ≤ N ^ 2 * L)
  obtain ⟨K₂, hK₂, hK₂N, hK₂D, hK₂lt⟩ :=
    exists_root hD (Nat.one_le_iff_ne_zero.2 (by positivity) : 1 ≤ L * q)
  refine ⟨K₁, K₂, hK₁, hK₁N, hK₂, ?_, ?_, ?_⟩
  · calc K₂ ≤ L * q := hK₂N
      _ ≤ L * N := Nat.mul_le_mul_left _ hqN
      _ ≤ N ^ 2 * L := by nlinarith
  · calc (K₁ * K₂) ^ D = K₁ ^ D * K₂ ^ D := mul_pow _ _ _
      _ ≤ (N ^ 2 * L) * (L * q) := Nat.mul_le_mul hK₁D hK₂D
      _ = N ^ 2 * L ^ 2 * q := by ring
  · calc N ^ 2 * L ^ 2 * q = (N ^ 2 * L) * (L * q) := by ring
      _ ≤ (2 * K₁) ^ D * (2 * K₂) ^ D := Nat.mul_le_mul hK₁lt.le hK₂lt.le
      _ = (4 * (K₁ * K₂)) ^ D := by rw [← mul_pow]; ring_nf

private lemma mul_le_of_rate {c M Bs t r Cn : ℝ} (hc : c ≤ M) (hc0 : 0 ≤ c) (hBs : 0 ≤ Bs)
    (hr : 0 ≤ r) (ht : t ≤ Bs * r) (hM : M * Bs ≤ Cn) : c * t ≤ Cn * r :=
  calc c * t ≤ c * (Bs * r) := by gcongr
    _ ≤ M * (Bs * r) := by gcongr
    _ = (M * Bs) * r := by ring
    _ ≤ _ := by gcongr

/-- The zero function is a network of any size. -/
private lemma zero_mem_fnnClass_mul {D N L c : ℕ} (hN2 : 2 ≤ N) :
    (fun _ _ ↦ 0 : (Fin D → ℝ) → Fin 1 → ℝ) ∈ fnnClass D 1 ((c + 1) * N) ((c + 1) * L) 1 := by
  have h0 := affine_mem (d := D) (m := 1) (0 : Matrix (Fin 1) (Fin D) ℝ) 0 (B := 1)
    (by simp) (by simp)
  have h1 := fnnClass_le (W' := (c + 1) * N) (L' := (c + 1) * L) (B' := 1) (Nat.zero_le _)
    (Nat.zero_le _) le_rfl (le_trans (by norm_num) (Nat.mul_le_mul (Nat.le_add_left 1 _) hN2))
    le_rfl h0
  convert h1 using 1
  funext x i
  simp

/-- For `K < 2D + 1`, the bound `|f| ≤ 1` is already of order `K^{-s}`. -/
private lemma abs_le_of_small {s : ℝ} (hs : 0 < s) {D K : ℕ} (hK1 : 1 ≤ K) (hsmall : K < 2 * D + 1)
    {f : (Fin D → ℝ) → ℝ} (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) {x : Fin D → ℝ}
    (hx : x ∈ unitCube D) : |f x| ≤ (2 * D + 1 : ℝ) ^ s * (K : ℝ) ^ (-s) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hfx : |f x| ≤ 1 := by
    have := abs_partial_le_of_mem_holderClass hf 0 (by simp [multiIndexOrder]) x hx
    rwa [multiIndexPartial_zero] at this
  refine hfx.trans ?_
  have hle : (K : ℝ) ≤ 2 * D + 1 := by exact_mod_cast hsmall.le
  rw [Real.rpow_neg hK0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact Real.rpow_le_rpow hK0.le hle hs.le

/-- `f` is `min{s,1}`-Hölder with constant `D`, so `ω_f(Dδ) ≤ D (Dδ)^{min{s,1}} ≤ D² K^{-s}`
for `δ = K^{-r}`, `r ≥ max{2, ⌈s⌉}`. -/
private lemma modulus_bound {s : ℝ} (hs : 0 < s) {D K r : ℕ} (hD : 1 ≤ D) (hK1 : 1 ≤ K)
    (hr : ⌈s⌉₊ ≤ r) (hr2 : 2 ≤ r) {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) :
    modulusOfContinuity f (D * (K : ℝ) ^ (-(r : ℝ))) ≤ (D : ℝ) ^ 2 * (K : ℝ) ^ (-s) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKr1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set δ : ℝ := (K : ℝ) ^ (-(r : ℝ)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hK0 _
  have ht0 : 0 < min s 1 := lt_min hs one_pos
  have hrt : s ≤ r * min s 1 := by
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [min_eq_left hs1]
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      nlinarith
    · rw [min_eq_right hs1.le, mul_one]
      exact (Nat.le_ceil s).trans (by exact_mod_cast hr)
  calc modulusOfContinuity f (D * δ) ≤ D * (D * δ) ^ min s 1 :=
        modulus_le (by positivity) fun x hx y hy hxy ↦ (holder_min hs hD hf hx hy).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxy ht0.le)
            (Nat.cast_nonneg _))
    _ = D * ((D : ℝ) ^ min s 1 * δ ^ min s 1) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) hδ0.le]
    _ ≤ D * (D * ((K : ℕ) : ℝ) ^ (-s)) := by
        gcongr
        · exact (Real.rpow_le_rpow_of_exponent_le hDr (min_le_right s 1)).trans_eq
            (Real.rpow_one _)
        · rw [hδ, ← Real.rpow_mul hK0.le]
          exact Real.rpow_le_rpow_of_exponent_le hKr1 (by linarith)
    _ = _ := by ring

/-- Median smoothing of the local Taylor network (Proposition 4.8 applied in Theorem 3.1). -/
private lemma smooth_approx {s : ℝ} (hs : 0 < s) {D K a N L : ℕ} (hD : 1 ≤ D) (hK1 : 1 ≤ K)
    (hsmall : 2 * D + 1 ≤ K) (ha : D + 1 ≤ a) (hN2 : 2 ≤ N) (hL : 1 ≤ L) {C : ℝ} (hC : 0 < C)
    {f : (Fin D → ℝ) → ℝ} (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1)
    {φ : (Fin D → ℝ) → Fin 1 → ℝ} (hφ : IsNet N L a φ)
    (hφx : ∀ x ∈ unitCube D \ triflingRegion D K ((K : ℝ) ^ (-((max 2 ⌈s⌉₊ : ℕ) : ℝ))),
      |φ x 0 - f x| ≤ C * (K : ℝ) ^ (-s)) :
    ∃ φ' ∈ fnnClass D 1 (((2 * D + 3) * a + 2 * (2 * Nat.clog 2 (2 * D + 1) + 8) + 1) * N)
        (((2 * D + 3) * a + 2 * (2 * Nat.clog 2 (2 * D + 1) + 8) + 1) * L) 1,
      ∀ x ∈ unitCube D, |f x - φ' x 0| ≤ (C + (D : ℝ) ^ 2) * (K : ℝ) ^ (-s) := by
  set c₀ := 2 * Nat.clog 2 (2 * D + 1) + 8 with hc₀
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  set r : ℕ := max 2 ⌈s⌉₊ with hr
  set δ : ℝ := (K : ℝ) ^ (-(r : ℝ)) with hδ
  have hr2 : 2 ≤ r := le_max_left _ _
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hK0 _
  have hDK : (2 * D + 1 : ℝ) ≤ K := by exact_mod_cast hsmall
  have hδK : δ ≤ 1 / ((2 * D + 1) * (K : ℝ)) := rpow_neg_le_inv (by linarith) hDK hr2
  have hfc : ContinuousOn f (unitCube D) := (contDiffOn_of_mem_holderClass hf).continuousOn
  have hφ' : φ ∈ fnnClass D 1 (a * N) (a * L) ((a * N : ℕ) : ℝ) := hφ
  have haN : 2 * D + 2 ≤ a * N := by
    calc 2 * D + 2 = (D + 1) * 2 := by ring
      _ ≤ a * N := Nat.mul_le_mul ha hN2
  have hε : 0 < C * (K : ℝ) ^ (-s) := mul_pos hC (Real.rpow_pos_of_pos hK0 _)
  have hBD : (D : ℝ) + 1 ≤ ((a * N : ℕ) : ℝ) := by
    exact_mod_cast (by omega : D + 1 ≤ a * N)
  obtain ⟨φ', hφ'm, hφ'x⟩ := medianSmoothing hD hε hK1 hδ0 hδK hfc hφ' haN hBD hφx
  have haN1 : 1 ≤ a * N := by omega
  have hmw := fnnClass_subset_magnitudeWidth (d := D) (d' := 1) (B' := 1) hD le_rfl
    (le_trans haN1 (Nat.le_mul_of_pos_left _ (by omega))) one_pos
    (by exact_mod_cast haN1) hφ'm
  have hceil : ⌈((a * N : ℕ) : ℝ) / 1 ^ 2⌉₊ ≤ a * N := Nat.ceil_le.2 (by norm_num)
  have key : ((2 * D + 3) * a + 2 * c₀ + 1) * N =
      (2 * D + 1) * (a * N) + 2 * (a * N) + (2 * c₀ + 1) * N := by ring
  have key2 : ((2 * D + 3) * a + 2 * c₀ + 1) * L =
      (2 * D + 3) * (a * L) + (2 * c₀ + 1) * L := by ring
  have hcL : 2 * c₀ + 1 ≤ (2 * c₀ + 1) * L := Nat.le_mul_of_pos_right _ hL
  have hDaL : 2 * (a * L) ≤ (2 * D + 3) * (a * L) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨φ', fnnClass_le ?_ ?_ le_rfl ?_ le_rfl hmw, fun x hx ↦ ?_⟩
  · rw [key]; refine max_le ?_ ?_ <;> omega
  · rw [key2]; omega
  · rw [key]; omega
  have hω := modulus_bound hs hD hK1 (le_max_right _ _) hr2 hf
  rw [abs_sub_comm]
  calc |φ' x 0 - f x| ≤ C * (K : ℝ) ^ (-s) + modulusOfContinuity f (D * δ) := hφ'x x hx
    _ ≤ (C + (D : ℝ) ^ 2) * (K : ℝ) ^ (-s) := by linarith only [hω]

/-- Theorem 3.1 for `N ≥ ζ = 2^{⌈s⌉+3} + 2`, with constants polynomial in `D`. -/
private lemma approximation_core (s : ℝ) (hs : 0 < s) :
    ∃ (A C : ℕ → ℕ), PolyBd A ∧ PolyBd C ∧ ∀ D : ℕ, 1 ≤ D → 0 < A D ∧
      ∀ N L : ℕ, 2 ^ (⌈s⌉₊ + 3) + 2 ≤ N → 1 ≤ L →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
        ∃ φ ∈ fnnClass D 1 (A D * N) (A D * L) 1,
          ∀ x ∈ unitCube D, |f x - φ x 0| ≤ (C D : ℝ) * approxRate s D N L := by
  obtain ⟨aL, CL, haLp, hCLp, hlocAll⟩ := localNet s hs
  set ζ := 2 ^ (⌈s⌉₊ + 3) + 2 with hζ
  have hζ2 : 2 ≤ ζ := le_add_self
  refine ⟨fun D ↦ (2 * D + 3) * aL D + 2 * (2 * Nat.clog 2 (2 * D + 1) + 8) + 1,
    fun D ↦ ((2 * D + 1) ^ ⌈s⌉₊ + CL D + D ^ 2) * (8 * ζ) ^ ⌈s⌉₊, ?_, ?_, fun D hD ↦ ?_⟩
  · exact ((((PolyBd.const 2).mul PolyBd.id).add (PolyBd.const 3)).mul haLp |>.add
      ((PolyBd.const 2).mul (((PolyBd.const 2).mul PolyBd.clog).add (PolyBd.const 8)))).add
      (PolyBd.const 1)
  · exact (((((PolyBd.const 2).mul PolyBd.id).add (PolyBd.const 1)).pow _).add hCLp |>.add
      (PolyBd.id.pow 2)).mul (PolyBd.const _)
  obtain ⟨ha, hCn0, hloc⟩ := hlocAll D hD
  beta_reduce
  have hC : (0 : ℝ) < ((CL D : ℕ) : ℝ) := by exact_mod_cast hCn0
  set C : ℝ := ((CL D : ℕ) : ℝ) with hCdef
  set B : ℝ := 2 * Real.log ζ * 4 ^ D with hB
  have hlog : 0 < Real.log ζ := Real.log_pos (by exact_mod_cast (by omega : 1 < ζ))
  have hBs : 0 < B ^ (s / D) := Real.rpow_pos_of_pos (by positivity) _
  set C₁ : ℝ := (2 * D + 1 : ℝ) ^ s with hC₁
  set C₂ : ℝ := C + (D : ℝ) ^ 2 with hC₂
  set Cn := ((2 * D + 1) ^ ⌈s⌉₊ + CL D + D ^ 2) * (8 * ζ) ^ ⌈s⌉₊ with hCn
  -- the constant is polynomial in `D`
  have hCnb : max C₁ C₂ * B ^ (s / D) ≤ (Cn : ℝ) := const_poly_bound hs hD hζ2
  refine ⟨by positivity, ?_⟩
  intro N L hN hL f hf
  have hN2 : 2 ≤ N := le_trans le_add_self hN
  set q := Nat.log ζ N with hq
  have hq1 : 1 ≤ q := Nat.log_pos (by omega) hN
  obtain ⟨K₁, K₂, hK₁, hK₁N, hK₂, hK₂N', hKD, hKq⟩ :=
    exists_K_split hD hN2 hL hq1 (Nat.log_le_self _ _)
  set K := K₁ * K₂ with hKdef
  have hK1 : 1 ≤ K := by nlinarith
  have hrate := rate_bound hs hD hN2 hL hK1 hq1 hζ2 (Nat.lt_pow_succ_log_self (by omega) N) hKq
  have hmax : ∀ c : ℝ, c ≤ max C₁ C₂ → 0 ≤ c →
      c * ((K : ℕ) : ℝ) ^ (-s) ≤ (Cn : ℝ) * approxRate s D N L := fun c hc hc0 ↦
    mul_le_of_rate hc hc0 hBs.le (Real.rpow_nonneg (by positivity) _) hrate hCnb
  by_cases hsmall : K < 2 * D + 1
  · -- the zero network suffices
    refine ⟨fun _ _ ↦ 0, zero_mem_fnnClass_mul hN2, fun x hx ↦ ?_⟩
    rw [sub_zero]
    exact (abs_le_of_small hs hK1 hsmall hf hx).trans (hmax C₁ (le_max_left _ _) (by positivity))
  · -- the local Taylor network, smoothed by the median
    obtain ⟨φ, hφ, hφx⟩ := hloc N L K₁ K₂ hN hL hK₁ hK₁N hK₂ hK₂N' (not_lt.1 hsmall) hKD f hf
    obtain ⟨φ', hφ'm, hφ'x⟩ := smooth_approx hs hD hK1 (not_lt.1 hsmall) ha hN2 hL hC hf hφ hφx
    exact ⟨φ', hφ'm, fun x hx ↦ (hφ'x x hx).trans (hmax C₂ (le_max_right _ _) (by positivity))⟩

private lemma approxRate_anti {s : ℝ} (hs : 0 < s) {D N N' L : ℕ} (hN : 2 ≤ N) (hNN : N ≤ N')
    (hL : 1 ≤ L) : approxRate s D N' L ≤ approxRate s D N L := by
  unfold approxRate
  have hN1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNN1 : (N : ℝ) ≤ N' := by exact_mod_cast hNN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog' : Real.log N ≤ Real.log N' := Real.log_le_log (by linarith) hNN1
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (Nat.cast_nonneg _))
  gcongr

/-- Theorem 3.1 (approximation) with the paper's additional claim that `A` and `C` are bounded by
a polynomial in `D` (whose degree and coefficient depend only on `s`). -/
theorem approximation_poly (s : ℝ) (hs : 0 < s) :
    ∃ (c k : ℕ), ∀ D : ℕ, 1 ≤ D → ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 1 ≤ C ∧
      A ≤ c * D ^ k ∧ C ≤ ((c * D ^ k : ℕ) : ℝ) ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L →
        ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
          ∃ φ ∈ fnnClass D 1 (A * N) (A * L) 1,
            ∀ x ∈ unitCube D, |f x - φ x 0| ≤ C * approxRate s D N L := by
  obtain ⟨Af, Cf, hAf, hCf, hcore⟩ := approximation_core s hs
  set ζ := 2 ^ (⌈s⌉₊ + 3) + 2 with hζ
  have hζ2 : 2 ≤ ζ := le_add_self
  obtain ⟨c, k, hck⟩ := (hAf.mul (PolyBd.const ζ)).add (hCf.add (PolyBd.const 1))
  refine ⟨c, k, fun D hD ↦ ?_⟩
  obtain ⟨hA₀, h⟩ := hcore D hD
  have hb := hck D hD
  simp only at hb
  refine ⟨Af D * ζ, max (Cf D : ℝ) 1, by positivity, le_max_right _ _, by omega, ?_, ?_⟩
  · refine max_le ?_ ?_
    · exact_mod_cast (show Cf D ≤ c * D ^ k by omega)
    · exact_mod_cast (show 1 ≤ c * D ^ k by omega)
  intro N L hN hL f hf
  obtain ⟨φ, hφ, hφx⟩ := h (ζ * N) L (by nlinarith) hL f hf
  refine ⟨φ, ?_, fun x hx ↦ ?_⟩
  · rw [← mul_assoc] at hφ
    exact fnnClass_le le_rfl (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
      le_rfl (le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul hA₀ hζ2) hN)) le_rfl hφ
  · have h1 := approxRate_anti (D := D) hs hN (show N ≤ ζ * N by nlinarith) hL
    have h0 : 0 ≤ approxRate s D (ζ * N) L := Real.rpow_nonneg (by positivity) _
    calc |f x - φ x 0| ≤ (Cf D : ℝ) * approxRate s D (ζ * N) L := hφx x hx
      _ ≤ max (Cf D : ℝ) 1 * approxRate s D (ζ * N) L := by gcongr; exact le_max_left _ _
      _ ≤ max (Cf D : ℝ) 1 * approxRate s D N L := by gcongr

/-- Theorem 3.1 (approximation). For `s > 0` and `D ≥ 1` there are `A ∈ ℕ₊` and `C ≥ 1`,
depending only on `s` and `D`, such that for all `N ≥ 2` and `L ≥ 1`, every
`f ∈ 𝓗₁^s([0,1]^D)` has a network `φ ∈ 𝓕_{D,1}(AN, AL, 1)` with
`sup_{x ∈ [0,1]^D} |f(x) - φ(x)| ≤ C ε_{N,L}`.

This is the paper's bound `sup_f inf_φ ‖f - φ‖_∞ ≤ C ε_{N,L}` with the infimum attained. -/
theorem approximation (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 1 ≤ C ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
        ∃ φ ∈ fnnClass D 1 (A * N) (A * L) 1,
          ∀ x ∈ unitCube D, |f x - φ x 0| ≤ C * approxRate s D N L := by
  obtain ⟨c, k, h⟩ := approximation_poly s hs
  obtain ⟨A, C, hA, hC, -, -, h'⟩ := h D hD
  exact ⟨A, C, hA, hC, h'⟩

end Papers.arxiv_2610_22693
