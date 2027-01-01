/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Three.SegmentFrame
public import Papers.HeineShephard.Three.SignDegree

/-!
# Degree obstruction at the end of §3

A strictly positive n by (n−1) matrix W sends a fixed invertible mixed-area form
A to a boundary point W A Wᵀ. For n ≥ 3 we use the segment matrix on p. 13.
For n = 2 a single body of area one suffices. For n = 1 the boundary is zero.
A finite sign test must therefore have a nonzero factor vanishing at every
such point. Pull the product back along this
polynomial map. One factor vanishes identically, now for arbitrary real W.

Diagonalizing A lets us vary n−1 of the eigenvalues in a given orthonormal
basis through scaled squares. Thus this same factor vanishes on all singular
symmetric matrices. If its degree were less than n it would vanish identically.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Planar.SignDegree

open Finset Matrix Filter Topology MvPolynomial

variable {n : ℕ} {σ : Type}

private theorem choose_pairs (e : Sym2 (Fin n) ≃ σ) :
    ∃ r : σ → Fin n × Fin n, ∀ k, e s((r k).1, (r k).2) = k := by
  have h (k : σ) : ∃ t : Fin n × Fin n, e s(t.1, t.2) = k := by
    obtain ⟨z, rfl⟩ := e.surjective k
    induction z using Sym2.inductionOn with
    | _ i j => exact ⟨(i, j), rfl⟩
  exact Classical.axiomOfChoice h

private def entries (r : σ → Fin n × Fin n) (B : Mat n) (k : σ) : ℝ :=
  B (r k).1 (r k).2

private theorem read_entries {e : Sym2 (Fin n) ≃ σ} {r : σ → Fin n × Fin n}
    (hr : ∀ k, e s((r k).1, (r k).2) = k) {B : Mat n} (hb : B.IsSymm) :
    symEntries e (entries r B) = B := by
  obtain ⟨x, rfl⟩ := symEntries_surj e hb
  simp [entries, symEntries, hr]

private theorem diagonal_entry (a : Vec n) (V : Fin n → Vec n) (i j : Fin n) :
    gram (diagonal a) V i j = ∑ k, V i k * (a k * V j k) := by
  rw [gram_apply, pairing_dot, dotProduct]
  simp only [mulVec_diagonal]

private def pencil (V : Fin n → Vec n) (i j : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ k, C (V i k * V j k) * MvPolynomial.X k

private theorem pencil_degree (V : Fin n → Vec n) (i j : Fin n) :
    (pencil V i j).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X, zero_add]

private theorem pencil_eval (r : σ → Fin n × Fin n) (V : Fin n → Vec n)
    (x : Vec n) (p : MvPolynomial σ ℝ) :
    eval x (aeval (fun k => pencil V (r k).1 (r k).2) p) =
      eval (entries r (gram (diagonal x) V)) p := by
  rw [eval_subst]
  congr 2
  funext k
  simp only [pencil, map_sum, map_mul, eval_C, eval_X, entries, diagonal_entry]
  exact sum_congr rfl fun i _ => by ring

private theorem scaled_image {A : Mat n} (Q : Fin n → Vec n) (a : Vec n)
    (he : gram A Q = diagonal a) (V : Fin (n + 1) → Vec (n + 1))
    (s : Fin (n + 1)) (t : Vec n) :
    ∃ W : Fin (n + 1) → Vec n,
      gram (diagonal (s.insertNth 0 (fun i => a i * t i ^ 2))) V = gram A W := by
  let U (i : Fin (n + 1)) (k : Fin n) := t k * V i (s.succAbove k)
  refine ⟨fun i => (Matrix.of Q)ᵀ *ᵥ U i, ?_⟩
  ext i j
  rw [diagonal_entry, gram_apply, ← gram_pair, he, pairing_dot, dotProduct,
    Fin.sum_univ_succAbove _ s]
  simp only [Fin.insertNth_apply_same, zero_mul, mul_zero, zero_add,
    Fin.insertNth_apply_succAbove, mulVec_diagonal, U]
  exact sum_congr rfl fun k _ => by ring

private theorem pullback_vanish {e : Sym2 (Fin (n + 1)) ≃ σ}
    {r : σ → Fin (n + 1) × Fin (n + 1)} (hr : ∀ k, e s((r k).1, (r k).2) = k)
    {A : Mat n} (Q : Fin n → Vec n) (a : Vec n) (ha : ∀ i, a i ≠ 0)
    (he : gram A Q = diagonal a) (p : MvPolynomial σ ℝ)
    (hz : ∀ W : Fin (n + 1) → Vec n, eval (entries r (gram A W)) p = 0) :
    ∀ x : σ → ℝ, (symEntries e x).det = 0 ∨ p.totalDegree < n + 1 → eval x p = 0 := by
  intro x h
  let B := symEntries e x
  have hb : B.IsHermitian := isHermitian_iff_isSymm.mpr (symEntries_symm e x)
  let V : Mat (n + 1) := hb.eigenvectorUnitary
  have hspec : gram (diagonal hb.eigenvalues) V = B := by
    erw [gram_eq]
    change V * diagonal hb.eigenvalues * Vᵀ = B
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, V] using
      hb.spectral_theorem.symm
  let u := fun k => pencil V (r k).1 (r k).2
  have hzero : ∀ (s : Fin (n + 1)) (y : Vec (n + 1)), y s = 0 →
      eval y (aeval u p) = 0 := by
    refine hyperplanes_of_scaled_squares _ a ha fun s t => ?_
    obtain ⟨W, hw⟩ := scaled_image Q a he V s t
    unfold u
    erw [pencil_eval, hw, hz]
  have hfin := pencil_eval r V hb.eigenvalues p
  have heq : entries r B = x := by funext i; simp [entries, B, symEntries, hr]
  erw [hspec, heq] at hfin
  rw [← hfin]
  change eval hb.eigenvalues (aeval u p) = 0
  rcases h with h | h
  · have hh : ∏ i, hb.eigenvalues i = 0 := by
      simpa using hb.det_eq_prod_eigenvalues.symm.trans h
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hh
    exact hzero i _ hi
  · have hl := (subst_degree u (fun _ => pencil_degree _ _ _) p).trans_lt h
    rw [zero_of_hyperplanes _ hl hzero, map_zero]

private def rectangular (A : Mat n) (i j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1) × Fin n) ℝ :=
  ∑ k, ∑ l, MvPolynomial.X (i, k) * C (A k l) * MvPolynomial.X (j, l)

private theorem rectangular_eval (r : σ → Fin (n + 1) × Fin (n + 1))
    (A : Mat n) (x : Fin (n + 1) × Fin n → ℝ) (p : MvPolynomial σ ℝ) :
    eval x (aeval (fun k => rectangular A (r k).1 (r k).2) p) =
      eval (entries r (gram A (Function.curry x))) p := by
  rw [eval_subst]
  congr 2
  funext k
  simp only [rectangular, map_sum, map_mul, eval_C, eval_X, entries, gram_apply,
    pairing_sum, Function.curry_apply]

private theorem sign_constant {f : ℝ → ℝ} (hf : Continuous f) (hn : f 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), SignType.sign (f 0) = SignType.sign (f t) := by
  have ht := (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  rcases hn.lt_or_gt with h | h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with t h'
    simp [h, h']
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with t h'
    simp [h, h']

private theorem vanish_boundary {e : Sym2 (Fin n) ≃ σ} {r : σ → Fin n × Fin n}
    (hr : ∀ k, e s((r k).1, (r k).2) = k)
    (F : Finset (MvPolynomial σ ℝ)) (accept : (F → SignType) → Prop)
    (test : ∀ x : σ → ℝ, IsMixedArea (symEntries e x) ↔
      accept (fun p : F => SignType.sign (eval x p.val)))
    {B : Mat n} (hb : B.IsSymm) (hin : IsMixedArea B)
    {D : Mat n} (hd : D.IsSymm) (hout : ∀ t : ℝ, 0 < t → ¬IsMixedArea (B + t • D)) :
    ∃ p ∈ F, p ≠ 0 ∧ eval (entries r B) p = 0 := by
  by_contra! h
  let x (t : ℝ) := entries r (B + t • D)
  have he (t : ℝ) : symEntries e (x t) = B + t • D :=
    read_entries hr (hb.add (hd.smul t))
  have hx : Continuous x := by
    unfold x entries
    exact continuous_pi fun i => by simp only [Matrix.add_apply, Matrix.smul_apply]; fun_prop
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : F,
      SignType.sign (eval (x 0) p.val) = SignType.sign (eval (x t) p.val) := by
    refine Filter.eventually_all.mpr fun p => ?_
    by_cases hz : p.val = 0
    · simp [hz]
    · apply sign_constant ((MvPolynomial.continuous_eval p.val).comp hx)
      simpa [x] using h p.val p.property hz
  obtain ⟨t, hsign, ht⟩ := (hs.and self_mem_nhdsWithin).exists
  apply hout t ht
  rw [← he, test, ← funext hsign, ← test, he, zero_smul, add_zero]
  exact hin

private theorem frame (m : ℕ) :
    ∃ (A : Mat m) (Q : Fin m → Vec m) (a : Vec m),
      Realized A ∧ Nonnegative A ∧ (0 < m → ∃ i j, 0 < A i j) ∧
      (∀ k, a k ≠ 0) ∧ gram A Q = diagonal a := by
  by_cases hm : 2 ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨A, Q, a, ha, hn, hp, hd, he⟩ := segment_frame k
    exact ⟨A, Q, a, ha, hn, fun _ => hp, hd, he⟩
  refine ⟨Matrix.of (fun _ _ => 1), unitVec, 1, Realized.rankOne 1 (fun _ => zero_le_one)
    (fun _ _ => (one_mul _).symm), fun _ _ => zero_le_one,
    fun h => ⟨⟨0, h⟩, ⟨0, h⟩, zero_lt_one⟩, fun _ => one_ne_zero, ?_⟩
  ext i j
  have hij : i = j := by omega
  rw [hij, gram_apply, pairing_unitVec, diagonal_apply_eq]
  rfl

/-- A nonzero member of any finite sign test vanishes identically after the
rectangular substitution. This is a polynomial identity for all real W. -/
private theorem vanish_pullback {e : Sym2 (Fin (n + 1)) ≃ σ}
    {r : σ → Fin (n + 1) × Fin (n + 1)} (hr : ∀ k, e s((r k).1, (r k).2) = k)
    (F : Finset (MvPolynomial σ ℝ)) (accept : (F → SignType) → Prop)
    (test : ∀ x : σ → ℝ, IsMixedArea (symEntries e x) ↔
      accept (fun p : F => SignType.sign (eval x p.val)))
    {A : Mat n} (ha : Realized A) (hn : Nonnegative A) (hp : 0 < n → ∃ i j, 0 < A i j) :
    ∃ p ∈ F, p ≠ 0 ∧ ∀ W : Fin (n + 1) → Vec n, eval (entries r (gram A W)) p = 0 := by
  classical
  let u := fun k => rectangular A (r k).1 (r k).2
  let G := F.filter fun p => p ≠ 0
  have hprod : ∏ p ∈ G, aeval u p = 0 := by
    refine funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0) fun x hx => ?_
    have hw (i j) : 0 < Function.curry x i j := hx (i, j) (Set.mem_univ _)
    have hv : ∃ p ∈ F, p ≠ 0 ∧ eval (entries r (gram A (Function.curry x))) p = 0 := by
      by_cases h : 0 < n
      · obtain ⟨hin, z, _, _, hout⟩ := boundary_image ha hn (hp h) _ hw
        refine vanish_boundary hr F accept test (gram_symm ha.symm _) hin ?_ hout
        exact Matrix.IsSymm.ext fun i j => mul_comm (z j) (z i)
      · obtain rfl : n = 0 := by omega
        have he : gram A (Function.curry x) = 0 := by
          ext i j
          rw [gram_apply, pairing_sum]
          simp
        rw [he]
        refine vanish_boundary hr F accept test isSymm_zero (realized_zero 1).isMixed
          isSymm_one.neg ?_
        rintro t ht ⟨K, hK⟩
        have hvol : 0 ≤ quad (0 + t • (-1 : Mat 1)) 1 := by
          rw [hK 1 (fun _ => zero_le_one)]
          exact VolumePolynomials.bodyVolume_nonneg _
        simp [quad] at hvol
        linarith
    obtain ⟨p, hF, hne, hz⟩ := hv
    rw [map_prod, map_zero]
    refine prod_eq_zero_iff.mpr ⟨p, mem_filter.mpr ⟨hF, hne⟩, ?_⟩
    exact (rectangular_eval r A x p).trans hz
  obtain ⟨p, hG, hz⟩ := prod_eq_zero_iff.mp hprod
  obtain ⟨hF, hp⟩ := mem_filter.mp hG
  refine ⟨p, hF, hp, fun W => ?_⟩
  have h := rectangular_eval r A (Function.uncurry W) p
  erw [hz, map_zero] at h
  exact h.symm

/-- The factor on p. 14 vanishes on every real singular symmetric matrix.
The proof uses real spectral coordinates and bypasses complexification. -/
theorem singular_factor (hn : 0 < n) (e : Sym2 (Fin n) ≃ σ)
    (F : Finset (MvPolynomial σ ℝ)) (accept : (F → SignType) → Prop)
    (test : ∀ x : σ → ℝ, IsMixedArea (symEntries e x) ↔
      accept (fun p : F => SignType.sign (eval x p.val))) :
    ∃ p ∈ F, p ≠ 0 ∧ n ≤ p.totalDegree ∧
      ∀ x : σ → ℝ, (symEntries e x).det = 0 → eval x p = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨r, hr⟩ := choose_pairs e
  obtain ⟨A, Q, a, ha, hnn, hp, hd, he⟩ := frame m
  obtain ⟨p, hF, hne, hz⟩ := vanish_pullback hr F accept test ha hnn hp
  have hv := pullback_vanish hr Q a hd he p hz
  refine ⟨p, hF, hne, ?_, fun x hx => hv x (.inl hx)⟩
  by_contra! h
  exact hne (MvPolynomial.funext fun x => by rw [hv x (.inr h), map_zero])

/-- End of §3, pp. 13–14. Any finite Boolean combination of polynomial
inequalities in the independent entries of a symmetric matrix which recognizes
mixed-area matrices must involve a nonzero polynomial of degree at least n.
The ordering of the independent entries is arbitrary. -/
theorem degree_obstruction (hn : 0 < n) (e : Sym2 (Fin n) ≃ σ)
    (F : Finset (MvPolynomial σ ℝ)) (accept : (F → SignType) → Prop)
    (test : ∀ x : σ → ℝ, IsMixedArea (symEntries e x) ↔
      accept (fun p : F => SignType.sign (eval x p.val))) :
    ∃ p ∈ F, p ≠ 0 ∧ n ≤ p.totalDegree := by
  obtain ⟨p, hF, hne, hd, _⟩ := singular_factor hn e F accept test
  exact ⟨p, hF, hne, hd⟩

end Papers.HeineShephard.Planar.SignDegree

end

end
