/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Gadgets

/-!
# Median smoothing (arXiv:2610.22693v1, Proposition 4.8)

Evaluating a network at `2D + 1` points shifted along the diagonal and taking the median
removes the errors on the trifling region `Ω_{K,δ}`.

The proof has two parts.

* Network realization: the shifted points `z_i = clip_{[0,1]^D}(x + (i - D) δ 1_D)` are computed
  by a one-hidden-layer network (parallel shifted clipping networks, Lemma A.7), the `2D + 1`
  copies of `φ` run in parallel, and the median network of Lemma A.5 combines their outputs;
  the parts are joined by Lemma A.1 (ii). Parallelization is carried out on the
  layer-by-layer description `Rep` of `fnnClass` from `NetworkCalculus.lean`.
* Approximation bound: in each coordinate at most one of the shifted values lies in a strip
  `(k/K - δ, k/K)`, so at most `D` of the `2D + 1` points lie in `Ω_{K,δ}`; the median is then
  squeezed between values within `ε + ω_f(Dδ)` of `f(x)`.

## Differences from the paper's proof

The shifted points use the generic shifted clipping networks of Lemma A.7 (parameters bounded
by `2`, absorbed by `B ≥ D + 1 ≥ 2`) instead of the explicit units
`σ(x_j + iδ) - σ(x_j + iδ - 1)` with parameters in `[-1, 1]`. The step "a clipped point in an
open strip inside `(0, 1)` was not clipped" is made explicit.
-/


public section

noncomputable section

open ReluNetwork
open scoped Matrix

namespace Papers.arxiv_2610_22693

/-! ### Elementary network constructions -/

private lemma fnnClass_add_const {d d' N L : ℕ} {B B' : ℝ} {f : (Fin d → ℝ) → Fin d' → ℝ}
    (hf : f ∈ fnnClass d d' N L B) (c : Fin d' → ℝ) (hBB' : B ≤ B')
    (hc : ∀ i, |c i| ≤ B' - B) : (fun x ↦ f x + c) ∈ fnnClass d d' N L B' := by
  obtain ⟨p, h₀, h₁, θ, v, hw, hθ, hv, rfl⟩ := hf
  refine ⟨p, h₀, h₁, θ, v + c, hw, hθ.mono hBB', fun i ↦ ?_, ?_⟩
  · have := hv i; have := hc i
    simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (by linarith)
  · funext x; simp [add_assoc]

private lemma fnnClass_fin_zero {d N L : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → Fin 0 → ℝ) : f ∈ fnnClass d 0 N L B := by
  classical
  let p : Fin (L + 2) → ℕ := fun i ↦ if i = 0 then d else 0
  have h₁ : p (Fin.last (L + 1)) = 0 := by simp [p]
  refine ⟨p, by simp [p], h₁, zeroParams L p, 0, fun i hi _ ↦ by simp [p, hi],
    isWeightBounded_zeroParams hB, fun i ↦ i.elim0, ?_⟩
  funext x i; exact i.elim0

private lemma rep_family {d m N L : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∀ (k : ℕ) (ψ : Fin k → (Fin m → ℝ) → Fin 1 → ℝ), (∀ i, ψ i ∈ Rep L m 1 N B) →
      ∀ (π : Fin k → Fin m → Fin d), (∀ i, Function.Injective (π i)) →
        (fun x i ↦ ψ i (x ∘ π i) 0) ∈ Rep L d k (k * N) B
  | 0, _, _, _, _ => by rw [← fnnClass_eq_rep]; exact fnnClass_fin_zero hB _
  | k + 1, ψ, hψ, π, hπ => by
    have ih := rep_family hB k (fun i ↦ ψ i.castSucc) (fun i ↦ hψ _)
      (fun i ↦ π i.castSucc) (fun i ↦ hπ _)
    have h := rep_parallel hB ih (rep_proj hB (hπ (Fin.last k)) (hψ (Fin.last k)))
    rw [← Nat.succ_mul] at h
    convert h using 1
    funext x j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have := Fin.append_right (fun i : Fin k ↦ ψ i.castSucc (x ∘ π i.castSucc) 0)
        (ψ (Fin.last k) (x ∘ π (Fin.last k))) 0
      convert this.symm using 2; rfl
    · have := Fin.append_left (fun i : Fin k ↦ ψ i.castSucc (x ∘ π i.castSucc) 0)
        (ψ (Fin.last k) (x ∘ π (Fin.last k))) i
      convert this.symm using 2; rfl

/-! ### Diagonal shifts and the trifling region -/

/-- The shift `(i - D) δ` of the `i`-th diagonal point, `i ∈ {0, …, 2D}`. -/
private def diagShift (D : ℕ) (δ : ℝ) (i : Fin (2 * D + 1)) : ℝ := ((i : ℝ) - D) * δ

/-- The diagonally shifted point `z_i = clip_{[0,1]^D}(x + (i - D) δ 1_D)`. -/
private def diagPt (D : ℕ) (δ : ℝ) (x : Fin D → ℝ) (i : Fin (2 * D + 1)) : Fin D → ℝ :=
  fun j ↦ clip 0 1 (x j + diagShift D δ i)

private lemma abs_diagShift_le {D : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin (2 * D + 1)) :
    |diagShift D δ i| ≤ D * δ := by
  have hi : (i : ℝ) ≤ 2 * D := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [diagShift, abs_mul, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hδ

private lemma clip_zero_one_mem (t : ℝ) : clip 0 1 t ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [clip, Set.mem_Icc, le_min_iff, min_le_iff]
  exact ⟨⟨le_max_right _ _, zero_le_one⟩, Or.inr le_rfl⟩

private lemma diagPt_mem {D : ℕ} (δ : ℝ) (x : Fin D → ℝ) (i : Fin (2 * D + 1)) :
    diagPt D δ x i ∈ unitCube D :=
  ⟨fun _ ↦ (clip_zero_one_mem _).1, fun _ ↦ (clip_zero_one_mem _).2⟩

private lemma abs_sub_clip_le {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |a - clip 0 1 (a + s)| ≤ |s| := by
  obtain ⟨ha0, ha1⟩ := ha
  simp only [clip]
  rcases le_total (a + s) 0 with h | h
  · rw [max_eq_right h, min_eq_left zero_le_one, abs_le, abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left h]
    rcases le_total (a + s) 1 with h' | h'
    · rw [min_eq_left h', show a - (a + s) = -s by ring, abs_neg]
    · rw [min_eq_right h', abs_le, abs_of_nonneg (by linarith)]
      constructor <;> linarith

private lemma norm_sub_diagPt_le {D : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {x : Fin D → ℝ}
    (hx : x ∈ unitCube D) (i : Fin (2 * D + 1)) : ‖x - diagPt D δ x i‖ ≤ D * δ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (abs_sub_clip_le ⟨hx.1 j, hx.2 j⟩).trans (abs_diagShift_le hδ i)

private lemma mem_Ioo_of_clip_mem_Ioo {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : clip 0 1 t ∈ Set.Ioo a b) : t ∈ Set.Ioo a b := by
  obtain ⟨h1, h2⟩ := h
  simp only [clip] at h1 h2
  have h0 : 0 < t := by
    by_contra h0; push Not at h0
    rw [max_eq_right h0, min_eq_left zero_le_one] at h1; linarith
  have ht : t < 1 := by
    by_contra ht; push Not at ht
    rw [max_eq_left h0.le, min_eq_right ht] at h2; linarith
  rw [max_eq_left h0.le, min_eq_left ht.le] at h1 h2
  exact ⟨h1, h2⟩

/-- Integer core of the strip argument: distinct diagonal shifts cannot hit two strips. -/
private lemma strip_core {D : ℕ} {δ r : ℝ} (hδ : 0 < δ) (hr : (2 * D + 1) * δ ≤ r)
    {e m : ℤ} (he : |e| ≤ 2 * D) (he0 : e ≠ 0) (h₁ : (m : ℝ) * r - δ < e * δ)
    (h₂ : (e : ℝ) * δ < m * r + δ) : False := by
  have he' : |(e : ℝ)| ≤ 2 * D := by exact_mod_cast he
  obtain ⟨hel, heu⟩ := abs_le.mp he'
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hu : (e : ℝ) * δ ≤ 2 * D * δ := mul_le_mul_of_nonneg_right heu hδ.le
  have hl : -(2 * D * δ) ≤ (e : ℝ) * δ := by nlinarith
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · rcases lt_or_gt_of_ne he0 with he1 | he1
    · have : (e : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt he1
      push_cast at h₁; nlinarith
    · have : (1 : ℝ) ≤ e := by exact_mod_cast he1
      push_cast at h₂; nlinarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith


private lemma two_D_add_one_mul_le {D K : ℕ} {δ : ℝ} (hK : 1 ≤ K)
    (hδK : δ ≤ 1 / ((2 * D + 1) * K)) : (2 * D + 1) * δ ≤ 1 / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ (by positivity)] at hδK
  rw [le_div_iff₀ hK0]
  linarith

/-- In each coordinate, at most one diagonal shift falls into a strip `(k/K - δ, k/K)`. -/
private lemma strip_unique {D K : ℕ} {δ a : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hδK : δ ≤ 1 / ((2 * D + 1) * K)) {i i' : Fin (2 * D + 1)} {k k' : ℕ}
    (hk : k ∈ Finset.Icc 1 (K - 1)) (hk' : k' ∈ Finset.Icc 1 (K - 1))
    (h : clip 0 1 (a + diagShift D δ i) ∈ Set.Ioo ((k : ℝ) / K - δ) ((k : ℝ) / K))
    (h' : clip 0 1 (a + diagShift D δ i') ∈ Set.Ioo ((k' : ℝ) / K - δ) ((k' : ℝ) / K)) :
    i = i' := by
  have hr := two_D_add_one_mul_le hK hδK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hlo : ∀ k ∈ Finset.Icc 1 (K - 1), 0 ≤ (k : ℝ) / K - δ := by
    intro k hk
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have : 1 / (K : ℝ) ≤ k / K := div_le_div_of_nonneg_right h1 hK0.le
    have : δ ≤ (2 * D + 1) * δ := by nlinarith
    linarith
  have hhi : ∀ k ∈ Finset.Icc 1 (K - 1), (k : ℝ) / K ≤ 1 := by
    intro k hk
    rw [div_le_one hK0]
    exact_mod_cast (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
  obtain ⟨h1, h2⟩ := mem_Ioo_of_clip_mem_Ioo (hlo k hk) (hhi k hk) h
  obtain ⟨h1', h2'⟩ := mem_Ioo_of_clip_mem_Ioo (hlo k' hk') (hhi k' hk') h'
  by_contra hne
  have hne' : (i : ℕ) ≠ i' := fun h ↦ hne (Fin.ext h)
  have hi := i.2
  have hi' := i'.2
  refine strip_core (D := D) (r := 1 / K) (e := (i' : ℤ) - i) (m := (k' : ℤ) - k) hδ hr
    (abs_le.mpr ⟨by omega, by omega⟩) (by omega) ?_ ?_
  · simp only [diagShift] at h1 h2 h1' h2'
    push_cast
    have : ((k' : ℝ) - k) * (1 / K) = k' / K - k / K := by ring
    nlinarith
  · simp only [diagShift] at h1 h2 h1' h2'
    push_cast
    have : ((k' : ℝ) - k) * (1 / K) = k' / K - k / K := by ring
    nlinarith

open Classical in
/-- At most `D` of the `2D + 1` diagonal points lie in the trifling region. -/
private lemma card_bad_le {D K : ℕ} {δ : ℝ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hδK : δ ≤ 1 / ((2 * D + 1) * K)) (x : Fin D → ℝ) :
    (Finset.univ.filter fun i ↦ diagPt D δ x i ∈ triflingRegion D K δ).card ≤ D := by
  let P : Fin (2 * D + 1) → Fin D → Prop := fun i j ↦ ∃ k ∈ Finset.Icc 1 (K - 1),
    diagPt D δ x i j ∈ Set.Ioo ((k : ℝ) / K - δ) ((k : ℝ) / K)
  let g : Fin (2 * D + 1) → Fin D := fun i ↦
    if h : ∃ j, P i j then h.choose else ⟨0, by omega⟩
  have hg : ∀ i, (∃ j, P i j) → P i (g i) := by
    intro i h
    simp only [g, h, dite_true]
    exact h.choose_spec
  have := Finset.card_le_card_of_injOn g
    (s := Finset.univ.filter fun i ↦ diagPt D δ x i ∈ triflingRegion D K δ)
    (t := Finset.univ) (by simp) ?_
  · simpa using this
  intro i hi i' hi' hgi
  replace hi := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
  replace hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).2
  obtain ⟨k, hk, hmem⟩ := hg i hi.2
  obtain ⟨k', hk', hmem'⟩ := hg i' hi'.2
  rw [hgi] at hmem
  exact strip_unique hK hδ hδK hk hk' hmem hmem'

private lemma abs_sub_le_modulus {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube D)) {r : ℝ} {x y : Fin D → ℝ} (hx : x ∈ unitCube D)
    (hy : y ∈ unitCube D) (hxy : ‖x - y‖ ≤ r) : |f x - f y| ≤ modulusOfContinuity f r := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (unitCube D)).exists_bound_of_continuousOn hf
  refine le_csSup ⟨2 * C, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
  rintro t ⟨x, hx, y, hy, -, rfl⟩
  have h1 := hC x hx
  have h2 := hC y hy
  rw [Real.norm_eq_abs] at h1 h2
  exact (abs_sub _ _).trans (by linarith)

/-- If `D + 1` of the `2D + 1` values lie within `M` of `c`, so does their median. -/
private lemma abs_sub_le_of_isMedian {D : ℕ} {y : Fin (2 * D + 1) → ℝ} {t c M : ℝ}
    (ht : IsMedian y t) (C : Finset (Fin (2 * D + 1))) (hC : D + 1 ≤ C.card)
    (hy : ∀ i ∈ C, |y i - c| ≤ M) : |t - c| ≤ M := by
  classical
  obtain ⟨-, hlt, hgt⟩ := ht
  have hn : (2 * D + 1) / 2 = D := by omega
  rw [hn] at hlt hgt
  rw [abs_le]
  constructor
  · by_contra h
    push Not at h
    have : C ⊆ Finset.univ.filter fun j ↦ t < y j := by
      intro i hi
      have := abs_le.mp (hy i hi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have := Finset.card_le_card this
    omega
  · by_contra h
    push Not at h
    have : C ⊆ Finset.univ.filter fun j ↦ y j < t := by
      intro i hi
      have := abs_le.mp (hy i hi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have := Finset.card_le_card this
    omega


/-! ### Proposition 4.8 -/

/-- The shifted clipping `t ↦ clip_{[0,1]}(t + s)` as a network in `𝓕_{1,1}(2, 1, 2)`. -/
private lemma exists_fnnClass_clipShift {s : ℝ} (hs : |s| ≤ 1 / 2) :
    ∃ ψ ∈ fnnClass 1 1 2 1 2, ∀ y : Fin 1 → ℝ, ψ y 0 = clip 0 1 (y 0 + s) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  obtain ⟨g, hg, hgv⟩ := exists_fnnClass_clip (c := -s) (d := 1 - s) (by linarith)
  have hM : max 1 (max |-s| |1 - s|) ≤ 3 / 2 := by
    rw [abs_neg]
    refine max_le (by norm_num) (max_le (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩))
  refine ⟨_, fnnClass_add_const hg (fun _ ↦ s) (by linarith) (fun _ ↦ by linarith), ?_⟩
  intro y
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  simp only [Pi.add_apply]
  rw [hy, hgv]
  simp only [clip]
  rw [← min_add_add_right, ← max_add_add_right, neg_add_cancel, sub_add_cancel]

private lemma D_mul_le_half {D K : ℕ} {δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hδK : δ ≤ 1 / ((2 * D + 1) * K)) : (D : ℝ) * δ ≤ 1 / 2 := by
  have h1 := two_D_add_one_mul_le hK hδK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hK1
  nlinarith

/-- A median of the values of `φ` at the `2D + 1` shifted points approximates `f x`: at most
`D` of the points lie in the trifling region. -/
private lemma abs_median_sub_le {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) {ε δ : ℝ} (hδ : 0 < δ)
    (hδK : δ ≤ 1 / ((2 * D + 1) * K)) {f : (Fin D → ℝ) → ℝ} (hf : ContinuousOn f (unitCube D))
    {φ : (Fin D → ℝ) → Fin 1 → ℝ}
    (happrox : ∀ x ∈ unitCube D \ triflingRegion D K δ, |φ x 0 - f x| ≤ ε)
    {x : Fin D → ℝ} (hx : x ∈ unitCube D) {t : ℝ}
    (ht : IsMedian (fun i ↦ φ (diagPt D δ x i) 0) t) :
    |t - f x| ≤ ε + modulusOfContinuity f (D * δ) := by
  classical
  set y : Fin (2 * D + 1) → ℝ := fun i ↦ φ (diagPt D δ x i) 0 with hy
  let C := Finset.univ.filter fun i ↦ diagPt D δ x i ∉ triflingRegion D K δ
  have hC : D + 1 ≤ C.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i ↦ diagPt D δ x i ∈ triflingRegion D K δ)
    have h2 := card_bad_le hD hK hδ hδK x
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have : C.card = (Finset.univ.filter fun i ↦ ¬diagPt D δ x i ∈ triflingRegion D K δ).card :=
      rfl
    omega
  refine abs_sub_le_of_isMedian ht C hC fun i hi ↦ ?_
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h1 := happrox (diagPt D δ x i) ⟨diagPt_mem δ x i, hi⟩
  have h2 := abs_sub_le_modulus (r := D * δ) hf (diagPt_mem δ x i) hx
    (by rw [norm_sub_rev]; exact norm_sub_diagPt_le hδ.le hx i)
  calc |y i - f x| = |(φ (diagPt D δ x i) 0 - f (diagPt D δ x i)) +
        (f (diagPt D δ x i) - f x)| := by simp only [y]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- Proposition 4.8 (median smoothing). Let `ε > 0`, `K ≥ 1`,
`δ ∈ (0, 1/((2D+1)K)]`, `f ∈ C([0,1]^D)`, and `φ ∈ 𝓕_{D,1}(N, L, B)` with `N ≥ 2D + 2`,
`B ≥ D + 1`, and `|φ - f| ≤ ε` on `[0,1]^D \ Ω_{K,δ}`. Then there is
`φ̃ ∈ 𝓕_{D,1}((2D+1)N, L + 2⌈log₂(2D+1)⌉ + 8, B)` with `|φ̃ - f| ≤ ε + ω_f(Dδ)` on
`[0,1]^D`. -/
theorem medianSmoothing {D N L K : ℕ} (hD : 1 ≤ D) {B ε δ : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδK : δ ≤ 1 / ((2 * D + 1) * K))
    {f : (Fin D → ℝ) → ℝ} (hf : ContinuousOn f (unitCube D))
    {φ : (Fin D → ℝ) → Fin 1 → ℝ} (hφ : φ ∈ fnnClass D 1 N L B) (hN : 2 * D + 2 ≤ N)
    (hB : (D : ℝ) + 1 ≤ B)
    (happrox : ∀ x ∈ unitCube D \ triflingRegion D K δ, |φ x 0 - f x| ≤ ε) :
    ∃ φ' ∈ fnnClass D 1 ((2 * D + 1) * N) (L + 2 * Nat.clog 2 (2 * D + 1) + 8) B,
      ∀ x ∈ unitCube D, |φ' x 0 - f x| ≤ ε + modulusOfContinuity f (D * δ) := by
  classical
  have _ := hε
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hDδ := D_mul_le_half hK hδ hδK
  -- The three parts of the network.
  obtain ⟨med, hmed, hmedv⟩ := exists_fnnClass_median hD
  let e : Fin (2 * D + 1) × Fin D ≃ Fin ((2 * D + 1) * D) := finProdFinEquiv
  have hΦ := rep_family (d := (2 * D + 1) * D) hB0 (2 * D + 1) (fun _ ↦ φ)
    (fun _ ↦ by rw [← fnnClass_eq_rep]; exact hφ) (fun i j ↦ e (i, j))
    (fun i j j' h ↦ by simpa using e.injective h)
  rw [← fnnClass_eq_rep] at hΦ
  choose ψ hψ hψv using fun i : Fin (2 * D + 1) ↦
    exists_fnnClass_clipShift ((abs_diagShift_le (D := D) hδ.le i).trans hDδ)
  have hZ := rep_family (d := D) (zero_le_two : (0 : ℝ) ≤ 2) ((2 * D + 1) * D)
    (fun q ↦ ψ (e.symm q).1) (fun q ↦ by rw [← fnnClass_eq_rep]; exact hψ _)
    (fun q _ ↦ (e.symm q).2) (fun q a b _ ↦ Subsingleton.elim a b)
  rw [← fnnClass_eq_rep] at hZ
  have hmedB : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1 := fnnClass_comp hB1 hmedB hΦ hmed
  have h2 := fnnClass_comp one_le_two (hB1.trans (le_max_left _ _)) hZ h1
  have hL : 1 + (L + (2 * Nat.clog 2 (2 * D + 1) + 5) + 1) + 1 =
      L + 2 * Nat.clog 2 (2 * D + 1) + 8 := by ring
  rw [hL] at h2
  refine ⟨_, fnnClass_mono_WB ?_ ?_ h2, fun x hx ↦ ?_⟩
  · refine max_le (max_le ?_ (max_le (max_le le_rfl ?_) ?_)) ?_ <;> nlinarith
  · refine max_le (by linarith) (max_le le_rfl ?_)
    push_cast; linarith
  -- The approximation bound.
  set y : Fin (2 * D + 1) → ℝ := fun i ↦ φ (diagPt D δ x i) 0 with hy
  have hcomp : (fun i ↦ φ ((fun q ↦ ψ (e.symm q).1 ((fun _ ↦ x (e.symm q).2)) 0) ∘
      fun j ↦ e (i, j)) 0) = y := by
    funext i
    simp only [y]
    congr 1
    funext j
    simp [hψv, diagPt]
  simp only [Function.comp_def] at hcomp ⊢
  rw [hcomp]
  exact abs_median_sub_le hD hK hδ hδK hf happrox hx (hmedv y)

end Papers.arxiv_2610_22693
