/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.NetworkCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Network gadgets (arXiv:2610.22693v1, Appendix A, Lemmas A.3–A.8)

ReLU realization of continuous piecewise-linear functions (Lemma A.3), maximum and
maximum-norm networks (Lemma A.4), median networks (Lemma A.5), scalar amplification
(Lemma A.6), clipping (Lemma A.7), and discrete selection networks (Lemma A.8).

## Differences from the paper's proofs

* Lemma A.4: on a level with an odd number of entries, the last entry is paired with itself.
* Lemma A.5: the two copies of `φ_max` form one blockwise maximum network, and two padding
  layers give the stated depth. The order statistics come from `Tuple.sortDesc`, and
  `isMedian_sortDesc` shows that `y_(m+1)` is a median in the sense of `IsMedian`.
* Lemma A.6: `A` is split into `t + 3` equal factors `A^{1/(t+3)} ≤ N`, one for each affine map,
  instead of `t` factors in `[1, N]`.
-/


public section

noncomputable section

open ReluNetwork
open scoped Matrix

namespace Papers.arxiv_2610_22693

/-! ### Explicit network constructions

`NetOn e d' N L B G` says that `G`, whose inputs are indexed through `e : ι ≃ Fin d`, is
realized by a network in `𝓕_{d,d'}(N, L, B)`. Networks are built layer by layer with
`netOn_affine` (depth `0`) and `netOn_cons` (prepend a hidden layer indexed by any finite
type). -/

/-- Depth-`0` networks: affine maps, with input coordinates indexed through `e`. -/
theorem mem_fnnClass_affine {ι : Type*} [Fintype ι] {d d' N : ℕ} {B : ℝ} (e : ι ≃ Fin d)
    (C : Fin d' → ι → ℝ) (v : Fin d' → ℝ) (hC : ∀ o k, |C o k| ≤ B) (hv : ∀ o, |v o| ≤ B) :
    (fun x : Fin d → ℝ ↦ fun o ↦ ∑ k, C o k * x (e k) + v o) ∈ fnnClass d d' N 0 B := by
  refine ⟨![d, d'], rfl, rfl, linParams (Matrix.of fun o i ↦ C o (e.symm i)), v, ?_,
    ⟨fun j ↦ ?_, fun j ↦ j.elim0⟩, hv, ?_⟩
  · intro i h0 hl; fin_cases i <;> simp_all
  · obtain rfl : j = 0 := Fin.eq_zero j
    intro i k; exact hC _ _
  · funext x o
    rw [eval_zero]
    simp only [Pi.add_apply]
    congr 1
    change _ = ∑ i, C o (e.symm i) * x i
    exact (e.symm.sum_comp _).symm.trans (by simp)

/-- Prepending a hidden layer whose units are indexed by `κ ≃ Fin n`. -/
theorem mem_fnnClass_cons {ι κ : Type*} [Fintype ι] {d n d' N L : ℕ} {B : ℝ}
    (e₀ : ι ≃ Fin d) (e : κ ≃ Fin n) (A : κ → ι → ℝ) (s : κ → ℝ) (G : (κ → ℝ) → Fin d' → ℝ)
    (hG : (fun z : Fin n → ℝ ↦ G (z ∘ e)) ∈ fnnClass n d' N L B) (hn : n ≤ N)
    (hA : ∀ u k, |A u k| ≤ B) (hs : ∀ u, |s u| ≤ B) :
    (fun x : Fin d → ℝ ↦ G (fun u ↦ Real.relu (∑ k, A u k * x (e₀ k) - s u))) ∈
      fnnClass d d' N (L + 1) B := by
  obtain ⟨q, hq0, hq1, θ, v, hw, hθ, hv, hGe⟩ := hG
  set A' : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j ↦ A (e.symm i) (e₀.symm j)
  set s' : Fin n → ℝ := fun i ↦ s (e.symm i)
  refine ⟨Fin.cons d q, rfl, (hq1 : (Fin.cons d q : Fin (L + 3) → ℕ) (Fin.last (L + 2)) = d'),
    consParams A' s' θ hq0, v, ?_, ?_, hv, ?_⟩
  · intro i hi0 hil
    induction i using Fin.cases with
    | zero => exact absurd rfl hi0
    | succ j =>
      by_cases hj : j = 0
      · subst hj; simpa [hq0] using hn
      · exact hw j hj (by simpa [Fin.ext_iff] using hil)
  · constructor
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro i k; exact hA _ _
      · exact hθ.1 j
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro i; exact hs _
      · exact hθ.2 j
  · funext x
    rw [eval_consParams]
    have h2 := congrFun hGe (reluVec s' (A' *ᵥ x))
    refine Eq.trans ?_ h2
    congr 1
    funext u
    simp only [Function.comp_apply, reluVec_apply, s', A', Equiv.symm_apply_apply]
    congr 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
    exact (e₀.symm.sum_comp _).symm.trans (by simp)


/-- `G` (with inputs indexed by `ι ≃ Fin d`) is realized by a network in `𝓕_{d,d'}(N, L, B)`. -/
def NetOn {ι : Type*} {d : ℕ} (e : ι ≃ Fin d) (d' N L : ℕ) (B : ℝ)
    (G : (ι → ℝ) → Fin d' → ℝ) : Prop :=
  (fun z ↦ G (z ∘ e)) ∈ fnnClass d d' N L B

/-- Affine maps `y ↦ C y + v` are depth-`0` networks in the sense of `NetOn`. -/
theorem netOn_affine {ι : Type*} [Fintype ι] {d d' N : ℕ} {B : ℝ} (e : ι ≃ Fin d)
    (C : Fin d' → ι → ℝ) (v : Fin d' → ℝ) (hC : ∀ o k, |C o k| ≤ B) (hv : ∀ o, |v o| ≤ B) :
    NetOn e d' N 0 B (fun y o ↦ ∑ k, C o k * y k + v o) :=
  mem_fnnClass_affine e C v hC hv

/-- Prepending a hidden ReLU layer `y ↦ (σ(∑ₖ A u k yₖ - s u))_u` to a `NetOn` network
increases its depth by one. -/
theorem netOn_cons {ι κ : Type*} [Fintype ι] {d n d' N L : ℕ} {B : ℝ}
    (e : ι ≃ Fin d) {e' : κ ≃ Fin n} {G : (κ → ℝ) → Fin d' → ℝ} (hG : NetOn e' d' N L B G)
    (hn : n ≤ N) (A : κ → ι → ℝ) (s : κ → ℝ) (hA : ∀ u k, |A u k| ≤ B) (hs : ∀ u, |s u| ≤ B) :
    NetOn e d' N (L + 1) B (fun y ↦ G (fun u ↦ Real.relu (∑ k, A u k * y k - s u))) :=
  mem_fnnClass_cons e e' A s G hG hn hA hs

/-- With the identity indexing, `NetOn` is membership in `fnnClass`. -/
theorem fnnClass_of_netOn {d d' N L : ℕ} {B : ℝ} {G : (Fin d → ℝ) → Fin d' → ℝ}
    (h : NetOn (Equiv.refl (Fin d)) d' N L B G) : G ∈ fnnClass d d' N L B := h


/-! ### Lemma A.3 (ReLU realization of CPwL functions) -/

/-- Lemma A.3: a continuous function `h : [0,1] → ℝ^{d'}` that is affine between the knots
`0 = T₀ < T₁ < ⋯ < T_M < T_{M+1} = 1`, with `‖h(0)‖_∞ ≤ A` and all slopes of magnitude at
most `A ≥ 1`, is realized on `[0,1]` by a network in `𝓕_{1,d'}(M + 1, 1, 2A)`. -/
theorem exists_fnnClass_cpwl {M d' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (T : Fin (M + 2) → ℝ) (hT : StrictMono T) (hT₀ : T 0 = 0) (hT₁ : T (Fin.last (M + 1)) = 1)
    (h : ℝ → Fin d' → ℝ) (h0 : ∀ i, |h 0 i| ≤ A)
    (hpiece : ∀ j : Fin (M + 1), ∃ a : Fin d' → ℝ, (∀ i, |a i| ≤ A) ∧
      ∀ x ∈ Set.Icc (T j.castSucc) (T j.succ), ∀ y ∈ Set.Icc (T j.castSucc) (T j.succ),
        h y - h x = (y - x) • a) :
    ∃ φ ∈ fnnClass 1 d' (M + 1) 1 (2 * A), ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (fun _ ↦ x) = h x := by
  choose a ha hpa using hpiece
  have hA0 : 0 ≤ A := by linarith
  set aN : ℕ → Fin d' → ℝ := fun k ↦ if hk : k < M + 1 then a ⟨k, hk⟩ else 0 with haN_def
  set bN : ℕ → Fin d' → ℝ := fun k ↦ if k = 0 then 0 else aN (k - 1) with hbN_def
  set c : ℕ → Fin d' → ℝ := fun j ↦ bN (j + 1) - bN j with hc_def
  have haN : ∀ k o, |aN k o| ≤ A := by
    intro k o; simp only [haN_def]; split_ifs
    · exact ha _ o
    · simpa using hA0
  have hbN : ∀ k o, |bN k o| ≤ A := by
    intro k o; simp only [hbN_def]; split_ifs
    · simpa using hA0
    · exact haN _ o
  have hc : ∀ j o, |c j o| ≤ 2 * A := by
    intro j o
    simp only [hc_def, Pi.sub_apply]
    calc |bN (j + 1) o - bN j o| ≤ |bN (j + 1) o| + |bN j o| := abs_sub _ _
      _ ≤ 2 * A := by linarith [hbN (j + 1) o, hbN j o]
  have hT0 : ∀ j, 0 ≤ T j := fun j ↦ hT₀ ▸ hT.monotone (Fin.zero_le j)
  have hT1 : ∀ j, T j ≤ 1 := fun j ↦ hT₁ ▸ hT.monotone (Fin.le_last j)
  have hnet := netOn_cons (Equiv.refl (Fin 1))
    (netOn_affine (N := M + 1) (Equiv.refl (Fin (M + 1))) (fun o j ↦ c j o) (h 0)
      (fun o j ↦ hc j o) (fun o ↦ (h0 o).trans (by linarith))) le_rfl
    (fun _ _ ↦ 1) (fun j ↦ T j.castSucc) (fun _ _ ↦ by simp; linarith)
    (fun j ↦ by rw [abs_of_nonneg (hT0 _)]; linarith [hT1 j.castSucc])
  refine ⟨_, fnnClass_of_netOn hnet, fun x hx ↦ ?_⟩
  set g : ℝ → Fin d' → ℝ :=
    fun x o ↦ ∑ j : Fin (M + 1), c j o * Real.relu (x - T j.castSucc) + h 0 o with hg_def
  have hsum : ∀ i : Fin (M + 1), ∀ o,
      ∑ j : Fin (M + 1), (if (j : ℕ) ≤ i then c j o else 0) = a i o := by
    intro i o
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ (i : ℕ) then c j o else 0), ← Finset.sum_filter,
      show (Finset.range (M + 1)).filter (· ≤ (i : ℕ)) = Finset.range (i + 1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp only [hc_def, Pi.sub_apply]
    rw [Finset.sum_range_sub (fun j ↦ bN j o)]
    simp [hbN_def, haN_def, i.is_le]
  have hseg : ∀ i : Fin (M + 1), ∀ x ∈ Set.Icc (T i.castSucc) (T i.succ),
      ∀ y ∈ Set.Icc (T i.castSucc) (T i.succ), g x - g y = (x - y) • a i := by
    intro i x hx y hy
    funext o
    simp only [hg_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← hsum i o, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · have hj : T j.castSucc ≤ T i.castSucc := hT.monotone (Fin.le_iff_val_le_val.2 hji)
      rw [Real.relu_of_nonneg (by linarith [hx.1]), Real.relu_of_nonneg (by linarith [hy.1])]
      ring
    · have hj : T i.succ ≤ T j.castSucc := hT.monotone
        (Fin.le_iff_val_le_val.2 (by rw [Fin.val_succ, Fin.val_castSucc]; omega))
      rw [Real.relu_of_nonpos (by linarith [hx.2]), Real.relu_of_nonpos (by linarith [hy.2])]
      ring
  have hg0 : g 0 = h 0 := by
    funext o
    simp only [hg_def]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [Real.relu_of_nonpos (by linarith [hT0 j.castSucc]),
      mul_zero], zero_add]
  have hind : ∀ k : Fin (M + 2), ∀ x ∈ Set.Icc (0 : ℝ) (T k), g x = h x := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro x hx
      rw [hT₀] at hx
      rw [le_antisymm hx.2 hx.1, hg0]
    | succ i ih =>
      intro x hx
      rcases le_total x (T i.castSucc) with hxi | hxi
      · exact ih x ⟨hx.1, hxi⟩
      · have hmem : T i.castSucc ∈ Set.Icc (T i.castSucc) (T i.succ) :=
          ⟨le_rfl, (hT (Fin.castSucc_lt_succ (i := i))).le⟩
        have h1 := hseg i x ⟨hxi, hx.2⟩ _ hmem
        have h2 := hpa i _ hmem x ⟨hxi, hx.2⟩
        rw [ih _ ⟨hT0 _, le_rfl⟩] at h1
        rw [sub_eq_iff_eq_add] at h1 h2
        rw [h1, h2]
  have := hind (Fin.last (M + 1)) x (hT₁ ▸ hx)
  rw [← this]
  funext o
  simp [hg_def]

/-- First entry `2o` of the `o`-th pair in a pairwise maximum layer. -/
private def pairFst {d : ℕ} (o : Fin ((d + 1) / 2)) : Fin d :=
  ⟨2 * o, by omega⟩

/-- Second entry `min (2o + 1) (d - 1)` of the `o`-th pair in a pairwise maximum layer. -/
private def pairSnd {d : ℕ} (o : Fin ((d + 1) / 2)) : Fin d :=
  ⟨min (2 * o + 1) (d - 1), by omega⟩

private lemma sum_single_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) (c : ℝ)
    (y : κ → ℝ) : ∑ k, (Pi.single i c : κ → ℝ) k * y k = c * y i := by
  simp [Pi.single_apply]

private lemma max_eq_relu (a b : ℝ) :
    max a b = Real.relu (a - b) + Real.relu b - Real.relu (-b) := by
  have := Real.relu_sub_relu_neg b
  rcases le_total a b with h | h
  · rw [max_eq_right h, Real.relu_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left h, Real.relu_of_nonneg (by linarith)]; linarith

private lemma abs_single_sub_single_le {κ : Type*} [DecidableEq κ] (i j k : κ) :
    |(Pi.single i (1 : ℝ) : κ → ℝ) k - (Pi.single j (1 : ℝ) : κ → ℝ) k| ≤ 1 := by
  simp only [Pi.single_apply]; split_ifs <;> norm_num

private lemma abs_single_le {κ : Type*} [DecidableEq κ] (i k : κ) (c : ℝ) (hc : |c| ≤ 1) :
    |(Pi.single i c : κ → ℝ) k| ≤ 1 := by
  simp only [Pi.single_apply]; split_ifs <;> simp [hc]

/-- One level of the maximum tree: blockwise pairwise maxima, `d` entries to `⌈d/2⌉`. -/
private lemma netOn_maxLevel {r d D D' : ℕ} (e : Fin r × Fin d ≃ Fin D)
    (e' : Fin r × Fin ((d + 1) / 2) ≃ Fin D') :
    ∃ F, NetOn e D' (r * ((d + 1) / 2) * 3) 1 1 F ∧ ∀ y o, F y o =
      max (y ((e'.symm o).1, pairFst (e'.symm o).2))
        (y ((e'.symm o).1, pairSnd (e'.symm o).2)) := by
  set eh : (Fin r × Fin ((d + 1) / 2)) × Fin 3 ≃ Fin (r * ((d + 1) / 2) * 3) :=
    (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  have h := netOn_cons (N := r * ((d + 1) / 2) * 3) e (e' := eh)
    (netOn_affine (B := 1) eh (fun o u ↦ if u.1 = e'.symm o then ![1, 1, -1] u.2 else 0)
      (fun _ ↦ 0) (by
        rintro o ⟨u, t⟩; split_ifs
        · fin_cases t <;> simp
        · simp) (by simp)) le_rfl
    (fun u ↦ if u.2 = 0 then Pi.single (u.1.1, pairFst u.1.2) 1 - Pi.single (u.1.1, pairSnd u.1.2) 1
      else if u.2 = 1 then Pi.single (u.1.1, pairSnd u.1.2) 1
      else Pi.single (u.1.1, pairSnd u.1.2) (-1)) (fun _ ↦ 0)
    (by
      intro u k; split_ifs
      · exact abs_single_sub_single_le _ _ _
      · exact abs_single_le _ _ _ (by simp)
      · exact abs_single_le _ _ _ (by simp)) (by simp)
  refine ⟨_, h, fun y o ↦ ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (e'.symm o)]
  · simp [Fin.sum_univ_three, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul,
      max_eq_relu]
    ring
  · intro b _ hb; simp [hb]
  · simp

/-- Core of Lemma A.4: blockwise maximum networks of depth `2k` for blocks of `d ≤ 2^k`. -/
private lemma exists_netOn_blockMax :
    ∀ (k r d D : ℕ) (hd : 1 ≤ d), d ≤ 2 ^ k → ∀ e : Fin r × Fin d ≃ Fin D,
      ∃ G, NetOn e r (2 * D) (2 * k) 1 G ∧ ∀ y b,
        G y b = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ y (b, j))
  | 0, r, d, D, hd, hdk, e => by
    obtain rfl : d = 1 := by simp at hdk; omega
    refine ⟨_, netOn_affine (B := 1) e (fun o u ↦ if u = (o, 0) then 1 else 0) (fun _ ↦ 0)
      (by intro o u; split_ifs <;> simp) (by simp), fun y b ↦ ?_⟩
    simp
  | k + 1, r, d, D, hd, hdk, e => by
    have hD : r * d = D := by simpa using Fintype.card_congr e
    rcases le_or_gt d (2 ^ k) with hdk' | hdk'
    · obtain ⟨G, hG, hGy⟩ := exists_netOn_blockMax k r d D hd hdk' e
      refine ⟨G, ?_, hGy⟩
      have := fnnClass_pad le_rfl (show 1 ≤ 2 by norm_num) hG
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      refine fnnClass_mono_WB ?_ le_rfl this
      have : r ≤ D := hD ▸ Nat.le_mul_of_pos_right r hd
      omega
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hd' : 1 ≤ (d + 1) / 2 := by omega
    have hdk'' : (d + 1) / 2 ≤ 2 ^ k := by rw [pow_succ] at hdk; omega
    obtain ⟨G, hG, hGy⟩ :=
      exists_netOn_blockMax k r ((d + 1) / 2) (r * ((d + 1) / 2)) hd' hdk'' finProdFinEquiv
    obtain ⟨F, hF, hFy⟩ := netOn_maxLevel e
      (finProdFinEquiv : Fin r × Fin ((d + 1) / 2) ≃ Fin (r * ((d + 1) / 2)))
    have hcomp := fnnClass_comp le_rfl le_rfl hF hG
    refine ⟨fun y ↦ G (F y ∘ finProdFinEquiv), ?_, fun y b ↦ ?_⟩
    · have h3 : r * ((d + 1) / 2) * 3 ≤ 2 * D := by
        rw [← hD]; nlinarith [Nat.mul_le_mul_left r (show 3 * ((d + 1) / 2) ≤ 2 * d by omega)]
      have h2 : 2 * (r * ((d + 1) / 2)) ≤ 2 * D := by
        rw [← hD]; nlinarith [Nat.mul_le_mul_left r (show (d + 1) / 2 ≤ d by omega)]
      rw [show 2 * (k + 1) = 1 + 2 * k + 1 by ring]
      exact fnnClass_mono_WB (max_le (max_le h3 h2) h2) (by simp) hcomp
    · change G (F y ∘ finProdFinEquiv) b = _
      rw [hGy]
      simp only [Function.comp_apply, hFy, Equiv.symm_apply_apply]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ ↦ max_le ?_ ?_ <;>
          exact Finset.le_sup' (fun j ↦ y (b, j)) (Finset.mem_univ _)
      · refine Finset.sup'_le _ _ fun j _ ↦ ?_
        refine le_trans ?_ (Finset.le_sup' (fun j' ↦ max (y (b, pairFst j')) (y (b, pairSnd j')))
          (Finset.mem_univ ⟨j / 2, by omega⟩))
        rcases Nat.even_or_odd j with hj | hj
        · refine le_max_of_le_left (le_of_eq (congrArg y (Prod.ext rfl (Fin.ext ?_))))
          simp only [pairFst]; obtain ⟨t, ht⟩ := hj; omega
        · refine le_max_of_le_right (le_of_eq (congrArg y (Prod.ext rfl (Fin.ext ?_))))
          simp only [pairSnd]; obtain ⟨t, ht⟩ := hj; omega



/-! ### Lemma A.4 (Maximum and maximum-norm networks) -/

/-- Lemma A.4, maximum network: `x ↦ maxⱼ xⱼ` lies in `𝓕_{d,1}(2d, 2⌈log₂ d⌉ + 2, 1)`. -/
theorem exists_fnnClass_max {d : ℕ} (hd : 1 ≤ d) :
    ∃ φ ∈ fnnClass d 1 (2 * d) (2 * Nat.clog 2 d + 2) 1,
      ∀ x : Fin d → ℝ, φ x 0 = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x := by
  obtain ⟨G, hG, hGy⟩ := exists_netOn_blockMax (Nat.clog 2 d) 1 d d hd
    (Nat.le_pow_clog (by norm_num) d) (Equiv.uniqueProd (Fin d) (Fin 1))
  refine ⟨_, fnnClass_mono_WB (by omega) le_rfl (fnnClass_pad le_rfl (show 1 ≤ 2 by norm_num) hG),
    fun x ↦ ?_⟩
  rw [hGy]
  rfl

/-- Coordinatewise absolute value `|y_o| = σ(y_o) + σ(-y_o)`. -/
private lemma exists_fnnClass_abs (d : ℕ) :
    ∃ φ ∈ fnnClass d d (2 * d) 1 1, ∀ x : Fin d → ℝ, φ x = fun o ↦ |x o| := by
  have h := netOn_cons (N := 2 * d) (Equiv.refl (Fin d)) (e' := finProdFinEquiv)
    (netOn_affine (B := 1) finProdFinEquiv (fun o u ↦ if u.1 = o then 1 else 0)
      (fun _ ↦ 0) (by intro o u; split_ifs <;> simp) (by simp)) (by omega)
    (fun u ↦ Pi.single u.1 (![1, -1] u.2)) (fun _ ↦ 0)
    (by rintro ⟨i, t⟩ k; exact abs_single_le _ _ _ (by fin_cases t <;> simp)) (by simp)
  refine ⟨_, fnnClass_of_netOn h, fun x ↦ ?_⟩
  funext o
  simp [Fintype.sum_prod_type, sum_single_mul, Fin.sum_univ_two]


/-- Lemma A.4, maximum-norm network: `x ↦ ‖x‖_∞` lies in `𝓕_{d,1}(2d, 2⌈log₂ d⌉ + 2, 1)`. -/
theorem exists_fnnClass_supNorm {d : ℕ} (hd : 1 ≤ d) :
    ∃ φ ∈ fnnClass d 1 (2 * d) (2 * Nat.clog 2 d + 2) 1, ∀ x : Fin d → ℝ, φ x 0 = ‖x‖ := by
  obtain ⟨G, hG, hGy⟩ := exists_netOn_blockMax (Nat.clog 2 d) 1 d d hd
    (Nat.le_pow_clog (by norm_num) d) (Equiv.uniqueProd (Fin d) (Fin 1))
  obtain ⟨ψ, hψ, hψx⟩ := exists_fnnClass_abs d
  have hcomp := fnnClass_comp le_rfl le_rfl hψ hG
  rw [show 2 * Nat.clog 2 d + 2 = 1 + 2 * Nat.clog 2 d + 1 by ring]
  refine ⟨_, fnnClass_mono_WB (by omega) (by simp) hcomp, fun x ↦ ?_⟩
  simp only [Function.comp_apply, hψx]
  rw [hGy]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    simpa [Equiv.uniqueProd] using norm_le_pi_norm x j
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun j ↦ ?_
    · exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |x (Equiv.uniqueProd (Fin d) (Fin 1)
        (0, j))|) (Finset.mem_univ ⟨0, hd⟩))
    · rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j ↦ |x (Equiv.uniqueProd (Fin d) (Fin 1) (0, j))|)
        (Finset.mem_univ j)

/-- The hidden layer of Lemma A.5, computing `-c^{(m + b)}_i = -((m + b) yᵢ + ∑ⱼ σ(yⱼ - yᵢ))`
for `b ∈ {0, 1}`. -/
private lemma exists_fnnClass_medianLayer (m : ℕ) :
    ∃ φ ∈ fnnClass (2 * m + 1) (2 * (2 * m + 1))
        ((2 * m + 1) * (2 * m + 1) + (2 * m + 1)) 1 (m + 1 : ℕ),
      ∀ y (b : Fin 2) i, φ y (finProdFinEquiv (b, i)) =
        -(((m + b : ℕ) : ℝ) * y i + ∑ j, Real.relu (y j - y i)) := by
  set n := 2 * m + 1
  have hb : ∀ b : Fin 2, (b : ℕ) ≤ 1 := fun b ↦ by omega
  have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hK : ∀ b : Fin 2, |(((m + b : ℕ)) : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) := by
    intro b; rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : m + b ≤ m + 1)
  set eh : (Fin n × Fin n) ⊕ Fin n ≃ Fin (n * n + n) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  have h := netOn_cons (N := n * n + n) (Equiv.refl (Fin n)) (e' := eh)
    (netOn_affine (d' := 2 * n) (B := (m + 1 : ℕ)) eh
      (fun o ↦ Sum.elim
        (fun p ↦ if p.1 = (finProdFinEquiv.symm o).2 then
          (if p.2 = p.1 then -(((m + (finProdFinEquiv.symm o).1 : ℕ)) : ℝ) else -1) else 0)
        (fun i ↦ if i = (finProdFinEquiv.symm o).2 then
          (((m + (finProdFinEquiv.symm o).1 : ℕ)) : ℝ) else 0))
      (fun _ ↦ 0) ?_ (fun _ ↦ by rw [abs_zero]; positivity)) le_rfl
    (Sum.elim (fun p ↦ if p.2 = p.1 then Pi.single p.1 1 else Pi.single p.2 1 - Pi.single p.1 1)
      (fun i ↦ Pi.single i (-1))) (fun _ ↦ 0) ?_ (fun _ ↦ by rw [abs_zero]; positivity)
  · refine ⟨_, fnnClass_mono_WB le_rfl le_rfl (fnnClass_of_netOn h), fun y b i ↦ ?_⟩
    simp only [Equiv.symm_apply_apply, Nat.cast_add, neg_add_rev, sub_zero, Fintype.sum_sum_type,
      Sum.elim_inl, ite_mul, neg_mul, one_mul, zero_mul, Fintype.sum_prod_type,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Sum.elim_inr, add_zero]
    rw [Finset.sum_congr rfl (g := fun x ↦ (if x = i then (-((b : ℕ) : ℝ) + -m) *
      Real.relu (y i) else 0) - Real.relu (y x - y i)) ?_]
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, sum_single_mul]
      have := Real.relu_sub_relu_neg (y i)
      rw [show -1 * y i = -y i by ring]
      linear_combination (-((b : ℕ) : ℝ) - m) * this
    · intro x _
      split_ifs with hx
      · subst hx; simp [sum_single_mul]
      · simp [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul]
  · intro o u
    rcases u with ⟨i, j⟩ | i
    · simp only [Sum.elim_inl]
      split_ifs <;> simp only [abs_neg, abs_one, abs_zero] <;> first | exact hK _ | linarith
    · simp only [Sum.elim_inr]
      split_ifs
      · exact hK _
      · simp only [abs_zero]; linarith
  · rintro (⟨i, j⟩ | i) k
    · simp only [Sum.elim_inl]
      split_ifs
      · exact (abs_single_le _ _ _ (by simp)).trans hm
      · exact (abs_single_sub_single_le _ _ _).trans hm
    · exact (abs_single_le _ _ _ (by simp)).trans hm

/-! ### The top-`k`-sum identity (eq:top-k-sum)

`y ∘ Tuple.sortDesc y` lists the entries of `y : Fin n → ℝ` in decreasing order, so the paper's
order statistic `y_{(l)}` is `y (Tuple.sortDesc y ⟨l - 1, _⟩)`, and the sum of the `k` largest
entries is `∑ l : Fin n with l.val < k, y (Tuple.sortDesc y l)`. -/

/-- The inequality behind the top-`k`-sum identity: for every `t ∈ ℝ` and every set `T` of
`k` indices, `∑_{j ∈ T} yⱼ ≤ k t + ∑ⱼ σ(yⱼ - t)`. -/
private lemma sum_le_topSumBound {n k : ℕ} (y : Fin n → ℝ) (t : ℝ) {T : Finset (Fin n)}
    (hT : T.card = k) : ∑ j ∈ T, y j ≤ k * t + ∑ j, Real.relu (y j - t) := by
  calc ∑ j ∈ T, y j ≤ ∑ j ∈ T, (t + Real.relu (y j - t)) :=
        Finset.sum_le_sum fun j _ ↦ by linarith [Real.le_relu (y j - t)]
    _ = k * t + ∑ j ∈ T, Real.relu (y j - t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hT, nsmul_eq_mul]
    _ ≤ k * t + ∑ j, Real.relu (y j - t) :=
        (add_le_add_iff_left _).2
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ Real.relu_nonneg (y j - t))

/-- The equality case of the top-`k`-sum identity: `T` indexes the `k` largest entries
`y_{(1)} ≥ ⋯ ≥ y_{(k)}` and `t = y_{(k)}`. -/
private lemma topSumBound_eq {n k : ℕ} (y : Fin n → ℝ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * y (Tuple.sortDesc y ⟨k - 1, by omega⟩) +
        ∑ j, Real.relu (y j - y (Tuple.sortDesc y ⟨k - 1, by omega⟩)) =
      ∑ l : Fin n with l.val < k, y (Tuple.sortDesc y l) := by
  set i : Fin n := ⟨k - 1, by omega⟩
  set t := y (Tuple.sortDesc y i)
  have hanti := Tuple.antitone_sortDesc y
  have hsum : ∑ j, Real.relu (y j - t) =
      ∑ l : Fin n with l.val < k, (y (Tuple.sortDesc y l) - t) := by
    rw [← Equiv.sum_comp (Tuple.sortDesc y), Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · exact Real.relu_of_nonneg (sub_nonneg.2 (hanti (Fin.le_def.2 (by
        change l.val ≤ k - 1; omega))))
    · exact Real.relu_of_nonpos (sub_nonpos.2 (hanti (Fin.le_def.2 (by
        change k - 1 ≤ l.val; omega))))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul,
    min_eq_right hkn]
  ring

/-- The top-`k`-sum identity: the sum of the `k` largest entries of `y` is
`minᵢ c^{(k)}_i` with `c^{(k)}_i = k yᵢ + ∑ⱼ σ(yⱼ - yᵢ)`. -/
private lemma sum_sortDesc_eq_inf' {n k : ℕ} (y : Fin n → ℝ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ l : Fin n with l.val < k, y (Tuple.sortDesc y l) =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ k * y i + ∑ j, Real.relu (y j - y i)) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have := sum_le_topSumBound y (y i)
      (T := ({l | l.val < k} : Finset (Fin n)).map (Tuple.sortDesc y).toEmbedding)
      (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hkn])
    rwa [Finset.sum_map] at this
  · rw [← topSumBound_eq y hk hkn]
    exact Finset.inf'_le (fun i ↦ k * y i + ∑ j, Real.relu (y j - y i)) (Finset.mem_univ _)

/-- `y_{(m+1)}`, the `(m+1)`-th largest of `y₁, …, y_{2m+1}`, is a median. -/
private lemma isMedian_sortDesc {m : ℕ} (y : Fin (2 * m + 1) → ℝ) :
    IsMedian y (y (Tuple.sortDesc y ⟨m, by omega⟩)) := by
  set i : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hanti := Tuple.antitone_sortDesc y
  have key : ∀ (p : ℝ → Prop) [DecidablePred p],
      (Finset.univ.filter fun j ↦ p (y j)).card =
        (Finset.univ.filter fun l ↦ p (y (Tuple.sortDesc y l))).card := by
    intro p _
    simp only [Finset.card_filter]
    exact (Equiv.sum_comp (Tuple.sortDesc y) (fun j ↦ if p (y j) then 1 else 0)).symm
  refine ⟨⟨Tuple.sortDesc y i, rfl⟩, ?_, ?_⟩ <;> rw [show (2 * m + 1) / 2 = m by omega]
  · rw [key (· < y (Tuple.sortDesc y i))]
    calc _ ≤ (Finset.univ.filter fun l ↦ i < l).card := by
          refine Finset.card_le_card fun l hl ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          by_contra hli
          exact absurd (hanti (not_lt.1 hli)) (not_le.2 hl)
      _ = m := by rw [Finset.filter_lt_eq_Ioi]; simp [i]; omega
  · rw [key (y (Tuple.sortDesc y i) < ·)]
    calc _ ≤ (Finset.univ.filter fun l ↦ l < i).card := by
          refine Finset.card_le_card fun l hl ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          by_contra hli
          exact absurd (hanti (not_lt.1 hli)) (not_le.2 hl)
      _ = m := by rw [Finset.filter_gt_eq_Iio]; simp [i]

/-- `max (-f) = -min f`, as in `minᵢ cᵢ = -φ_max(-c)`. -/
private lemma sup'_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ -f i) = -s.inf' hs f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi ↦ neg_le_neg (Finset.inf'_le f hi)
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs f
    rw [heq]
    exact Finset.le_sup' (fun i ↦ -f i) hi

/-- The median `y_{(m+1)}` is the difference of the sums of the `m + 1` and the `m` largest
entries, so `y_{(m+1)} = minᵢ c^{(m+1)}_i - minᵢ c^{(m)}_i = φ_max(-c^{(m)}) - φ_max(-c^{(m+1)})`.
-/
private lemma sortDesc_eq_sup'_sub_sup' {m : ℕ} (hm : 1 ≤ m) (y : Fin (2 * m + 1) → ℝ) :
    y (Tuple.sortDesc y ⟨m, by omega⟩) =
      Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ -((m : ℝ) * y i + ∑ j, Real.relu (y j - y i))) -
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ -(((m + 1 : ℕ) : ℝ) * y i + ∑ j, Real.relu (y j - y i))) := by
  rw [sup'_neg, sup'_neg, ← sum_sortDesc_eq_inf' y hm (by omega),
    ← sum_sortDesc_eq_inf' y (by omega) (by omega)]
  have : ({l | l.val < m + 1} : Finset (Fin (2 * m + 1))) =
      insert ⟨m, by omega⟩ ({l | l.val < m} : Finset (Fin (2 * m + 1))) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.sum_insert (by simp)]
  ring

/-! ### Lemma A.5 (Median network) -/

/-- Lemma A.5: the median of `2m + 1` numbers is computed exactly by a network in
`𝓕_{2m+1,1}((2m+1)(2m+2), 2⌈log₂(2m+1)⌉ + 5, m + 1)`. -/
theorem exists_fnnClass_median {m : ℕ} (hm : 1 ≤ m) :
    ∃ φ ∈ fnnClass (2 * m + 1) 1 ((2 * m + 1) * (2 * m + 2)) (2 * Nat.clog 2 (2 * m + 1) + 5)
        (m + 1 : ℕ),
      ∀ y : Fin (2 * m + 1) → ℝ, IsMedian y (φ y 0) := by
  obtain ⟨φC, hC, hCy⟩ := exists_fnnClass_medianLayer m
  obtain ⟨G, hG, hGy⟩ := exists_netOn_blockMax (Nat.clog 2 (2 * m + 1)) 2 (2 * m + 1)
    (2 * (2 * m + 1)) (by omega) (Nat.le_pow_clog (by norm_num) _) finProdFinEquiv
  have hD := netOn_affine (N := 0) (d' := 1) (B := 1) (Equiv.refl (Fin 2))
    (fun _ k ↦ ![1, -1] k) (fun _ ↦ 0) (by intro o k; fin_cases k <;> simp) (by simp)
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by
    push_cast; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h1 := fnnClass_comp hm1 le_rfl hC hG
  have h2 := fnnClass_comp (hm1.trans (le_max_left _ _)) le_rfl h1 (fnnClass_of_netOn hD)
  have h3 := fnnClass_pad ((hm1.trans (le_max_left _ _)).trans (le_max_left _ _))
    (show 1 ≤ 2 by norm_num) h2
  rw [show 2 * Nat.clog 2 (2 * m + 1) + 5 = 1 + 2 * Nat.clog 2 (2 * m + 1) + 1 + 0 + 1 + 2 by
    ring]
  refine ⟨_, fnnClass_mono_WB ?_ ?_ h3, fun y ↦ ?_⟩
  · have hW : (2 * m + 1) * (2 * m + 1) + (2 * m + 1) = (2 * m + 1) * (2 * m + 2) := by ring
    have h4 : 2 * (2 * (2 * m + 1)) ≤ (2 * m + 1) * (2 * m + 2) := by nlinarith
    refine max_le (max_le (max_le (max_le (max_le hW.le h4) h4) (by omega)) (by omega))
      (by omega)
  · simp
  · -- `φ(y) = φ_max(-c^{(m)}) - φ_max(-c^{(m+1)}) = y_{(m+1)}`, the median.
    convert isMedian_sortDesc y using 1
    rw [sortDesc_eq_sup'_sub_sup' hm y]
    simp only [Function.comp_apply, Fin.sum_univ_two, hGy, hCy]
    simp [sub_eq_add_neg]

/-- Repeated scaling by `a ≥ 0` of the positive and negative parts. -/
private lemma exists_netOn_scaleChain {a B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) :
    ∀ L : ℕ, ∃ G, NetOn (Equiv.refl (Fin 2)) 1 2 L B G ∧
      ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 → G y 0 = a ^ (L + 1) * (y 0 - y 1)
  | 0 => by
    refine ⟨_, netOn_affine (Equiv.refl (Fin 2)) (fun _ k ↦ ![a, -a] k) (fun _ ↦ 0) ?_ ?_,
      fun y _ _ ↦ ?_⟩
    · intro o k; fin_cases k <;> simp [abs_of_nonneg ha, haB]
    · simp [ha.trans haB]
    · simp [Fin.sum_univ_two]; ring
  | L + 1 => by
    obtain ⟨G, hG, hGy⟩ := exists_netOn_scaleChain ha haB L
    refine ⟨_, netOn_cons (Equiv.refl (Fin 2)) hG le_rfl (fun u k ↦ if u = k then a else 0)
      (fun _ ↦ 0) ?_ ?_, fun y h0 h1 ↦ ?_⟩
    · intro u k; split_ifs <;> simp [abs_of_nonneg ha, haB, ha.trans haB]
    · simp [ha.trans haB]
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_zero]
      rw [hGy _ (Real.relu_nonneg _) (Real.relu_nonneg _), Real.relu_of_nonneg (by positivity),
        Real.relu_of_nonneg (by positivity)]
      ring


/-! ### Lemma A.6 (Scalar amplification) -/

/-- Lemma A.6: for `N ≥ 2` and `A ≥ 1`, `x ↦ A x` lies in `𝓕_{1,1}(2, 2 + ⌈log_N A⌉, N)`. -/
theorem exists_fnnClass_amplification {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 1 ≤ A) :
    (fun x ↦ A * x) ∈ scalarFnnClass 2 (2 + ⌈Real.logb N A⌉₊) N := by
  set t := ⌈Real.logb N A⌉₊
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hA0 : 0 ≤ A := by linarith
  set a : ℝ := A ^ (((t + 3 : ℕ) : ℝ)⁻¹)
  have ha0 : 0 ≤ a := by positivity
  have hat : a ^ (t + 3) = A := Real.rpow_inv_natCast_pow hA0 (by omega)
  have hAN : A ≤ (N : ℝ) ^ t := by
    calc A = (N : ℝ) ^ Real.logb N A := (Real.rpow_logb (by linarith) hN1.ne' (by linarith)).symm
      _ ≤ (N : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (Nat.le_ceil _)
      _ = (N : ℝ) ^ t := Real.rpow_natCast _ _
  have haN : a ≤ N := by
    refine (pow_le_pow_iff_left₀ ha0 (by positivity) (show t + 3 ≠ 0 by omega)).1 ?_
    rw [hat]
    exact hAN.trans (pow_le_pow_right₀ hN1.le (by omega))
  obtain ⟨G, hG, hGy⟩ := exists_netOn_scaleChain ha0 haN (1 + t)
  have h := netOn_cons (Equiv.refl (Fin 1)) hG le_rfl (fun u _ ↦ ![a, -a] u) (fun _ ↦ 0)
    (by intro u k; fin_cases u <;> simp [abs_of_nonneg ha0, haN]) (by simp)
  rw [show 2 + t = 1 + t + 1 by omega]
  refine ⟨_, fnnClass_of_netOn h, fun x ↦ ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero]
  rw [hGy _ (Real.relu_nonneg _) (Real.relu_nonneg _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, neg_mul]
  rw [← hat, Real.relu_sub_relu_neg]
  ring

/-! ### Lemma A.7 (Clipping network) -/

/-- Lemma A.7: for `c ≤ d`, `clip_{[c,d]}` lies in `𝓕_{1,1}(2, 1, max {1, |c|, |d|})`. -/
theorem exists_fnnClass_clip {c d : ℝ} (hcd : c ≤ d) :
    clip c d ∈ scalarFnnClass 2 1 (max 1 (max |c| |d|)) := by
  set B := max 1 (max |c| |d|)
  have h1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hc : |c| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hd : |d| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h := netOn_cons (N := 2) (Equiv.refl (Fin 1))
    (netOn_affine (d' := 1) (Equiv.refl (Fin 2)) (fun _ k ↦ ![1, -1] k) (fun _ ↦ c) (by
      intro o k; fin_cases k <;> simp [h1]) (fun _ ↦ hc)) le_rfl (fun _ _ ↦ 1) ![c, d]
    (fun _ _ ↦ by simp [h1]) (by intro u; fin_cases u <;> simp [hc, hd])
  refine ⟨_, fnnClass_of_netOn h, fun x ↦ ?_⟩
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, clip, Real.relu_def]
  rcases le_total x c with hx | hx
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right hx,
      min_eq_left hcd]; ring
  rcases le_total x d with hx' | hx'
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left hx,
      min_eq_left hx']; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left hx,
      min_eq_right hx']; ring

private lemma relu_relu (x : ℝ) : Real.relu (Real.relu x) = Real.relu x :=
  Real.relu_of_nonneg (Real.relu_nonneg x)


/-- The gate `(y, δ) ↦ σ(y) - σ(y - cδ) - σ(-y) + σ(-y - cδ)` of Lemma A.8 (ii). -/
private def gateFn (c y δ : ℝ) : ℝ :=
  Real.relu y - Real.relu (y - c * δ) - Real.relu (-y) + Real.relu (-y - c * δ)

private lemma gateFn_zero (c y : ℝ) : gateFn c y 0 = 0 := by
  simp [gateFn]

private lemma gateFn_one {c y : ℝ} (hy : |y| ≤ c) : gateFn c y 1 = y := by
  rw [abs_le] at hy
  simp only [gateFn, mul_one]
  rw [Real.relu_of_nonpos (x := y - c) (by linarith),
    Real.relu_of_nonpos (x := -y - c) (by linarith)]
  have := Real.relu_sub_relu_neg y
  linarith

/-- Stage 3 of Lemma A.8 (iii): gates for every row, summed. -/
private lemma exists_netOn_rowSelect₃ {n m N : ℕ} (hN : n * 4 ≤ N) {B c : ℝ} (hB : 1 ≤ B)
    (hc : 0 ≤ c) (hcB : c ≤ B) (W : Matrix (Fin n) (Fin m) ℝ) (hW : ∀ j k, |W j k| ≤ B) :
    ∃ G, NetOn ((Equiv.refl (Fin n)).sumCongr finProdFinEquiv |>.trans finSumFinEquiv :
        Fin n ⊕ (Fin m × Fin 2) ≃ Fin (n + m * 2)) 1 N 1 B G ∧
      ∀ v, G v 0 = ∑ j, gateFn c (∑ k, W j k * (v (.inr (k, 0)) - v (.inr (k, 1))))
        (v (.inl j)) := by
  have hB0 : 0 ≤ B := by linarith
  have h := netOn_cons (N := N) (B := B) ((Equiv.refl (Fin n)).sumCongr finProdFinEquiv |>.trans
      finSumFinEquiv) (e' := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n * 4)))
    (netOn_affine (d' := 1) (B := B) finProdFinEquiv (fun _ u ↦ ![1, -1, -1, 1] u.2) (fun _ ↦ 0)
      (by rintro o ⟨j, t⟩; fin_cases t <;> simp [hB]) (by simp [hB0])) hN
    (fun u ↦ Sum.elim (fun j' ↦ if j' = u.1 then -(![0, 1, 0, 1] u.2 * c) else 0)
      (fun p ↦ ![1, 1, -1, -1] u.2 * (W u.1 p.1 * ![1, -1] p.2))) (fun _ ↦ 0) ?_ (by simp [hB0])
  · refine ⟨_, h, fun v ↦ ?_⟩
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fintype.sum_sum_type, Sum.elim_inl, ite_mul,
      neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.elim_inr,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, sub_zero, Fin.sum_univ_four, neg_zero,
      one_mul, zero_add, Matrix.cons_val, neg_neg, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set Y := ∑ k, W j k * (v (.inr (k, 0)) - v (.inr (k, 1)))
    have e1 : ∑ k, (W j k * v (.inr (k, 0)) + -(W j k * v (.inr (k, 1)))) = Y :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have e2 : ∑ k, (-(W j k * v (.inr (k, 0))) + W j k * v (.inr (k, 1))) = -Y := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1, e2, gateFn, show -(c * v (.inl j)) + Y = Y - c * v (.inl j) by ring,
      show -(c * v (.inl j)) + -Y = -Y - c * v (.inl j) by ring]
    ring
  · rintro ⟨j, t⟩ (k | ⟨k, s⟩)
    · simp only [Sum.elim_inl]
      split_ifs
      · fin_cases t <;> simp [abs_of_nonneg hc, hcB, hB0]
      · simp [hB0]
    · simp only [Sum.elim_inr]
      fin_cases t <;> fin_cases s <;> simp [hW]


/-- Stages 2–3 of Lemma A.8 (iii): indicators `σ(1 - σ(i - j) - σ(j - i))`, then gates. -/
private lemma exists_netOn_rowSelect₂ {n m N : ℕ} (hN : n * 4 ≤ N) (hN' : n + m * 2 ≤ N)
    {B c : ℝ} (hB : 1 ≤ B) (hc : 0 ≤ c) (hcB : c ≤ B) (W : Matrix (Fin n) (Fin m) ℝ)
    (hW : ∀ j k, |W j k| ≤ B) :
    ∃ G, NetOn ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv :
        (Fin n × Fin 2) ⊕ (Fin m × Fin 2) ≃ Fin (n * 2 + m * 2)) 1 N 2 B G ∧
      ∀ u, (∀ q, 0 ≤ u (.inr q)) → G u 0 = ∑ j, gateFn c
        (∑ k, W j k * (u (.inr (k, 0)) - u (.inr (k, 1))))
        (Real.relu (1 - u (.inl (j, 0)) - u (.inl (j, 1)))) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨G, hG, hGv⟩ := exists_netOn_rowSelect₃ hN hB hc hcB W hW
  refine ⟨_, netOn_cons ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv) hG hN'
    (Sum.elim (fun j ↦ Sum.elim (fun p ↦ if p.1 = j then -1 else 0) (fun _ ↦ 0))
      (fun q ↦ Sum.elim (fun _ ↦ 0) (Pi.single q 1))) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) ?_ ?_,
    fun u hu ↦ ?_⟩
  · rintro (j | q) (p | p)
    · simp only [Sum.elim_inl]; split_ifs <;> simp [hB, hB0]
    · simp [hB0]
    · simp [hB0]
    · simp only [Sum.elim_inr]; exact (abs_single_le _ _ _ (by simp)).trans hB
  · rintro (j | q) <;> simp [hB, hB0]
  · rw [hGv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.isValue, Sum.elim_inr, Fintype.sum_sum_type, Sum.elim_inl, zero_mul,
      Finset.sum_const_zero, sum_single_mul, one_mul, zero_add, sub_zero,
      Real.relu_of_nonneg (hu _), ite_mul, neg_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
      add_zero, sub_neg_eq_add]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring_nf



/-! ### Lemma A.8 (Discrete selection networks) -/

/-- Lemma A.8 (i): the indicator `(i, j) ↦ 1_{i = j}` on integers lies in `𝓕_{2,1}(2, 3, 1)`. -/
theorem exists_fnnClass_eqIndicator :
    ∃ φ ∈ fnnClass 2 1 2 3 1, ∀ i j : ℤ,
      φ ![(i : ℝ), (j : ℝ)] 0 = if i = j then 1 else 0 := by
  have h3 := netOn_affine (N := 2) (d' := 1) (B := 1) (Equiv.refl (Fin 1)) (fun _ _ ↦ 1) (fun _ ↦ 0)
    (by simp) (by simp)
  have h2 := netOn_cons (Equiv.refl (Fin 1)) h3 (by norm_num) (fun _ _ ↦ 1) (fun _ ↦ 0)
    (by simp) (by simp)
  have h1 := netOn_cons (Equiv.refl (Fin 2)) h2 (by norm_num) (fun _ _ ↦ -1) (fun _ ↦ -1)
    (by simp) (by simp)
  have h0 := netOn_cons (Equiv.refl (Fin 2)) h1 le_rfl (fun u k ↦ if u = k then 1 else -1)
    (fun _ ↦ 0) (by intro u k; split_ifs <;> simp) (by simp)
  refine ⟨_, fnnClass_of_netOn h0, fun i j ↦ ?_⟩
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [one_mul, neg_mul, sub_zero, sub_neg_eq_add, add_zero, Fin.isValue]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, one_mul, neg_mul]
  split_ifs with h
  · subst h; simp [Real.relu_def]
  · rcases lt_or_gt_of_ne h with h' | h'
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
      rw [Real.relu_of_nonpos (x := (i : ℝ) + -j) (by linarith),
        Real.relu_of_nonneg (x := -(i : ℝ) + j) (by linarith),
        Real.relu_of_nonpos (x := -0 + -(-(i : ℝ) + j) + 1) (by linarith), Real.relu_zero]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
      rw [Real.relu_of_nonpos (x := -(i : ℝ) + j) (by linarith),
        Real.relu_of_nonneg (x := (i : ℝ) + -j) (by linarith),
        Real.relu_of_nonpos (x := -((i : ℝ) + -j) + -0 + 1) (by linarith), Real.relu_zero]

/-- Lemma A.8 (ii): the gate `(y, δ) ↦ δ y` for `y ∈ [-C, C]`, `δ ∈ {0, 1}` lies in
`𝓕_{2,1}(4, 2, C)`, and vanishes for `δ = 0` and every `y`. -/
theorem exists_fnnClass_gate {C : ℝ} (hC : 1 ≤ C) :
    ∃ φ ∈ fnnClass 2 1 4 2 C,
      (∀ y ∈ Set.Icc (-C) C, φ ![y, 1] 0 = y) ∧ (∀ y : ℝ, φ ![y, 0] 0 = 0) := by
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have h2 := netOn_affine (N := 4) (d' := 1) (B := C) (Equiv.refl (Fin 4))
    (fun _ k ↦ ![1, -1, -1, 1] k) (fun _ ↦ 0) (by intro o k; fin_cases k <;> simp [hC])
    (by simp [hC0])
  have h1 := netOn_cons (Equiv.refl (Fin 4)) h2 le_rfl (fun u k ↦ if u = k then 1 else 0)
    (fun _ ↦ 0) (by intro u k; split_ifs <;> simp [hC, hC0]) (by simp [hC0])
  have h0 := netOn_cons (Equiv.refl (Fin 2)) h1 le_rfl
    (fun u k ↦ ![![1, 0], ![1, -C], ![-1, 0], ![-1, -C]] u k) (fun _ ↦ 0)
    (by intro u k; fin_cases u <;> fin_cases k <;> simp [hC, hC0, abs_of_nonneg hC0])
    (by simp [hC0])
  refine ⟨_, fnnClass_of_netOn h0, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one,
      Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.cons_val_succ, mul_one, Finset.sum_const, Finset.card_singleton, one_smul, sub_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, relu_relu,
      add_zero, neg_mul]
    rw [Real.relu_of_nonpos (x := y + -C) (by linarith [hy.2]),
      Real.relu_of_nonpos (x := -y + -C) (by linarith [hy.1])]
    have := Real.relu_sub_relu_neg y
    linarith
  · simp [Fin.sum_univ_succ, relu_relu]

/-- Lemma A.8 (iii): row selection `(i, x) ↦ (W x)ᵢ` for a fixed matrix `W ∈ ℝ^{n×m}` lies in
`𝓕_{m+1,1}(4 max {n, m}, 3, max {n, m C w*})`, for `x` with `|xⱼ| ≤ C` whenever `w_{i,j} ≠ 0`.
Rows are indexed by `i = 1, …, n`, passed as the real number `i` in the first input
coordinate. -/
theorem exists_fnnClass_rowSelect {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {C : ℝ} (hC : 1 ≤ C)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    ∃ φ ∈ fnnClass (m + 1) 1 (4 * max n m) 3
        (max (n : ℝ) (m * C * ⨆ (i : Fin n) (j : Fin m), |W i j|)),
      ∀ (i : Fin n) (x : Fin m → ℝ), (∀ j, W i j ≠ 0 → |x j| ≤ C) →
        φ (Fin.cons (((i : ℕ) + 1 : ℕ) : ℝ) x) 0 = ∑ j, W i j * x j := by
  set w := ⨆ (i : Fin n) (j : Fin m), |W i j|
  have hWw : ∀ i j, |W i j| ≤ w := fun i j ↦
    (le_ciSup (Finite.bddAbove_range _) j).trans
      (le_ciSup (f := fun i ↦ ⨆ j, |W i j|) (Finite.bddAbove_range _) i)
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hWw ⟨0, hn⟩ ⟨0, hm⟩)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set B := max (n : ℝ) (m * C * w)
  set c := (m : ℝ) * C * w
  have hB : 1 ≤ B := hn1.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := by linarith
  have hc : 0 ≤ c := by positivity
  have hcB : c ≤ B := le_max_right _ _
  have hwB : w ≤ B := by
    have : w ≤ c := by
      have : (1 : ℝ) ≤ m * C := by nlinarith
      nlinarith
    exact this.trans hcB
  have hnm : n ≤ max n m := le_max_left _ _
  have hmn : m ≤ max n m := le_max_right _ _
  obtain ⟨G, hG, hGu⟩ := exists_netOn_rowSelect₂ (N := 4 * max n m) (by omega) (by omega) hB hc
    hcB W (fun j k ↦ (hWw j k).trans hwB)
  have h := netOn_cons (Equiv.refl (Fin (m + 1))) hG (by omega)
    (Sum.elim (fun p ↦ Pi.single 0 (![1, -1] p.2)) (fun q ↦ Pi.single q.1.succ (![1, -1] q.2)))
    (Sum.elim (fun p ↦ ![(p.1 : ℝ) + 1, -((p.1 : ℝ) + 1)] p.2) (fun _ ↦ 0)) ?_ ?_
  · refine ⟨_, fnnClass_of_netOn h, fun i x hx ↦ ?_⟩
    rw [hGu _ (fun q ↦ Real.relu_nonneg _)]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero,
      Nat.cast_add, Nat.cast_one, sum_single_mul, Fin.cons_succ, one_mul, neg_add_rev, sub_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, Real.relu_sub_relu_neg, Sum.elim_inl,
      Fin.cons_zero, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, sub_neg_eq_add]
    rw [Finset.sum_eq_single i]
    · simp only [sub_self, neg_add_cancel, Real.relu_zero, sub_zero]
      rw [Real.relu_of_nonneg zero_le_one]
      refine gateFn_one ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      calc ∑ k, |W i k * x k| ≤ ∑ _k : Fin m, w * C := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            by_cases hk : W i k = 0
            · rw [hk, abs_zero, zero_mul]; positivity
            · exact mul_le_mul (hWw i k) (hx k hk) (abs_nonneg _) hw0
        _ = c := by simp [c]; ring
    · intro j _ hji
      have hne : (i : ℕ) ≠ j := fun h ↦ hji (Fin.ext h).symm
      rcases lt_or_gt_of_ne hne with h' | h'
      · have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h'
        rw [Real.relu_of_nonpos (x := ((i : ℕ) : ℝ) - j) (by linarith),
          Real.relu_of_nonneg (x := -((i : ℕ) : ℝ) + j) (by linarith),
          Real.relu_of_nonpos (by linarith), gateFn_zero]
      · have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h'
        rw [Real.relu_of_nonpos (x := -((i : ℕ) : ℝ) + j) (by linarith),
          Real.relu_of_nonneg (x := ((i : ℕ) : ℝ) - j) (by linarith),
          Real.relu_of_nonpos (by linarith), gateFn_zero]
    · simp
  · rintro (⟨j, t⟩ | ⟨k, t⟩) l <;>
      exact (abs_single_le _ _ _ (by fin_cases t <;> simp)).trans hB
  · rintro (⟨j, t⟩ | ⟨k, t⟩)
    · have : (j : ℝ) + 1 ≤ B := by
        have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
        linarith [le_max_left (n : ℝ) (m * C * w)]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
      fin_cases t <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_add_rev, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ge_iff_le] <;>
        rw [abs_le] <;> constructor <;> linarith
    · simp [hB0]

end Papers.arxiv_2610_22693
