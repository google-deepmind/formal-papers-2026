/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Defs

/-!
# Network calculus (arXiv:2610.22693v1, Appendix A)

Elementary constructions of ReLU networks with tracked width, depth, and parameter magnitude:
parallelization, composition, padding, affine combination (Lemma A.1), and magnitude-to-width
transfer (Lemma A.2). The elementary gadgets of Lemmas A.3–A.8 are in `Gadgets.lean`.

The layer-by-layer description `Rep` of `fnnClass` (with `fnnClass_eq_rep`, `rep_proj`,
`rep_parallel`), the parameter builders `linParams` / `consParams`, and the monotonicity and
stacking lemmas `fnnClass_mono_WB`, `fnnClass_le`, `parallel_mem_fnnClass` are shared with the
later files.

## Differences from the paper

Lemma A.1 (i) is stated for injective coordinate selections; without injectivity its weight
bound fails (`not_fnnClass_parallel`).
-/


public section

noncomputable section

open ReluNetwork
open scoped Matrix

namespace Papers.arxiv_2610_22693

/-! ### A recursive description of `fnnClass`

`Rep L d d' N B` describes depth-`L` networks layer by layer: a depth-`0` network is an affine
map `x ↦ A x + v`, and a depth-`(L + 1)` network is `x ↦ g (reluVec s (A x))` with `g` of depth
`L`. All constructions of this file are carried out on `Rep`, which avoids the dependent
width profiles of `ReluNetwork.Params`. -/

/-- Recursive layer-by-layer description of `fnnClass`. -/
def Rep : (L d d' N : ℕ) → (B : ℝ) → Set ((Fin d → ℝ) → Fin d' → ℝ)
  | 0, d, d', _, B => {f | ∃ (A : Matrix (Fin d') (Fin d) ℝ) (v : Fin d' → ℝ),
      (∀ i k, |A i k| ≤ B) ∧ (∀ i, |v i| ≤ B) ∧ f = fun x ↦ A *ᵥ x + v}
  | L + 1, d, d', N, B => {f | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (s : Fin n → ℝ)
      (g : (Fin n → ℝ) → Fin d' → ℝ), n ≤ N ∧ (∀ i k, |A i k| ≤ B) ∧ (∀ i, |s i| ≤ B) ∧
      g ∈ Rep L n d' N B ∧ f = fun x ↦ g (reluVec s (A *ᵥ x))}

private lemma mem_rep_zero {d d' N : ℕ} {B : ℝ} {f : (Fin d → ℝ) → Fin d' → ℝ} :
    f ∈ Rep 0 d d' N B ↔ ∃ (A : Matrix (Fin d') (Fin d) ℝ) (v : Fin d' → ℝ),
      (∀ i k, |A i k| ≤ B) ∧ (∀ i, |v i| ≤ B) ∧ f = fun x ↦ A *ᵥ x + v := by
  rw [Rep]; rfl

private lemma mem_rep_succ {L d d' N : ℕ} {B : ℝ} {f : (Fin d → ℝ) → Fin d' → ℝ} :
    f ∈ Rep (L + 1) d d' N B ↔ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (s : Fin n → ℝ)
      (g : (Fin n → ℝ) → Fin d' → ℝ), n ≤ N ∧ (∀ i k, |A i k| ≤ B) ∧ (∀ i, |s i| ≤ B) ∧
      g ∈ Rep L n d' N B ∧ f = fun x ↦ g (reluVec s (A *ᵥ x)) := by
  rw [Rep]; rfl

/-- The parameters of the depth-`0` network `x ↦ A x` (no hidden layer). -/
@[expose] def linParams {d d' : ℕ} (A : Matrix (Fin d') (Fin d) ℝ) : Params 0 ![d, d'] where
  weights := Fin.cases (motive := fun j : Fin 1 ↦
      Matrix (Fin (![d, d'] j.succ)) (Fin (![d, d'] j.castSucc)) ℝ) A fun j ↦ j.elim0
  shifts j := j.elim0

/-- The parameters of the network obtained by prepending the hidden layer
`x ↦ reluVec s (A x)` to the network with parameters `θ`. -/
@[expose] def consParams {L d n : ℕ} {q : Fin (L + 2) → ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (s : Fin n → ℝ) (θ : Params L q) (h : q 0 = n) :
    Params (L + 1) (Fin.cons d q : Fin (L + 3) → ℕ) where
  weights := Fin.cases (motive := fun j : Fin (L + 2) ↦
      Matrix (Fin ((Fin.cons d q : Fin (L + 3) → ℕ) j.succ))
        (Fin ((Fin.cons d q : Fin (L + 3) → ℕ) j.castSucc)) ℝ)
    (castMatrix h.symm rfl A) fun j ↦ θ.weights j
  shifts := Fin.cases (motive := fun j : Fin (L + 1) ↦
      Fin ((Fin.cons d q : Fin (L + 3) → ℕ) j.succ.castSucc) → ℝ)
    (castVec h.symm s) fun j ↦ θ.shifts j

/-- Evaluation of `consParams`: first the new hidden layer, then the network `θ`. -/
theorem eval_consParams {L d n : ℕ} {q : Fin (L + 2) → ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (s : Fin n → ℝ) (θ : Params L q) (h : q 0 = n)
    (z : Fin ((Fin.cons d q : Fin (L + 3) → ℕ) 0) → ℝ) :
    eval (consParams A s θ h) z = eval θ (castVec h.symm (reluVec s (A *ᵥ z))) := by
  rw [eval_tail]
  rfl

private lemma isWeightBounded_consParams {L d n : ℕ} {q : Fin (L + 2) → ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} {s : Fin n → ℝ} {θ : Params L q} (h : q 0 = n) {B : ℝ}
    (hA : ∀ i k, |A i k| ≤ B) (hs : ∀ i, |s i| ≤ B) (hθ : IsWeightBounded θ B) :
    IsWeightBounded (consParams A s θ h) B := by
  constructor
  · intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro i k; exact hA _ _
    · exact hθ.1 j
  · intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro i; exact hs _
    · exact hθ.2 j

/-- `fnnClass` coincides with its layer-by-layer description `Rep`. -/
theorem fnnClass_eq_rep : ∀ (L d d' N : ℕ) (B : ℝ), fnnClass d d' N L B = Rep L d d' N B
  | 0, d, d', N, B => by
    ext f
    rw [mem_rep_zero]
    constructor
    · rintro ⟨p, h₀, h₁, θ, v, -, hθ, hv, rfl⟩
      refine ⟨castMatrix h₁ h₀ (θ.weights 0), v, fun i k ↦ hθ.1 0 _ _, hv, ?_⟩
      funext x
      rw [eval_zero, castMatrix_mulVec]
    · rintro ⟨A, v, hA, hv, rfl⟩
      refine ⟨![d, d'], rfl, rfl, linParams A, v, ?_, ⟨fun j ↦ ?_, fun j ↦ j.elim0⟩, hv, ?_⟩
      · intro i h0 hl; fin_cases i <;> simp_all
      · obtain rfl : j = 0 := Fin.eq_zero j
        exact hA
      · funext x
        rw [eval_zero]
        rfl
  | L + 1, d, d', N, B => by
    ext f
    rw [mem_rep_succ]
    constructor
    · rintro ⟨p, rfl, h₁, θ, v, hw, hθ, hv, rfl⟩
      refine ⟨p (0 : Fin (L + 2)).succ, θ.weights 0, θ.shifts 0,
        fun y ↦ castVec h₁ (@eval L (fun j ↦ p j.succ) (tailParams θ) y) + v, ?_,
        fun i k ↦ hθ.1 0 _ _, fun i ↦ hθ.2 0 _, ?_, ?_⟩
      · exact hw _ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
      · rw [← fnnClass_eq_rep L]
        refine ⟨fun j ↦ p j.succ, rfl, h₁, tailParams θ, v, ?_,
          ⟨fun j ↦ hθ.1 j.succ, fun j ↦ hθ.2 j.succ⟩, hv, rfl⟩
        intro i hi0 hil
        exact hw _ (Fin.succ_ne_zero _) (by simpa [Fin.ext_iff] using hil)
      · funext x
        rw [eval_tail]
        rfl
    · rintro ⟨n, A, s, g, hn, hA, hs, hg, rfl⟩
      rw [← fnnClass_eq_rep L] at hg
      obtain ⟨q, hq0, hq1, θ, v, hw, hθ, hv, rfl⟩ := hg
      refine ⟨Fin.cons d q, rfl, (hq1 : (Fin.cons d q : Fin (L + 3) → ℕ) (Fin.last (L + 2)) = d'),
        consParams A s θ hq0, v, ?_,
        isWeightBounded_consParams hq0 hA hs hθ, hv, ?_⟩
      · intro i hi0 hil
        induction i using Fin.cases with
        | zero => exact absurd rfl hi0
        | succ j =>
          by_cases hj : j = 0
          · subst hj; simpa [hq0] using hn
          · exact hw j hj (by simpa [Fin.ext_iff] using hil)
      · funext x
        rw [eval_consParams]
        rfl


private lemma rep_mono {N N' : ℕ} {B B' : ℝ} (hN : N ≤ N') (hB : B ≤ B') :
    ∀ {L d d' : ℕ}, Rep L d d' N B ⊆ Rep L d d' N' B'
  | 0, d, d', f, hf => by
    rw [mem_rep_zero] at hf ⊢
    obtain ⟨A, v, hA, hv, rfl⟩ := hf
    exact ⟨A, v, fun i k ↦ (hA i k).trans hB, fun i ↦ (hv i).trans hB, rfl⟩
  | L + 1, d, d', f, hf => by
    rw [mem_rep_succ] at hf ⊢
    obtain ⟨n, A, s, g, hn, hA, hs, hg, rfl⟩ := hf
    exact ⟨n, A, s, g, hn.trans hN, fun i k ↦ (hA i k).trans hB, fun i ↦ (hs i).trans hB,
      rep_mono hN hB hg, rfl⟩

/-- Precomposition with a map `T` whose effect on any first-layer matrix can be absorbed. -/
private lemma rep_precomp {L d e d' N : ℕ} {B : ℝ} (T : (Fin e → ℝ) → Fin d → ℝ)
    (hT : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ), (∀ i k, |A i k| ≤ B) →
      ∃ A' : Matrix (Fin n) (Fin e) ℝ, (∀ i k, |A' i k| ≤ B) ∧ ∀ x, A' *ᵥ x = A *ᵥ T x)
    {f : (Fin d → ℝ) → Fin d' → ℝ} (hf : f ∈ Rep L d d' N B) : f ∘ T ∈ Rep L e d' N B := by
  cases L with
  | zero =>
    rw [mem_rep_zero] at hf ⊢
    obtain ⟨A, v, hA, hv, rfl⟩ := hf
    obtain ⟨A', hA', hAT⟩ := hT A hA
    exact ⟨A', v, hA', hv, by funext x; simp [hAT]⟩
  | succ L =>
    rw [mem_rep_succ] at hf ⊢
    obtain ⟨n, A, s, g, hn, hA, hs, hg, rfl⟩ := hf
    obtain ⟨A', hA', hAT⟩ := hT A hA
    exact ⟨n, A', s, g, hn, hA', hs, hg, by funext x; simp [hAT]⟩

/-- Precomposition with an injective coordinate selection. -/
theorem rep_proj {L d e d' N : ℕ} {B : ℝ} (hB : 0 ≤ B) {π : Fin d → Fin e}
    (hπ : Function.Injective π) {f : (Fin d → ℝ) → Fin d' → ℝ} (hf : f ∈ Rep L d d' N B) :
    (fun x ↦ f (x ∘ π)) ∈ Rep L e d' N B := by
  refine rep_precomp (fun x ↦ x ∘ π) (fun A hA ↦ ?_) hf
  classical
  let M : Matrix (Fin d) (Fin e) ℝ := Matrix.of fun j k ↦ if π j = k then 1 else 0
  refine ⟨A * M, fun i k ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : ∃ j, π j = k
    · obtain ⟨j₀, rfl⟩ := h
      rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
      · simpa [M] using hA i j₀
      · intro j _ hj
        simp [M, hπ.ne hj]
      · simp
    · push Not at h
      simpa [Matrix.mul_apply, M, h] using hB
  · rw [← Matrix.mulVec_mulVec]
    congr 1
    funext j
    simp [M, Matrix.mulVec, dotProduct]

/-- Reindexing (selecting/duplicating) output coordinates. -/
private lemma rep_postcomp {d' e N : ℕ} {B : ℝ} (σ : Fin e → Fin d') :
    ∀ {L d : ℕ} {f : (Fin d → ℝ) → Fin d' → ℝ}, f ∈ Rep L d d' N B →
      (fun x ↦ f x ∘ σ) ∈ Rep L d e N B
  | 0, d, f, hf => by
    rw [mem_rep_zero] at hf ⊢
    obtain ⟨A, v, hA, hv, rfl⟩ := hf
    exact ⟨A.submatrix σ id, v ∘ σ, fun i k ↦ hA _ _, fun i ↦ hv _, by
      funext x i; simp [Matrix.mulVec, dotProduct]⟩
  | L + 1, d, f, hf => by
    rw [mem_rep_succ] at hf ⊢
    obtain ⟨n, A, s, g, hn, hA, hs, hg, rfl⟩ := hf
    exact ⟨n, A, s, _, hn, hA, hs, rep_postcomp σ hg, rfl⟩

private lemma append_add_append {m n : ℕ} (a b : Fin m → ℝ) (c e : Fin n → ℝ) :
    Fin.append (a + b) (c + e) = Fin.append a c + Fin.append b e := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

private lemma abs_stackMatrix_le {m₁ m₂ n : ℕ} {A₁ : Matrix (Fin m₁) (Fin n) ℝ}
    {A₂ : Matrix (Fin m₂) (Fin n) ℝ} {B : ℝ} (h₁ : ∀ i k, |A₁ i k| ≤ B)
    (h₂ : ∀ i k, |A₂ i k| ≤ B) (i : Fin (m₁ + m₂)) (k : Fin n) :
    |stackMatrix A₁ A₂ i k| ≤ B := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [h₁, h₂]

private lemma abs_append_le {m₁ m₂ : ℕ} {v₁ : Fin m₁ → ℝ} {v₂ : Fin m₂ → ℝ} {B : ℝ}
    (h₁ : ∀ i, |v₁ i| ≤ B) (h₂ : ∀ i, |v₂ i| ≤ B) (i : Fin (m₁ + m₂)) :
    |Fin.append v₁ v₂ i| ≤ B := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [h₁, h₂]

/-- Parallelization of two networks of equal depth sharing the input. -/
theorem rep_parallel {N₁ N₂ : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∀ {L d d₁ d₂ : ℕ} {f₁ : (Fin d → ℝ) → Fin d₁ → ℝ} {f₂ : (Fin d → ℝ) → Fin d₂ → ℝ},
      f₁ ∈ Rep L d d₁ N₁ B → f₂ ∈ Rep L d d₂ N₂ B →
      (fun x ↦ Fin.append (f₁ x) (f₂ x)) ∈ Rep L d (d₁ + d₂) (N₁ + N₂) B
  | 0, d, d₁, d₂, f₁, f₂, hf₁, hf₂ => by
    rw [mem_rep_zero] at hf₁ hf₂ ⊢
    obtain ⟨A₁, v₁, hA₁, hv₁, rfl⟩ := hf₁
    obtain ⟨A₂, v₂, hA₂, hv₂, rfl⟩ := hf₂
    refine ⟨stackMatrix A₁ A₂, Fin.append v₁ v₂, abs_stackMatrix_le hA₁ hA₂,
      abs_append_le hv₁ hv₂, ?_⟩
    funext x
    rw [stackMatrix_mulVec, append_add_append]
  | L + 1, d, d₁, d₂, f₁, f₂, hf₁, hf₂ => by
    rw [mem_rep_succ] at hf₁ hf₂ ⊢
    obtain ⟨n₁, A₁, s₁, g₁, hn₁, hA₁, hs₁, hg₁, rfl⟩ := hf₁
    obtain ⟨n₂, A₂, s₂, g₂, hn₂, hA₂, hs₂, hg₂, rfl⟩ := hf₂
    refine ⟨n₁ + n₂, stackMatrix A₁ A₂, Fin.append s₁ s₂,
      fun y ↦ Fin.append (g₁ (y ∘ Fin.castAdd n₂)) (g₂ (y ∘ Fin.natAdd n₁)), by omega,
      abs_stackMatrix_le hA₁ hA₂, abs_append_le hs₁ hs₂,
      rep_parallel hB (rep_proj hB (Fin.castAdd_injective _ _) hg₁)
        (rep_proj hB (Fin.natAdd_injective _ _) hg₂), ?_⟩
    funext x
    rw [stackMatrix_mulVec, reluVec_append]
    have h₁ : ∀ (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ), Fin.append a b ∘ Fin.castAdd n₂ = a :=
      fun a b ↦ funext fun i ↦ by simp
    have h₂ : ∀ (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ), Fin.append a b ∘ Fin.natAdd n₁ = b :=
      fun a b ↦ funext fun i ↦ by simp
    simp only [h₁, h₂]


/-- Precomposition with `y ↦ y₁ - y₂` on `ℝ^{d + d}`. -/
private lemma rep_diff {L d d' N : ℕ} {B : ℝ} {f : (Fin d → ℝ) → Fin d' → ℝ}
    (hf : f ∈ Rep L d d' N B) :
    (fun y : Fin (d + d) → ℝ ↦ f fun i ↦ y (Fin.castAdd d i) - y (Fin.natAdd d i)) ∈
      Rep L (d + d) d' N B := by
  refine rep_precomp (fun y i ↦ y (Fin.castAdd d i) - y (Fin.natAdd d i))
    (fun A hA ↦ ⟨rowConcatMatrix A (-A), fun i k ↦ ?_, fun x ↦ ?_⟩) hf
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k
    · rw [rowConcatMatrix_apply_left]; exact hA _ _
    · rw [rowConcatMatrix_apply_right, Matrix.neg_apply, abs_neg]; exact hA _ _
  · conv_lhs => rw [← Fin.append_castAdd_natAdd (f := x)]
    rw [rowConcatMatrix_mulVec, Matrix.neg_mulVec, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
    rfl

private lemma rep_id {d N : ℕ} {B : ℝ} (hB : 1 ≤ B) : (fun x ↦ x) ∈ Rep 0 d d N B := by
  rw [mem_rep_zero]
  refine ⟨1, 0, fun i k ↦ ?_, fun i ↦ by simp; linarith, by funext x; simp⟩
  rw [Matrix.one_apply]
  split_ifs <;> simp <;> linarith

private lemma relu_sub_relu_neg_add (a v : ℝ) :
    Real.relu (a - -v) - Real.relu (-a - v) = a + v := by
  rw [sub_neg_eq_add, show -a - v = -(a + v) by ring, Real.relu_sub_relu_neg]

/-- Composition of networks through a `2 d₁'`-wide identity layer. -/
private lemma rep_comp {d₁' d₂' N₁ N₂ L₂ : ℕ} {B : ℝ} {f₂ : (Fin d₁' → ℝ) → Fin d₂' → ℝ}
    (hf₂ : f₂ ∈ Rep L₂ d₁' d₂' N₂ B) :
    ∀ {L₁ d₁ : ℕ} {f₁ : (Fin d₁ → ℝ) → Fin d₁' → ℝ}, f₁ ∈ Rep L₁ d₁ d₁' N₁ B →
      f₂ ∘ f₁ ∈ Rep (L₁ + L₂ + 1) d₁ d₂' (max (max N₁ N₂) (2 * d₁')) B
  | 0, d₁, f₁, hf₁ => by
    rw [mem_rep_zero] at hf₁
    obtain ⟨A, v, hA, hv, rfl⟩ := hf₁
    rw [show 0 + L₂ + 1 = L₂ + 1 by omega, mem_rep_succ]
    refine ⟨d₁' + d₁', stackMatrix A (-A), Fin.append (-v) v, _, by omega,
      abs_stackMatrix_le hA (by simpa using hA), abs_append_le (by simpa using hv) hv,
      rep_mono (le_trans (le_max_right _ _) (le_max_left _ _)) le_rfl (rep_diff hf₂), ?_⟩
    funext x
    simp only [Function.comp_apply]
    congr 1
    funext i
    rw [stackMatrix_mulVec, reluVec_append, Fin.append_left, Fin.append_right,
      Matrix.neg_mulVec]
    simp only [reluVec_apply, Pi.neg_apply, Pi.add_apply]
    rw [relu_sub_relu_neg_add]
  | L₁ + 1, d₁, f₁, hf₁ => by
    rw [mem_rep_succ] at hf₁
    obtain ⟨n, A, s, g, hn, hA, hs, hg, rfl⟩ := hf₁
    rw [show L₁ + 1 + L₂ + 1 = L₁ + L₂ + 1 + 1 by omega, mem_rep_succ]
    exact ⟨n, A, s, f₂ ∘ g, hn.trans (le_trans (le_max_left _ _) (le_max_left _ _)), hA, hs,
      rep_comp hf₂ hg, rfl⟩

/-- Rescaling: `x ↦ r^{-(L+1+k)} f (r^k x)` has parameters bounded by `B / r`. -/
private lemma rep_scale {d' N : ℕ} {B r : ℝ} (hr : 1 ≤ r) :
    ∀ {L d : ℕ} (k : ℕ) {f : (Fin d → ℝ) → Fin d' → ℝ}, f ∈ Rep L d d' N B →
      (fun x ↦ (r ^ (L + 1 + k))⁻¹ • f (r ^ k • x)) ∈ Rep L d d' N (B / r)
  | 0, d, k, f, hf => by
    rw [mem_rep_zero] at hf ⊢
    obtain ⟨A, v, hA, hv, rfl⟩ := hf
    have hr0 : 0 < r := by linarith
    have hrk : r ≤ r ^ (0 + 1 + k) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (0 + 1 + k) := pow_le_pow_right₀ hr (by omega)
    refine ⟨r⁻¹ • A, (r ^ (0 + 1 + k))⁻¹ • v, fun i k ↦ ?_, fun i ↦ ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hA i k) hr0.le
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (pow_pos hr0 _),
        inv_mul_eq_div]
      calc |v i| / r ^ (0 + 1 + k) ≤ |v i| / r :=
            div_le_div_of_nonneg_left (abs_nonneg _) hr0 hrk
        _ ≤ B / r := div_le_div_of_nonneg_right (hv i) hr0.le
    · funext x
      simp only []
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_add, smul_smul]
      congr 2
      rw [pow_add, pow_add]
      field_simp
  | L + 1, d, k, f, hf => by
    rw [mem_rep_succ] at hf ⊢
    obtain ⟨n, A, s, g, hn, hA, hs, hg, rfl⟩ := hf
    have hr0 : 0 < r := by linarith
    have hrk : r ≤ r ^ (k + 1) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (k + 1) := pow_le_pow_right₀ hr (by omega)
    refine ⟨n, r⁻¹ • A, (r ^ (k + 1))⁻¹ • s, _, hn, fun i k ↦ ?_, fun i ↦ ?_,
      rep_scale hr (k + 1) hg, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr0, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hA i k) hr0.le
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (pow_pos hr0 _),
        inv_mul_eq_div]
      calc |s i| / r ^ (k + 1) ≤ |s i| / r :=
            div_le_div_of_nonneg_left (abs_nonneg _) hr0 hrk
        _ ≤ B / r := div_le_div_of_nonneg_right (hs i) hr0.le
    · funext x
      have hpos : (0 : ℝ) < r ^ (k + 1) := pow_pos hr0 _
      have key : reluVec s (A *ᵥ (r ^ k • x)) =
          r ^ (k + 1) • reluVec ((r ^ (k + 1))⁻¹ • s) ((r⁻¹ • A) *ᵥ x) := by
        funext i
        simp only [reluVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Real.relu_smul_of_nonneg hpos.le]
        congr 1
        rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [pow_succ]
        field_simp
      simp only []
      rw [key, show L + 1 + 1 + k = L + 1 + (k + 1) by omega]


/-- `u ↦ C (D^k u)`, realized below as a depth-`k` network. -/
private def iterLin {a b : ℕ} (C : Matrix (Fin b) (Fin a) ℝ) (D : Matrix (Fin a) (Fin a) ℝ) :
    ℕ → (Fin a → ℝ) → Fin b → ℝ
  | 0 => fun u ↦ C *ᵥ u
  | k + 1 => fun u ↦ iterLin C D k (D *ᵥ u)

private lemma rep_iterLin {a b : ℕ} {B : ℝ} {C : Matrix (Fin b) (Fin a) ℝ}
    {D : Matrix (Fin a) (Fin a) ℝ} (hB : 0 ≤ B) (hC : ∀ i k, |C i k| ≤ B)
    (hD : ∀ i k, |D i k| ≤ B) : ∀ k : ℕ, iterLin C D k ∈ Rep k a b (2 * a) B
  | 0 => by
    rw [mem_rep_zero]
    exact ⟨C, 0, hC, fun _ ↦ by simpa using hB, by funext u; simp [iterLin]⟩
  | k + 1 => by
    have hD' : (fun u ↦ D *ᵥ u) ∈ Rep 0 a a (2 * a) B := by
      rw [mem_rep_zero]
      exact ⟨D, 0, hD, fun _ ↦ by simpa using hB, by funext u; simp⟩
    have h := rep_comp (rep_iterLin hB hC hD k) hD'
    rw [show 0 + k + 1 = k + 1 by omega, max_self, max_self] at h
    exact h

/-- Sums over `Fin (d' * m)` split along `finProdFinEquiv`. -/
private lemma sum_finProd {d' m : ℕ} (G : Fin (d' * m) → ℝ) :
    ∑ j, G j = ∑ a : Fin d', ∑ b : Fin m, G (finProdFinEquiv (a, b)) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]

/-! ### Lemma A.1 (Network calculus) -/

/-- Lemma A.1 (i), parallelization: networks of equal depth acting on coordinate projections
`P₁ x = x ∘ π₁`, `P₂ x = x ∘ π₂` combine into one network with widths added. The selections
`π₁`, `π₂` must be injective (the paper's "coordinate projections"); see
`not_fnnClass_parallel` for why. -/
theorem fnnClass_parallel {d d₁ d₁' d₂ d₂' N₁ N₂ L : ℕ} {B₁ B₂ : ℝ}
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    {φ₁ : (Fin d₁ → ℝ) → Fin d₁' → ℝ} {φ₂ : (Fin d₂ → ℝ) → Fin d₂' → ℝ}
    (hφ₁ : φ₁ ∈ fnnClass d₁ d₁' N₁ L B₁) (hφ₂ : φ₂ ∈ fnnClass d₂ d₂' N₂ L B₂)
    (π₁ : Fin d₁ → Fin d) (π₂ : Fin d₂ → Fin d) (hπ₁ : Function.Injective π₁)
    (hπ₂ : Function.Injective π₂) :
    (fun x ↦ Fin.append (φ₁ (x ∘ π₁)) (φ₂ (x ∘ π₂))) ∈
      fnnClass d (d₁' + d₂') (N₁ + N₂) L (max B₁ B₂) := by
  rw [fnnClass_eq_rep] at hφ₁ hφ₂ ⊢
  have _ := hB₁
  have h0 : 0 ≤ max B₁ B₂ := zero_le_one.trans (hB₂.trans (le_max_right _ _))
  exact rep_parallel h0 (rep_proj h0 hπ₁ (rep_mono le_rfl (le_max_left _ _) hφ₁))
    (rep_proj h0 hπ₂ (rep_mono le_rfl (le_max_right _ _) hφ₂))

/-- `fnnClass_parallel` fails without its injectivity hypotheses: with
`π₁ = fun _ ↦ 0 : Fin 2 → Fin 1`, the depth-`0` network `y ↦ y₀ + y₁` (weights `1`) becomes
`x ↦ 2 x₀`, which needs a weight of size `2 > max 1 1`. -/
private lemma not_fnnClass_parallel :
    ¬ ∀ (φ₁ : (Fin 2 → ℝ) → Fin 1 → ℝ) (φ₂ : (Fin 0 → ℝ) → Fin 0 → ℝ),
      φ₁ ∈ fnnClass 2 1 0 0 1 → φ₂ ∈ fnnClass 0 0 0 0 1 →
      ∀ (π₁ : Fin 2 → Fin 1) (π₂ : Fin 0 → Fin 1),
        (fun x ↦ Fin.append (φ₁ (x ∘ π₁)) (φ₂ (x ∘ π₂))) ∈
          fnnClass 1 (1 + 0) (0 + 0) 0 (max 1 1) := by
  intro h
  have hφ₁ : (fun y : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ y 0 + y 1) ∈ fnnClass 2 1 0 0 1 := by
    rw [fnnClass_eq_rep, mem_rep_zero]
    exact ⟨Matrix.of fun _ _ ↦ 1, 0, fun _ _ ↦ by simp, fun _ ↦ by simp,
      by funext y i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hφ₂ : (fun _ : Fin 0 → ℝ ↦ (0 : Fin 0 → ℝ)) ∈ fnnClass 0 0 0 0 1 := by
    rw [fnnClass_eq_rep, mem_rep_zero]
    exact ⟨0, 0, fun _ _ ↦ by simp, fun _ ↦ by simp, by funext y i; exact i.elim0⟩
  have h' := h _ _ hφ₁ hφ₂ (fun _ ↦ 0) Fin.elim0
  rw [fnnClass_eq_rep, mem_rep_zero] at h'
  obtain ⟨A, v, hA, -, hf⟩ := h'
  have e₁ := congrFun (congrFun hf (fun _ ↦ 1)) 0
  have e₀ := congrFun (congrFun hf (fun _ ↦ 0)) 0
  have happ : ∀ (u : Fin 1 → ℝ) (w : Fin 0 → ℝ), Fin.append u w 0 = u 0 :=
    fun u w ↦ Fin.append_left u w 0
  simp [Matrix.mulVec, dotProduct, happ] at e₁ e₀
  have := hA 0 0
  rw [max_self, abs_le] at this
  linarith

/-- Lemma A.1 (ii), composition. -/
theorem fnnClass_comp {d₁ d₁' d₂' N₁ N₂ L₁ L₂ : ℕ} {B₁ B₂ : ℝ}
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    {φ₁ : (Fin d₁ → ℝ) → Fin d₁' → ℝ} {φ₂ : (Fin d₁' → ℝ) → Fin d₂' → ℝ}
    (hφ₁ : φ₁ ∈ fnnClass d₁ d₁' N₁ L₁ B₁) (hφ₂ : φ₂ ∈ fnnClass d₁' d₂' N₂ L₂ B₂) :
    φ₂ ∘ φ₁ ∈ fnnClass d₁ d₂' (max (max N₁ N₂) (2 * d₁')) (L₁ + L₂ + 1) (max B₁ B₂) := by
  have _ := hB₁
  have _ := hB₂
  rw [fnnClass_eq_rep] at hφ₁ hφ₂ ⊢
  exact rep_comp (rep_mono le_rfl (le_max_right _ _) hφ₂) (rep_mono le_rfl (le_max_left _ _) hφ₁)

/-- Lemma A.1 (iii), padding by `k ≥ 1` additional layers. -/
theorem fnnClass_pad {d₁ d₁' N₁ L₁ k : ℕ} {B₁ : ℝ} (hB₁ : 1 ≤ B₁) (hk : 1 ≤ k)
    {φ₁ : (Fin d₁ → ℝ) → Fin d₁' → ℝ} (hφ₁ : φ₁ ∈ fnnClass d₁ d₁' N₁ L₁ B₁) :
    φ₁ ∈ fnnClass d₁ d₁' (max N₁ (2 * d₁')) (L₁ + k) B₁ := by
  rw [fnnClass_eq_rep] at hφ₁ ⊢
  induction k, hk using Nat.le_induction with
  | base =>
    exact rep_mono (by omega) le_rfl (rep_comp (rep_id (d := d₁') (N := 0) hB₁) hφ₁)
  | succ k hk ih =>
    exact rep_mono (by omega) le_rfl (rep_comp (rep_id (d := d₁') (N := 0) hB₁) ih)

/-- Lemma A.1 (iv), affine combination `a₁ φ₁ + a₂ φ₂ + c` of networks of equal depth and
dimensions. -/
theorem fnnClass_affineComb {d₁ d₁' N₁ N₂ L : ℕ} {B₁ B₂ : ℝ}
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    {φ₁ φ₂ : (Fin d₁ → ℝ) → Fin d₁' → ℝ}
    (hφ₁ : φ₁ ∈ fnnClass d₁ d₁' N₁ L B₁) (hφ₂ : φ₂ ∈ fnnClass d₁ d₁' N₂ L B₂)
    (a₁ a₂ c : ℝ) :
    (fun x ↦ a₁ • φ₁ x + a₂ • φ₂ x + fun _ ↦ c) ∈
      fnnClass d₁ d₁' (max (N₁ + N₂) (4 * d₁')) (L + 1)
        (max (max B₁ B₂) (max (max |a₁| |a₂|) |c|)) := by
  have _ := hB₂
  rw [fnnClass_eq_rep] at hφ₁ hφ₂ ⊢
  set Bm := max (max B₁ B₂) (max (max |a₁| |a₂|) |c|) with hBm
  have h₁ : B₁ ≤ Bm := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : B₂ ≤ Bm := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha₁ : |a₁| ≤ Bm :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have ha₂ : |a₂| ≤ Bm :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hc : |c| ≤ Bm := le_trans (le_max_right _ _) (le_max_right _ _)
  have h0 : 0 ≤ Bm := by linarith
  have hP := rep_parallel h0 (rep_mono le_rfl h₁ hφ₁) (rep_mono le_rfl h₂ hφ₂)
  have hAff : (fun y : Fin (d₁' + d₁') → ℝ ↦ a₁ • (fun i ↦ y (Fin.castAdd d₁' i)) +
      a₂ • (fun i ↦ y (Fin.natAdd d₁' i)) + fun _ ↦ c) ∈ Rep 0 (d₁' + d₁') d₁' 0 Bm := by
    rw [mem_rep_zero]
    refine ⟨rowConcatMatrix (a₁ • 1) (a₂ • 1), fun _ ↦ c, fun i k ↦ ?_, fun _ ↦ hc, ?_⟩
    · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k
      · rw [rowConcatMatrix_apply_left, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simpa using by linarith
      · rw [rowConcatMatrix_apply_right, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simpa using by linarith
    · funext y
      conv_rhs => rw [← Fin.append_castAdd_natAdd (f := y)]
      rw [rowConcatMatrix_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec]
  have h3 := rep_comp hAff hP
  refine rep_mono (N := max (max (N₁ + N₂) 0) (2 * (d₁' + d₁'))) (by omega) le_rfl ?_
  convert h3 using 1
  funext x
  simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

/-! ### Monotonicity and stacking of scalar networks -/

/-- Monotonicity of `fnnClass` in the width and the magnitude bound. -/
theorem fnnClass_mono_WB {d d' W W' L : ℕ} {B B' : ℝ} (hW : W ≤ W') (hB : B ≤ B')
    {φ : (Fin d → ℝ) → Fin d' → ℝ} (h : φ ∈ fnnClass d d' W L B) :
    φ ∈ fnnClass d d' W' L B' := by
  obtain ⟨p, h₀, h₁, θ, v, hp, hθ, hv, rfl⟩ := h
  exact ⟨p, h₀, h₁, θ, v, fun i hi hi' ↦ (hp i hi hi').trans hW, hθ.mono hB,
    fun i ↦ (hv i).trans hB, rfl⟩

/-- Monotonicity of `fnnClass` in width, depth (by padding) and magnitude bound. -/
theorem fnnClass_le {d d' W W' L L' : ℕ} {B B' : ℝ} (hW : W ≤ W') (hL : L ≤ L')
    (hB : B ≤ B') (hd' : 2 * d' ≤ W') (hB1 : 1 ≤ B)
    {φ : (Fin d → ℝ) → Fin d' → ℝ} (h : φ ∈ fnnClass d d' W L B) :
    φ ∈ fnnClass d d' W' L' B' := by
  rcases hL.eq_or_lt with rfl | hlt
  · exact fnnClass_mono_WB hW hB h
  · have := fnnClass_pad (k := L' - L) hB1 (by omega) h
    rw [Nat.add_sub_cancel' hL] at this
    exact fnnClass_mono_WB (max_le hW hd') hB this

/-- Stacking `n + 1` scalar networks `ψ₀, …, ψₙ ∈ 𝓕_{d,1}(W, L, B)` side by side gives the
network `x ↦ (ψ₀(x), …, ψₙ(x)) ∈ 𝓕_{d,n+1}((n + 1) W, L, B)`. -/
theorem parallel_mem_fnnClass {d W L : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    ∀ (n : ℕ) (ψ : Fin (n + 1) → (Fin d → ℝ) → Fin 1 → ℝ),
      (∀ i, ψ i ∈ fnnClass d 1 W L B) →
      (fun x i ↦ ψ i x 0) ∈ fnnClass d (n + 1) ((n + 1) * W) L B
  | 0, ψ, hψ => by
    rw [show (0 + 1) * W = W by ring]
    convert hψ 0 using 1
    funext x i
    fin_cases i
    rfl
  | n + 1, ψ, hψ => by
    have ih := parallel_mem_fnnClass hB n (fun i ↦ ψ i.castSucc) (fun i ↦ hψ _)
    have h := fnnClass_parallel hB hB ih (hψ (Fin.last (n + 1))) id id Function.injective_id
      Function.injective_id
    rw [max_self] at h
    rw [show (n + 1 + 1) * W = (n + 1) * W + W by ring]
    convert h using 1
    funext x i
    simp only [Function.comp_id, Fin.append_right_eq_snoc]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp

/-! ### Lemma A.2 (Magnitude-to-width transfer) -/

/-- Lemma A.2: large parameters can be traded for width,
`𝓕_{d,d'}(W, L, B) ⊆ 𝓕_{d,d'}(max {W, 2 d' ⌈B / B'²⌉}, 2L + 1, B')`. -/
theorem fnnClass_subset_magnitudeWidth {d d' W L : ℕ} {B B' : ℝ}
    (hd : 1 ≤ d) (hd' : 1 ≤ d') (hW : 1 ≤ W) (hB' : 0 < B') (hB'B : B' ≤ B) :
    fnnClass d d' W L B ⊆
      fnnClass d d' (max W (2 * d' * ⌈B / B' ^ 2⌉₊)) (2 * L + 1) B' := by
  have _ := hd
  have _ := hd'
  have _ := hW
  intro f hf
  rw [fnnClass_eq_rep] at hf ⊢
  have hB : 0 < B := hB'.trans_le hB'B
  set r := B / B' with hr_def
  have hr : 1 ≤ r := (one_le_div hB').2 hB'B
  have hr0 : 0 < r := by linarith
  have hBr : B / r = B' := by rw [hr_def]; field_simp
  set m := ⌈B / B' ^ 2⌉₊ with hm_def
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmB : r ≤ m * B' := by
    have h := Nat.le_ceil (B / B' ^ 2)
    rw [← hm_def] at h
    calc r = B / B' ^ 2 * B' := by rw [hr_def]; field_simp
      _ ≤ m * B' := mul_le_mul_of_nonneg_right h hB'.le
  have h1 := rep_scale hr 0 hf
  rw [hBr] at h1
  let grp : Fin (d' * m) → Fin d' := fun i ↦ (finProdFinEquiv.symm i).1
  have hgrp : ∀ a b, grp (finProdFinEquiv (a, b)) = a := fun a b ↦ by
    simp only [grp, Equiv.symm_apply_apply]
  have h2 := rep_postcomp grp h1
  set c := r ^ (L + 1) / (m * (m * B') ^ L) with hc_def
  have hmB0 : 0 < (m : ℝ) * B' := mul_pos hm0 hB'
  have hc0 : 0 ≤ c := by positivity
  have hcB : c ≤ B' := by
    rw [hc_def, div_le_iff₀ (by positivity)]
    calc r ^ (L + 1) ≤ (m * B') ^ (L + 1) := pow_le_pow_left₀ hr0.le hmB _
      _ = B' * (m * (m * B') ^ L) := by ring
  classical
  let D : Matrix (Fin (d' * m)) (Fin (d' * m)) ℝ :=
    Matrix.of fun i j ↦ if grp i = grp j then B' else 0
  let C : Matrix (Fin d') (Fin (d' * m)) ℝ := Matrix.of fun i j ↦ if grp j = i then c else 0
  have hD : ∀ i k, |D i k| ≤ B' := fun i k ↦ by
    simp only [D, Matrix.of_apply]; split_ifs <;> simp [abs_of_pos hB', hB'.le]
  have hC : ∀ i k, |C i k| ≤ B' := fun i k ↦ by
    simp only [C, Matrix.of_apply]; split_ifs <;> simp [abs_of_nonneg hc0, hcB, hB'.le]
  have hDt : ∀ t : Fin d' → ℝ, D *ᵥ (t ∘ grp) = ((m * B') • t) ∘ grp := fun t ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Function.comp_apply]
    rw [sum_finProd]
    simp [hgrp]
    ring
  have hCt : ∀ t : Fin d' → ℝ, C *ᵥ (t ∘ grp) = (m * c) • t := fun t ↦ by
    funext i
    simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, Function.comp_apply]
    rw [sum_finProd]
    simp [hgrp]
    ring
  have hit : ∀ (k : ℕ) (t : Fin d' → ℝ),
      iterLin C D k (t ∘ grp) = (m * c * (m * B') ^ k) • t := by
    intro k
    induction k with
    | zero => intro t; simp [iterLin, hCt]
    | succ k ih =>
      intro t
      simp only [iterLin]
      rw [hDt, ih, smul_smul, pow_succ]
      ring_nf
  have h3 := rep_comp (rep_iterLin hB'.le hC hD L) h2
  have key : (iterLin C D L ∘ fun x ↦ ((r ^ (L + 1 + 0))⁻¹ • f (r ^ 0 • x)) ∘ grp) = f := by
    funext x
    simp only [Function.comp_apply, pow_zero, one_smul, add_zero]
    rw [hit, smul_smul]
    have : (m : ℝ) * c * (m * B') ^ L = r ^ (L + 1) := by
      rw [hc_def]; field_simp
    rw [this, mul_inv_cancel₀ (pow_ne_zero _ hr0.ne'), one_smul]
  rw [key, show L + L + 1 = 2 * L + 1 by omega] at h3
  refine rep_mono ?_ le_rfl h3
  rw [show 2 * d' * m = 2 * (d' * m) by ring]
  exact max_le le_rfl (le_max_right _ _)

end Papers.arxiv_2610_22693
