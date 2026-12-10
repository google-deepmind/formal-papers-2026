/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.PiecewiseLinear
public import Papers.arxiv_2610_22693.DigitExtraction

/-!
# Higher-order point fitting (arXiv:2610.22693v1, Proposition 4.3 and Lemma B.2)

Sequences with bounded higher-order differences are fitted by networks of width `O(N)` and
depth `O(L)` at `J ≲ N² L² log N` points: the quantized `h`-th differences are stored as
base-`ζ` digits and the discrete Taylor–Newton identity is evaluated segment by segment.

## Differences from the paper's proofs

* Lemma B.2, output selection: instead of `i_q(k)`, Lemma A.8 (iii), and the gate of
  Lemma A.8 (ii), each segment computes all candidates `Y(1), …, Y(q)` as affine maps, clips
  them to `[-H, H]`, gates them with the indicators `1_{k=i}`, and sums (`stageB`, `stageC`).
  Only `|ȳ_k| ≤ H` is needed. The Taylor formulas are proved by induction, and the binomial
  coefficients are bounded by `2^q` (so `q 2^q ≤ N` is required).
* Proposition 4.3: block `m` of the staircase is flat on `[((m-1)Lq + 3/4)/J, (mLq + 1/4)/J]`,
  which gives `2M` distinct knots with gaps `≥ 1/(2J)` also for blocks of length `1`.
  Proposition 4.1 is used with `p = 3` and width parameter `2N` (the block-parameter
  interpolants have `M ≤ 3N²L` knots), and each decoder input has its own copy of `φ_block`.
-/


public section

noncomputable section

open ReluNetwork

namespace Papers.arxiv_2610_22693

/-! ### One-hidden-layer networks -/

private def shParams {d n m : ℕ} (W0 : Matrix (Fin n) (Fin d) ℝ) (v : Fin n → ℝ)
    (W1 : Matrix (Fin m) (Fin n) ℝ) : Params 1 ![d, n, m] where
  weights := Fin.cases (motive := fun j : Fin 2 ↦
      Matrix (Fin (![d, n, m] j.succ)) (Fin (![d, n, m] j.castSucc)) ℝ) W0
    (Fin.cases (motive := fun j : Fin 1 ↦
      Matrix (Fin (![d, n, m] j.succ.succ)) (Fin (![d, n, m] j.succ.castSucc)) ℝ) W1
      fun j ↦ j.elim0)
  shifts := Fin.cases (motive := fun j : Fin 1 ↦ Fin (![d, n, m] j.succ.castSucc) → ℝ) v
    fun j ↦ j.elim0

/-- A scalar function realized by one hidden layer of `n` ReLU units with all weights bounded
by `B` and no output bias. -/
private def IsShallow (d n : ℕ) (B : ℝ) (g : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (w : Fin n → Fin d → ℝ) (v α : Fin n → ℝ), (∀ m l, |w m l| ≤ B) ∧ (∀ m, |v m| ≤ B) ∧
    (∀ m, |α m| ≤ B) ∧ ∀ x, g x = ∑ m, α m * Real.relu (dotProduct (w m) x - v m)

private lemma fnnClass_of_shallow {d m n : ℕ} {B : ℝ} {f : (Fin d → ℝ) → Fin m → ℝ}
    (c : Fin m → ℝ) (hc : ∀ o, |c o| ≤ B)
    (hf : ∀ o, IsShallow d n B (fun x ↦ f x o - c o)) :
    f ∈ fnnClass d m (m * n) 1 B := by
  choose w v α hw hv hα heq using hf
  let e := (finProdFinEquiv (m := m) (n := n)).symm
  let W0 : Matrix (Fin (m * n)) (Fin d) ℝ := fun j l ↦ w (e j).1 (e j).2 l
  let v' : Fin (m * n) → ℝ := fun j ↦ v (e j).1 (e j).2
  let W1 : Matrix (Fin m) (Fin (m * n)) ℝ := fun o j ↦ if (e j).1 = o then α o (e j).2 else 0
  refine ⟨![d, m * n, m], rfl, rfl, shParams W0 v' W1, c, ?_, ⟨?_, ?_⟩, hc, ?_⟩
  · intro i h0 hl
    fin_cases i
    · exact absurd rfl h0
    · exact le_rfl
    · exact absurd rfl hl
  · intro j i k
    fin_cases j
    · exact hw _ _ _
    · change |W1 i k| ≤ B
      simp only [W1]
      split_ifs
      · exact hα _ _
      · simpa using (abs_nonneg _).trans (hc i)
  · intro j i
    obtain rfl : j = 0 := Fin.eq_zero j
    exact hv _ _
  · funext x o
    have h1 := heq o x
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    simp only [Pi.add_apply]
    change _ = (W1.mulVec (reluVec v' (W0.mulVec x))) o + c o
    congr 1
    simp only [Matrix.mulVec, dotProduct, reluVec_apply]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [W1, W0, v', Equiv.apply_symm_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single o (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp

private lemma IsShallow.congr {d n : ℕ} {B : ℝ} {g g' : (Fin d → ℝ) → ℝ}
    (hg : IsShallow d n B g) (h : ∀ x, g' x = g x) : IsShallow d n B g' := by
  obtain ⟨w, v, α, hw, hv, hα, he⟩ := hg
  exact ⟨w, v, α, hw, hv, hα, fun x ↦ (h x).trans (he x)⟩

private lemma IsShallow.castN {d n n' : ℕ} {B : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsShallow d n B g) (h : n = n') : IsShallow d n' B g := h ▸ hg

private lemma IsShallow.monoB {d n : ℕ} {B B' : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsShallow d n B g) (h : B ≤ B') : IsShallow d n B' g := by
  obtain ⟨w, v, α, hw, hv, hα, he⟩ := hg
  exact ⟨w, v, α, fun m l ↦ (hw m l).trans h, fun m ↦ (hv m).trans h,
    fun m ↦ (hα m).trans h, he⟩

private lemma isShallow_zero (d n : ℕ) {B : ℝ} (hB : 0 ≤ B) : IsShallow d n B (fun _ ↦ 0) :=
  ⟨0, 0, 0, fun _ _ ↦ by simpa using hB, fun _ ↦ by simpa using hB, fun _ ↦ by simpa using hB,
    by simp⟩

private lemma IsShallow.add {d n₁ n₂ : ℕ} {B : ℝ} {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (h₁ : IsShallow d n₁ B g₁) (h₂ : IsShallow d n₂ B g₂) :
    IsShallow d (n₁ + n₂) B (fun x ↦ g₁ x + g₂ x) := by
  obtain ⟨w₁, v₁, α₁, hw₁, hv₁, hα₁, he₁⟩ := h₁
  obtain ⟨w₂, v₂, α₂, hw₂, hv₂, hα₂, he₂⟩ := h₂
  refine ⟨Fin.append w₁ w₂, Fin.append v₁ v₂, Fin.append α₁ α₂, ?_, ?_, ?_, ?_⟩
  · intro m l; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m <;> simp [hw₁, hw₂]
  · intro m; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m <;> simp [hv₁, hv₂]
  · intro m; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m <;> simp [hα₁, hα₂]
  · intro x; change g₁ x + g₂ x = _; rw [Fin.sum_univ_add, he₁, he₂]; simp

private lemma IsShallow.smul {d n : ℕ} {B : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsShallow d n B g) {a : ℝ} (ha : |a| ≤ 1) :
    IsShallow d n B (fun x ↦ a * g x) := by
  obtain ⟨w, v, α, hw, hv, hα, he⟩ := hg
  refine ⟨w, v, fun m ↦ a * α m, hw, hv, fun m ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_mul]
    calc |a| * |α m| ≤ 1 * |α m| := by gcongr
      _ ≤ B := by simpa using hα m
  · change a * g x = _; rw [he, Finset.mul_sum]; simp [mul_assoc]

private lemma IsShallow.sum {d n : ℕ} {B : ℝ} (hB : 0 ≤ B) : ∀ {k : ℕ}
    {g : Fin k → (Fin d → ℝ) → ℝ}, (∀ i, IsShallow d n B (g i)) →
    IsShallow d (k * n) B (fun x ↦ ∑ i, g i x)
  | 0, g, _ => ((isShallow_zero d 0 hB).congr (by simp)).castN (by simp)
  | k + 1, g, hg => by
    have := (IsShallow.sum hB (g := fun i : Fin k ↦ g i.castSucc) fun i ↦ hg _).add
      (hg (Fin.last k))
    exact (this.castN (by ring)).congr fun x ↦ Fin.sum_univ_castSucc _

private lemma IsShallow.mono {d n n' : ℕ} {B B' : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsShallow d n B g) (hn : n ≤ n') (hB : B ≤ B') (hB0 : 0 ≤ B) :
    IsShallow d n' B' g :=
  (((hg.add (isShallow_zero d (n' - n) hB0)).castN (by omega)).congr (by simp)).monoB hB

private lemma isShallow_relu {d : ℕ} {B : ℝ} (w : Fin d → ℝ) (v : ℝ)
    (hw : ∀ l, |w l| ≤ B) (hv : |v| ≤ B) (hB : 1 ≤ B) :
    IsShallow d 1 B (fun x ↦ Real.relu (dotProduct w x - v)) :=
  ⟨fun _ ↦ w, fun _ ↦ v, fun _ ↦ 1, fun _ ↦ hw, fun _ ↦ hv, fun _ ↦ by simpa using hB,
    fun x ↦ by simp⟩

private lemma isShallow_aff {d : ℕ} {B : ℝ} (w : Fin d → ℝ) (v : ℝ)
    (hw : ∀ l, |w l| ≤ B) (hv : |v| ≤ B) (hB : 1 ≤ B) :
    IsShallow d 2 B (fun x ↦ dotProduct w x - v) := by
  have h1 := isShallow_relu w v hw hv hB
  have h2 := (isShallow_relu (-w) (-v) (by simpa using hw) (by simpa using hv) hB).smul
    (a := -1) (by simp)
  refine (h1.add h2).congr fun x ↦ ?_
  simp only [neg_dotProduct, neg_mul, one_mul]
  rw [show -dotProduct w x - -v = -(dotProduct w x - v) by ring]
  have := Real.relu_sub_relu_neg (dotProduct w x - v)
  linarith


/-! ### Generic class manipulations -/

private lemma fnnClass_iterate {d W D : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {φ : (Fin d → ℝ) → Fin d → ℝ} (hφ : φ ∈ fnnClass d d W D B) :
    ∀ k, φ^[k + 1] ∈ fnnClass d d (max W (2 * d)) (k * (D + 1) + D) B
  | 0 => by simpa using fnnClass_mono_WB (le_max_left _ _) le_rfl hφ
  | k + 1 => by
    have h := fnnClass_comp hB hB (fnnClass_iterate hB hφ k) hφ
    rw [← Function.iterate_succ'] at h
    have e1 : k * (D + 1) + D + D + 1 = (k + 1) * (D + 1) + D := by ring
    rw [e1, max_self] at h
    exact fnnClass_mono_WB (by simp) le_rfl h

/-- Coordinate maps: each output is an input coordinate or zero. -/
private lemma fnnClass_coords {d m : ℕ} {f : (Fin d → ℝ) → Fin m → ℝ}
    (hf : ∀ o, (∃ l, ∀ x, f x o = x l) ∨ ∀ x, f x o = 0) :
    f ∈ fnnClass d m (m * 2) 1 1 := by
  refine fnnClass_of_shallow 0 (by simp) fun o ↦ ?_
  rcases hf o with ⟨l, hl⟩ | hl
  · refine (isShallow_aff (Pi.single l 1) 0 (fun l' ↦ ?_) (by simp) le_rfl).congr fun x ↦ ?_
    · by_cases h : l' = l
      · subst h; simp
      · simp [h]
    · simp [hl, single_dotProduct]
  · exact (isShallow_zero d 2 zero_le_one).congr fun x ↦ by simp [hl]


/-- The state recursion of the segment decoder. -/
private def stRec (h : ℕ) (u0 e : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => u0 r
  | p + 1, r => stRec h u0 e p r + if r + 1 < h then stRec h u0 e p (r + 1) else e p

private lemma stRec_succ (h : ℕ) (u0 e : ℕ → ℝ) (p r : ℕ) :
    stRec h u0 e (p + 1) r =
      stRec h u0 e p r + if r + 1 < h then stRec h u0 e p (r + 1) else e p := rfl

private lemma stRec_taylor (h : ℕ) (u0 e : ℕ → ℝ) (p : ℕ) : ∀ n r, r < h →
    stRec h u0 e (p + n) r =
      ∑ s ∈ Finset.range (h - r), (n.choose s : ℝ) * stRec h u0 e p (r + s) +
        ∑ j ∈ Finset.range n, ((n - 1 - j).choose (h - 1 - r) : ℝ) * e (p + j) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    obtain ⟨m, hm⟩ : ∃ m, h - r = m + 1 := ⟨h - r - 1, by omega⟩
    rw [hm, Finset.sum_range_succ']
    simp
  | succ n ih =>
    intro r hr
    rw [← add_assoc, stRec_succ]
    by_cases hr1 : r + 1 < h
    · simp only [hr1, ↓reduceIte]
      rw [ih r hr, ih (r + 1) hr1]
      obtain ⟨m, hm⟩ : ∃ m, h - r = m + 1 + 1 := ⟨h - r - 2, by omega⟩
      have hm1 : h - (r + 1) = m + 1 := by omega
      have hm2 : h - 1 - r = m + 1 := by omega
      have hm3 : h - 1 - (r + 1) = m := by omega
      rw [hm, hm1, hm2, hm3]
      have hS : ∑ s ∈ Finset.range (m + 1 + 1), ((n + 1).choose s : ℝ) * stRec h u0 e p (r + s) =
          ∑ s ∈ Finset.range (m + 1 + 1), (n.choose s : ℝ) * stRec h u0 e p (r + s) +
          ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) * stRec h u0 e p (r + 1 + s) := by
        rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
        simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
          Nat.choose_zero_right]
        have : ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) * stRec h u0 e p (r + 1 + s) =
            ∑ s ∈ Finset.range (m + 1), (n.choose s : ℝ) * stRec h u0 e p (r + (s + 1)) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [add_assoc, add_comm 1 s]
        rw [this]
        ring
      have hE : ∑ j ∈ Finset.range (n + 1), ((n + 1 - 1 - j).choose (m + 1) : ℝ) * e (p + j) =
          ∑ j ∈ Finset.range n, ((n - 1 - j).choose (m + 1) : ℝ) * e (p + j) +
          ∑ j ∈ Finset.range n, ((n - 1 - j).choose m : ℝ) * e (p + j) := by
        rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
        simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero,
          zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : n - j = n - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
        rw [hj', Nat.choose_succ_succ']
        push_cast; ring
      rw [hS, hE]; ring
    · have hh : h = r + 1 := by omega
      subst hh
      simp only [hr1, ↓reduceIte]
      rw [ih r hr]
      simp [Finset.sum_range_succ]
      ring

private lemma fwdDiffIter_succ (r : ℕ) (y : ℕ → ℝ) (i : ℕ) :
    fwdDiffIter (r + 1) y i = fwdDiffIter r y (i + 1) - fwdDiffIter r y i := by
  simp only [fwdDiffIter, Function.iterate_succ_apply', fwdDiff]

private lemma stRec_eq_fwdDiff (h T : ℕ) (u0 e y : ℕ → ℝ)
    (hu : ∀ r, r < h → r < T → u0 r = fwdDiffIter r y 1)
    (he : ∀ p, p + 1 + h ≤ T → e p = fwdDiffIter h y (p + 1)) :
    ∀ p r, r < h → p + r < T → stRec h u0 e p r = fwdDiffIter r y (p + 1) := by
  intro p
  induction p with
  | zero => intro r hr hrT; exact hu r hr (by omega)
  | succ p ih =>
    intro r hr hrT
    rw [stRec_succ, ih r hr (by omega)]
    split_ifs with hr1
    · rw [ih (r + 1) hr1 (by omega), fwdDiffIter_succ]; ring
    · have hh : h = r + 1 := by omega
      subst hh
      rw [he p (by omega), fwdDiffIter_succ]; ring


/-- Coefficient of the state entry `s` in the `r`-th state entry after `n` steps. -/
private def cuC (r n s : ℕ) : ℝ := if r ≤ s then ((n.choose (s - r) : ℕ) : ℝ) else 0

/-- Coefficient of the digit `j` in the `r`-th state entry after `n` steps. -/
private def cbC (h r n j : ℕ) : ℝ :=
  if j < n then (((n - 1 - j).choose (h - 1 - r) : ℕ) : ℝ) else 0

private lemma stRec_taylor_fin (h q : ℕ) (u0 e : ℕ → ℝ) (p n r : ℕ) (hr : r < h)
    (hn : n ≤ q) :
    stRec h u0 e (p + n) r = ∑ s : Fin h, cuC r n s * stRec h u0 e p s +
      ∑ j : Fin q, cbC h r n j * e (p + j) := by
  rw [stRec_taylor h u0 e p n r hr]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun s ↦ cuC r n s * stRec h u0 e p s) h,
      ← Finset.sum_range_add_sum_Ico _ hr.le, Finset.sum_Ico_eq_sum_range]
    rw [Finset.sum_eq_zero (s := Finset.range r) fun s hs ↦ by
      simp [cuC, (Finset.mem_range.1 hs).not_ge]]
    simp [cuC]
  · rw [Fin.sum_univ_eq_sum_range (fun j ↦ cbC h r n j * e (p + j)) q,
      ← Finset.sum_range_add_sum_Ico _ hn]
    rw [Finset.sum_eq_zero (s := Finset.Ico n q) fun j hj ↦ by
      simp [cbC, (Finset.mem_Ico.1 hj).1.not_gt]]
    rw [add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [cbC, Finset.mem_range.1 hj]

private lemma abs_cuC_le (r n s : ℕ) : |cuC r n s| ≤ 2 ^ n := by
  unfold cuC; split_ifs
  · rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.choose_le_two_pow _ _
  · simp

private lemma abs_cbC_le (h r n j : ℕ) : |cbC h r n j| ≤ 2 ^ n := by
  unfold cbC; split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  · simp

private lemma digitValue_mem {ζ : ℕ} (hζ : 2 ≤ ζ) (b : ℕ → ℕ) (hb : ∀ k, b k ≤ ζ - 2) :
    digitValue ζ b ∈ Set.Icc (0 : ℝ) 1 := by
  have hζ' : (2 : ℝ) ≤ ζ := by exact_mod_cast hζ
  have hr0 : 0 ≤ 1 / (ζ : ℝ) := by positivity
  have hr1 : 1 / (ζ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  set g : ℕ → ℝ := fun k ↦ (1 - 1 / (ζ : ℝ)) * (1 / (ζ : ℝ)) ^ k
  have hg : Summable g := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hfg : ∀ k, (b (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1) ≤ g k := by
    intro k
    have hbk : (b (k + 1) : ℝ) ≤ ζ - 1 := by
      have := hb (k + 1)
      have : (b (k + 1) : ℝ) ≤ ((ζ - 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hζ] at this; push_cast at this; linarith
    have : g k = ((ζ : ℝ) - 1) / (ζ : ℝ) ^ (k + 1) := by
      have hz : (ζ : ℝ) ≠ 0 := by positivity
      simp only [g]; rw [one_div, inv_pow, pow_succ]; field_simp
    rw [this]; gcongr
  have hf0 : ∀ k, 0 ≤ (b (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1) := fun k ↦ by positivity
  have hf : Summable fun k ↦ (b (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1) :=
    Summable.of_nonneg_of_le hf0 hfg hg
  refine ⟨tsum_nonneg hf0, ?_⟩
  calc digitValue ζ b ≤ ∑' k, g k := Summable.tsum_le_tsum hfg hf hg
    _ = 1 := by
      simp only [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      field_simp [(by linarith : (1 : ℝ) - 1 / ζ ≠ 0)]
      exact div_self (by linarith)



/-! ### Segment network -/

/-- Decoder state `(k, z, u, θ)`. -/
private def mkS {h : ℕ} (k z : ℝ) (u : Fin h → ℝ) (θ : ℝ) : Fin (h + 3) → ℝ :=
  Fin.snoc (Fin.cons k (Fin.cons z u : Fin (h + 1) → ℝ) : Fin (h + 2) → ℝ) θ

private lemma dot_mkS {h : ℕ} (sk sz : ℝ) (su : Fin h → ℝ) (sθ : ℝ) (y : Fin (h + 3) → ℝ) :
    dotProduct (mkS sk sz su sθ) y = sk * y (Fin.castSucc 0) + sz * y (Fin.castSucc 1) +
      ∑ r, su r * y r.succ.succ.castSucc + sθ * y (Fin.last _) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [mkS, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [show (1 : Fin (h + 2)) = Fin.succ 0 from rfl]
  ring

private lemma abs_mkS_le {h : ℕ} {B sk sz sθ : ℝ} {su : Fin h → ℝ} (hk : |sk| ≤ B)
    (hz : |sz| ≤ B) (hu : ∀ r, |su r| ≤ B) (hθ : |sθ| ≤ B) (l : Fin (h + 3)) :
    |mkS sk sz su sθ l| ≤ B := by
  refine Fin.lastCases ?_ (fun l ↦ ?_) l
  · simpa [mkS] using hθ
  · rw [mkS, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun l ↦ ?_) l) l <;> simp [hk, hz, hu]

/-- Weight vector on the stage-`A` output `(k, z, u, b, θ')`. -/
private def wB {h q : ℕ} (ck cz : ℝ) (cu : Fin h → ℝ) (cb : Fin q → ℝ) (cθ : ℝ) :
    Fin ((h + 2) + (q + 1)) → ℝ :=
  Fin.append (Fin.cons ck (Fin.cons cz cu : Fin (h + 1) → ℝ)) (Fin.snoc cb cθ)

private lemma dot_wB {h q : ℕ} (ck cz : ℝ) (cu : Fin h → ℝ) (cb : Fin q → ℝ) (cθ : ℝ)
    (y : Fin ((h + 2) + (q + 1)) → ℝ) :
    dotProduct (wB ck cz cu cb cθ) y = ck * y (Fin.castAdd _ 0) + cz * y (Fin.castAdd _ 1) +
      ∑ s, cu s * y (Fin.castAdd _ s.succ.succ) + ∑ j, cb j * y (Fin.natAdd _ j.castSucc) +
      cθ * y (Fin.natAdd _ (Fin.last _)) := by
  simp only [dotProduct, wB, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.sum_univ_castSucc (n := q), Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rw [show (1 : Fin (h + 2)) = Fin.succ 0 from rfl]
  ring

private lemma abs_wB_le {h q : ℕ} {B ck cz cθ : ℝ} {cu : Fin h → ℝ} {cb : Fin q → ℝ}
    (hk : |ck| ≤ B) (hz : |cz| ≤ B) (hu : ∀ r, |cu r| ≤ B) (hb : ∀ j, |cb j| ≤ B)
    (hθ : |cθ| ≤ B) (l : Fin ((h + 2) + (q + 1))) : |wB ck cz cu cb cθ l| ≤ B := by
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) l
  · refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun l ↦ ?_) l) l <;> simp [wB, hk, hz, hu]
  · rw [wB, Fin.append_right]
    refine Fin.lastCases ?_ (fun l ↦ ?_) l <;> simp [hb, hθ]

/-- Weight vector on the stage-`B` output `(state, a, c)`. -/
private def wC {h q : ℕ} (sk sz : ℝ) (su : Fin h → ℝ) (sθ : ℝ) (sa sc : Fin q → ℝ) :
    Fin ((h + 3) + (q + q)) → ℝ :=
  Fin.append (mkS sk sz su sθ) (Fin.append sa sc)

private lemma dot_wC {h q : ℕ} (sk sz : ℝ) (su : Fin h → ℝ) (sθ : ℝ) (sa sc : Fin q → ℝ)
    (y : Fin ((h + 3) + (q + q)) → ℝ) :
    dotProduct (wC sk sz su sθ sa sc) y =
      dotProduct (mkS sk sz su sθ) (fun l ↦ y (Fin.castAdd _ l)) +
      ∑ i, sa i * y (Fin.natAdd _ (Fin.castAdd _ i)) +
      ∑ i, sc i * y (Fin.natAdd _ (Fin.natAdd _ i)) := by
  simp only [dotProduct, wC, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

private lemma abs_wC_le {h q : ℕ} {B sk sz sθ : ℝ} {su : Fin h → ℝ} {sa sc : Fin q → ℝ}
    (hk : |sk| ≤ B) (hz : |sz| ≤ B) (hu : ∀ r, |su r| ≤ B) (hθ : |sθ| ≤ B)
    (ha : ∀ i, |sa i| ≤ B) (hc : ∀ i, |sc i| ≤ B) (l : Fin ((h + 3) + (q + q))) :
    |wC sk sz su sθ sa sc l| ≤ B := by
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) l
  · simpa [wC] using abs_mkS_le hk hz hu hθ l
  · rw [wC, Fin.append_right]
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) l
    · rw [Fin.append_left]; exact ha l
    · rw [Fin.append_right]; exact hc l



/-- Indicator `1_{x = m}` on integers. -/
private def indF (x m : ℝ) : ℝ :=
  Real.relu (x - (m - 1)) - Real.relu (2 * x - 2 * m) + Real.relu (x - (m + 1))

/-- Clipping to `[-H, H]`. -/
private def clipF (H t : ℝ) : ℝ := Real.relu (t + H) - Real.relu (t - H) - H

/-- The gate `(a, c) ↦ a c` for `a ∈ {0, 1}` and `|c| ≤ H`. -/
private def gateF (H a c : ℝ) : ℝ := Real.relu (c + H * a - H) - Real.relu (-c + H * a - H)

private lemma indF_natCast (x m : ℕ) : indF x m = if x = m then 1 else 0 := by
  unfold indF
  rcases lt_trichotomy x m with h | rfl | h
  · have : (x : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [Real.relu_of_nonpos (by linarith), Real.relu_of_nonpos (by linarith),
      Real.relu_of_nonpos (by linarith), ite_eq_right h.ne]; ring
  · simp [Real.relu_of_nonneg, Real.relu_of_nonpos]
  · have : (m : ℝ) + 1 ≤ x := by exact_mod_cast h
    rw [Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith),
      Real.relu_of_nonneg (by linarith), ite_eq_right h.ne']; ring

private lemma clipF_of_abs_le {H t : ℝ} (ht : |t| ≤ H) : clipF H t = t := by
  rw [abs_le] at ht
  unfold clipF
  rw [Real.relu_of_nonneg (by linarith), Real.relu_of_nonpos (by linarith)]; ring

private lemma abs_clipF_le {H t : ℝ} (hH : 0 ≤ H) : |clipF H t| ≤ H := by
  unfold clipF
  rw [abs_le]
  rcases le_total t (-H) with h1 | h1
  · rw [Real.relu_of_nonpos (by linarith), Real.relu_of_nonpos (by linarith)]
    constructor <;> linarith
  rcases le_total t H with h2 | h2
  · rw [Real.relu_of_nonneg (by linarith), Real.relu_of_nonpos (by linarith)]
    constructor <;> linarith
  · rw [Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith)]
    constructor <;> linarith

private lemma gateF_one {H c : ℝ} : gateF H 1 c = c := by
  unfold gateF
  simp only [mul_one, add_sub_cancel_right]
  have := Real.relu_sub_relu_neg c
  linarith

private lemma gateF_zero {H c : ℝ} (hc : |c| ≤ H) : gateF H 0 c = 0 := by
  rw [abs_le] at hc
  unfold gateF
  rw [Real.relu_of_nonpos (by linarith), Real.relu_of_nonpos (by linarith)]; ring

/-- Affine evaluation of the discrete Taylor formula on the stage-`A` output. -/
private def affB (h q H : ℕ) (lam : ℝ) (r n : ℕ) (y : Fin ((h + 2) + (q + 1)) → ℝ) : ℝ :=
  ∑ s : Fin h, cuC r n s * y (Fin.castAdd _ s.succ.succ) +
    ∑ j : Fin q, lam * cbC h r n j * y (Fin.natAdd _ j.castSucc) -
    H * lam * ∑ j : Fin q, cbC h r n j

private lemma affB_eq (h q H : ℕ) (lam : ℝ) (r n : ℕ) (y : Fin ((h + 2) + (q + 1)) → ℝ) :
    affB h q H lam r n y = dotProduct (wB 0 0 (fun s ↦ cuC r n s) (fun j ↦ lam * cbC h r n j) 0) y
      - H * lam * ∑ j : Fin q, cbC h r n j := by
  simp [dot_wB, affB]

/-- Stage `B`: next position counter, copied `z`, state update `U`, remainder, segment
indicators, and clipped Taylor values. -/
private def stageB (h q H : ℕ) (lam : ℝ) (y : Fin ((h + 2) + (q + 1)) → ℝ) :
    Fin ((h + 3) + (q + q)) → ℝ :=
  Fin.append
    (mkS (Real.relu (y (Fin.castAdd _ 0) - q)) (y (Fin.castAdd _ 1))
      (fun r ↦ affB h q H lam r q y) (y (Fin.natAdd _ (Fin.last _))))
    (Fin.append (fun i ↦ indF (y (Fin.castAdd _ 0)) ((i : ℕ) + 1))
      (fun i ↦ clipF H (affB h q H lam 0 i y)))

/-- Stage `C`: gated accumulation of the clipped Taylor values. -/
private def stageC (h q H : ℕ) (y : Fin ((h + 3) + (q + q)) → ℝ) : Fin (h + 3) → ℝ :=
  mkS (y (Fin.castAdd _ (Fin.castSucc 0)))
    (y (Fin.castAdd _ (Fin.castSucc 1)) +
      ∑ i, gateF H (y (Fin.natAdd _ (Fin.castAdd _ i))) (y (Fin.natAdd _ (Fin.natAdd _ i))))
    (fun r ↦ y (Fin.castAdd _ r.succ.succ.castSucc)) (y (Fin.castAdd _ (Fin.last _)))

private lemma stageB_mem {h q H N : ℕ} {lam : ℝ} (hH : 1 ≤ H) (hN : 1 ≤ N) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hq : q * 2 ^ q ≤ N) :
    stageB h q H lam ∈
      fnnClass ((h + 2) + (q + 1)) ((h + 3) + (q + q)) (((h + 3) + (q + q)) * 3) 1
        (2 * H * N) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqN : (q : ℝ) * 2 ^ q ≤ N := by exact_mod_cast hq
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hqN' : (q : ℝ) ≤ N := le_trans (by nlinarith) hqN
  have h2N : (2 : ℝ) ^ q ≤ N := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simpa using hN'
    · exact le_trans (by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        nlinarith) hqN
  have hB1 : (1 : ℝ) ≤ 2 * H * N := by nlinarith
  have hB2 : (2 : ℝ) ≤ 2 * H * N := by nlinarith
  have hBN : (N : ℝ) ≤ 2 * H * N := by nlinarith
  have hB0 : (0 : ℝ) ≤ 2 * H * N := by linarith
  have hcu : ∀ r n, n ≤ q → ∀ s : Fin h, |cuC r n s| ≤ 2 * H * N := fun r n hn s ↦
    (abs_cuC_le r n s).trans (le_trans (pow_le_pow_right₀ (by norm_num) hn) (h2N.trans hBN))
  have hcb : ∀ r n, n ≤ q → ∀ j : Fin q, |lam * cbC h r n j| ≤ 2 * H * N := by
    intro r n hn j
    rw [abs_mul, abs_of_nonneg hl0]
    calc lam * |cbC h r n j| ≤ 1 * 2 ^ n := by
          gcongr; exact abs_cbC_le h r n j
      _ ≤ 2 * H * N := by
          rw [one_mul]; exact le_trans (pow_le_pow_right₀ (by norm_num) hn) (h2N.trans hBN)
  have hv : ∀ r n, n ≤ q → |(H : ℝ) * lam * ∑ j : Fin q, cbC h r n j| ≤ H * N := by
    intro r n hn
    rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ H)]
    have : |∑ j : Fin q, cbC h r n j| ≤ q * 2 ^ q :=
      calc |∑ j : Fin q, cbC h r n j| ≤ ∑ j : Fin q, |cbC h r n j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin q, (2 : ℝ) ^ q := Finset.sum_le_sum fun j _ ↦
            (abs_cbC_le h r n j).trans (pow_le_pow_right₀ (by norm_num) hn)
        _ = q * 2 ^ q := by simp
    calc (H : ℝ) * lam * |∑ j : Fin q, cbC h r n j| ≤ H * 1 * (q * 2 ^ q) := by gcongr
      _ ≤ H * N := by rw [mul_one]; gcongr
  have haff : ∀ r n, n ≤ q → IsShallow _ 3 (2 * H * N) (affB h q H lam r n) := by
    intro r n hn
    refine ((isShallow_aff _ _ (abs_wB_le (by simpa using hB0) (by simpa using hB0)
      (hcu r n hn) (hcb r n hn) (by simpa using hB0)) ((hv r n hn).trans (by nlinarith))
      hB1).mono (by norm_num) le_rfl hB0).congr fun y ↦ affB_eq h q H lam r n y
  have hcoord : ∀ l, IsShallow ((h + 2) + (q + 1)) 3 (2 * H * N) (fun y ↦ y l) := by
    intro l
    refine ((isShallow_aff (Pi.single l 1) 0 (fun l' ↦ ?_) (by simpa using hB0)
      hB1).mono (by norm_num) le_rfl hB0).congr fun y ↦ by simp
    by_cases h' : l' = l
    · subst h'; simpa using hB1
    · simpa [h'] using hB0
  have hk : dotProduct (wB 1 0 (0 : Fin h → ℝ) (0 : Fin q → ℝ) 0) =
      fun y ↦ y (Fin.castAdd _ 0) := by funext y; simp [dot_wB]
  have hk2 : dotProduct (wB 2 0 (0 : Fin h → ℝ) (0 : Fin q → ℝ) 0) =
      fun y ↦ 2 * y (Fin.castAdd _ 0) := by funext y; simp [dot_wB]
  have hwk1 := abs_wB_le (h := h) (q := q) (B := 2 * H * N) (ck := 1) (cz := 0) (cθ := 0)
    (cu := 0) (cb := 0) (by simpa using hB1) (by simpa using hB0)
    (fun _ ↦ by simpa using hB0) (fun _ ↦ by simpa using hB0) (by simpa using hB0)
  have hwk2 := abs_wB_le (h := h) (q := q) (B := 2 * H * N) (ck := 2) (cz := 0) (cθ := 0)
    (cu := 0) (cb := 0) (by simpa using hB2) (by simpa using hB0)
    (fun _ ↦ by simpa using hB0) (fun _ ↦ by simpa using hB0) (by simpa using hB0)
  refine fnnClass_of_shallow (Fin.append 0 (Fin.append 0 fun _ ↦ -(H : ℝ))) ?_ fun o ↦ ?_
  · intro o
    refine Fin.addCases (fun o ↦ ?_) (fun o ↦ ?_) o
    · simpa using hB0
    · rw [Fin.append_right]
      refine Fin.addCases (fun o ↦ ?_) (fun o ↦ ?_) o
      · simpa using hB0
      · simp only [Fin.append_right, abs_neg, Nat.abs_cast]; nlinarith
  refine Fin.addCases (fun o ↦ ?_) (fun o ↦ ?_) o
  · simp only [stageB, Fin.append_left, Pi.zero_apply, sub_zero]
    refine Fin.lastCases ?_ (fun o ↦ ?_) o
    · simpa [mkS] using hcoord _
    · simp only [mkS, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun o ↦ Fin.cases ?_ (fun r ↦ ?_) o) o
      · simp only [Fin.cons_zero]
        refine ((isShallow_relu _ (q : ℝ) hwk1 (by simpa using hqN'.trans hBN) hB1).mono
          (by norm_num) le_rfl hB0).congr fun y ↦ ?_
        rw [hk]
      · simpa using hcoord _
      · simpa using haff r q le_rfl
  · simp only [stageB, Fin.append_right]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) o
    · simp only [Fin.append_left, Pi.zero_apply, sub_zero, indF]
      have hi : ((i : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
      have hb1 : |((((i : ℕ) + 1 : ℕ) : ℝ) - 1)| ≤ 2 * H * N := by
        push_cast; rw [abs_le]; constructor <;> nlinarith
      have hb2 : |(2 : ℝ) * (((i : ℕ) + 1 : ℕ) : ℝ)| ≤ 2 * H * N := by
        push_cast; rw [abs_le]; constructor <;> nlinarith
      have hb3 : |((((i : ℕ) + 1 : ℕ) : ℝ) + 1)| ≤ 2 * H * N := by
        push_cast; rw [abs_le]; constructor <;> nlinarith
      have := ((isShallow_relu _ _ hwk1 hb1 hB1).add
        ((isShallow_relu _ _ hwk2 hb2 hB1).smul (a := -1) (by simp))).add
        (isShallow_relu _ _ hwk1 hb3 hB1)
      refine this.congr fun y ↦ ?_
      rw [hk, hk2]; push_cast; ring_nf
    · simp only [Fin.append_right, clipF, sub_neg_eq_add]
      have hw := abs_wB_le (h := h) (q := q) (B := 2 * H * N) (ck := 0) (cz := 0) (cθ := 0)
        (cu := fun s ↦ cuC 0 i s) (cb := fun j ↦ lam * cbC h 0 i j) (by simpa using hB0)
        (by simpa using hB0) (hcu 0 i i.isLt.le) (hcb 0 i i.isLt.le) (by simpa using hB0)
      have hvi := hv 0 i i.isLt.le
      have hb1 : |(H : ℝ) * lam * ∑ j : Fin q, cbC h 0 i j - H| ≤ 2 * H * N := by
        refine (abs_sub _ _).trans ?_; rw [Nat.abs_cast]; nlinarith
      have hb2 : |(H : ℝ) * lam * ∑ j : Fin q, cbC h 0 i j + H| ≤ 2 * H * N := by
        refine (abs_add_le _ _).trans ?_; rw [Nat.abs_cast]; nlinarith
      have := (isShallow_relu _ _ hw hb1 hB1).add
        ((isShallow_relu _ _ hw hb2 hB1).smul (a := -1) (by simp))
      refine (this.mono (by norm_num) le_rfl hB0).congr fun y ↦ ?_
      rw [affB_eq]; ring_nf



private lemma stageC_mem {h q H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    stageC h q H ∈ fnnClass ((h + 3) + (q + q)) (h + 3) ((h + 3) * (2 + q * 2)) 1
        (2 * H * N) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : (1 : ℝ) ≤ 2 * H * N := by nlinarith
  have hHB : (H : ℝ) ≤ 2 * H * N := by nlinarith
  have hB0 : (0 : ℝ) ≤ 2 * H * N := by linarith
  have hcoord : ∀ l, IsShallow ((h + 3) + (q + q)) 2 (2 * H * N) (fun y ↦ y l) := by
    intro l
    refine (isShallow_aff (Pi.single l 1) 0 (fun l' ↦ ?_) (by simpa using hB0)
      hB1).congr fun y ↦ by simp
    by_cases h' : l' = l
    · subst h'; simpa using hB1
    · simpa [h'] using hB0
  have hgate : ∀ i : Fin q, IsShallow ((h + 3) + (q + q)) 2 (2 * H * N) fun y ↦
      gateF H (y (Fin.natAdd _ (Fin.castAdd _ i))) (y (Fin.natAdd _ (Fin.natAdd _ i))) := by
    intro i
    have hs : ∀ (c : ℝ), |c| ≤ 2 * H * N → ∀ i', |(Pi.single i c : Fin q → ℝ) i'| ≤ 2 * H * N := by
      intro c hc i'
      by_cases h' : i' = i
      · subst h'; simpa using hc
      · simpa [h'] using hB0
    have hw : ∀ c : ℝ, |c| ≤ 2 * H * N → ∀ l, |wC (h := h) 0 0 0 0 (Pi.single i (H : ℝ))
        (Pi.single i c) l| ≤ 2 * H * N := fun c hc ↦
      abs_wC_le (by simpa using hB0) (by simpa using hB0) (fun _ ↦ by simpa using hB0)
        (by simpa using hB0) (hs _ (by rw [Nat.abs_cast]; exact hHB)) (hs c hc)
    have := (isShallow_relu _ (H : ℝ) (hw 1 (by simpa using hB1)) (by rw [Nat.abs_cast]; exact hHB)
      hB1).add ((isShallow_relu _ (H : ℝ) (hw (-1) (by simpa using hB1))
        (by rw [Nat.abs_cast]; exact hHB) hB1).smul (a := -1) (by simp))
    refine this.congr fun y ↦ ?_
    simp only [dot_wC, dot_mkS, Pi.single_apply, gateF]
    simp
    ring_nf
  refine fnnClass_of_shallow 0 (fun _ ↦ by simpa using hB0) fun o ↦ ?_
  simp only [Pi.zero_apply, sub_zero, stageC, mkS]
  refine Fin.lastCases ?_ (fun o ↦ ?_) o
  · simpa using (hcoord _).mono (by omega) le_rfl hB0
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun o ↦ Fin.cases ?_ (fun r ↦ ?_) o) o
    · simpa using (hcoord _).mono (by omega) le_rfl hB0
    · simp only [Fin.cons_succ, Fin.cons_zero]
      exact ((hcoord _).add (IsShallow.sum hB0 hgate)).castN (by ring)
    · simpa using (hcoord _).mono (by omega) le_rfl hB0



/-- Stage `A`: copy `(k, z, u)` and extract the digits of the remainder. -/
private def stageA {h q : ℕ} (DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ) (x : Fin (h + 3) → ℝ) :
    Fin ((h + 2) + (q + 1)) → ℝ :=
  Fin.append (x ∘ Fin.castSucc) (DX (x ∘ fun _ ↦ Fin.last (h + 2)))

/-- The segment network. -/
private def segF (h q H : ℕ) (lam : ℝ) (DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ) :
    (Fin (h + 3) → ℝ) → Fin (h + 3) → ℝ :=
  stageC h q H ∘ stageB h q H lam ∘ stageA DX

private lemma segF_mem {h q H N ζ : ℕ} {lam : ℝ} {DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ}
    (hDX : DX ∈ fnnClass 1 (q + 1) (2 * ζ ^ q) 1 ((2 * ζ ^ (q + 2) : ℕ) : ℝ))
    (hH : 1 ≤ H) (hHζ : H ≤ ζ) (hN : 1 ≤ N) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hq : q * 2 ^ q ≤ N) (hζq : ζ ^ q ≤ N) :
    segF h q H lam DX ∈ fnnClass (h + 3) (h + 3) (8 * (h + 3) * N) 5 (2 * ζ ^ 2 * N : ℕ) := by
  have hid : (fun y : Fin (h + 2) → ℝ ↦ y) ∈ fnnClass (h + 2) (h + 2) ((h + 2) * 2) 1 1 :=
    fnnClass_coords fun o ↦ Or.inl ⟨o, fun _ ↦ rfl⟩
  have hζ1 : 1 ≤ ζ := hH.trans hHζ
  have hBA : (1 : ℝ) ≤ ((2 * ζ ^ (q + 2) : ℕ) : ℝ) := by
    have : 1 ≤ 2 * ζ ^ (q + 2) := by have := Nat.one_le_pow (q + 2) ζ hζ1; omega
    exact_mod_cast this
  have hA := fnnClass_parallel le_rfl hBA hid hDX Fin.castSucc (fun _ ↦ Fin.last (h + 2))
    (Fin.castSucc_injective _) fun _ _ _ ↦ Subsingleton.elim _ _
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : (1 : ℝ) ≤ 2 * H * N := by nlinarith
  have hAB := fnnClass_comp (le_max_left _ _) hB1 hA
    (stageB_mem (h := h) (lam := lam) hH hN hl0 hl1 hq)
  have hABC := fnnClass_comp (hB1.trans (le_max_right _ _)) hB1 hAB
    (stageC_mem (h := h) (q := q) hH hN)
  refine fnnClass_mono_WB ?_ ?_ hABC
  · have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_right q (by positivity)) hq
    simp only [max_le_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> nlinarith
  · have hζ2 : (H : ℝ) ≤ ζ ^ 2 := by
      have : H ≤ ζ ^ 2 := hHζ.trans (by nlinarith)
      exact_mod_cast this
    have hζN : ((ζ ^ q : ℕ) : ℝ) ≤ N := by exact_mod_cast hζq
    simp only [max_le_iff]
    push_cast at hζN ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · nlinarith [pow_pos (show (0 : ℝ) < ζ by exact_mod_cast hζ1) 2]
    · rw [pow_add]; nlinarith [pow_pos (show (0 : ℝ) < ζ by exact_mod_cast hζ1) 2]
    · nlinarith
    · nlinarith



private lemma stageA_eval {h q ζ : ℕ} {DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ}
    (hDX : ∀ b : ℕ → ℕ, (∀ k, 1 ≤ k → b k ≤ ζ - 2) → ∀ i : Fin (q + 1),
      DX (fun _ ↦ digitValue ζ b) i =
        if (i : ℕ) < q then (b ((i : ℕ) + 1) : ℝ) else digitValue ζ (fun k ↦ b (q + k)))
    (b : ℕ → ℕ) (hb : ∀ k, b k ≤ ζ - 2) (k z : ℝ) (u : Fin h → ℝ) :
    stageA DX (mkS k z u (digitValue ζ b)) =
      Fin.append (Fin.cons k (Fin.cons z u : Fin (h + 1) → ℝ))
        (Fin.snoc (fun j : Fin q ↦ (b ((j : ℕ) + 1) : ℝ)) (digitValue ζ fun j ↦ b (q + j))) := by
  unfold stageA
  congr 1
  · funext i; simp [mkS]
  · have : (mkS k z u (digitValue ζ b) ∘ fun _ : Fin 1 ↦ Fin.last (h + 2)) =
        fun _ ↦ digitValue ζ b := by funext; simp [mkS]
    rw [this]
    funext i
    rw [hDX b fun k _ ↦ hb k]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp

/-- The digit sequence `e_p = λ (b_{p+1} - H)`. -/
private def eDig (H : ℕ) (lam : ℝ) (b : ℕ → ℕ) (j : ℕ) : ℝ := lam * ((b (j + 1) : ℝ) - H)

private lemma affB_eval (h q H : ℕ) (lam : ℝ) (b : ℕ → ℕ) (u0 : ℕ → ℝ) (p r n : ℕ)
    (hr : r < h) (hn : n ≤ q) (k z θ : ℝ) :
    affB h q H lam r n (Fin.append
      (Fin.cons k (Fin.cons z (fun s : Fin h ↦ stRec h u0 (eDig H lam b) p s) :
        Fin (h + 1) → ℝ))
      (Fin.snoc (fun j : Fin q ↦ (b (p + ((j : ℕ) + 1)) : ℝ)) θ)) =
      stRec h u0 (eDig H lam b) (p + n) r := by
  rw [stRec_taylor_fin h q u0 _ p n r hr hn]
  simp only [affB, Fin.append_left, Fin.append_right, Fin.cons_succ, Fin.snoc_castSucc]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eDig, add_assoc]; ring

private lemma indF_natCast' (x m : ℕ) : indF x ((m : ℝ) + 1) = if x = m + 1 then 1 else 0 := by
  rw [← indF_natCast]; push_cast; rfl

private lemma gateF_ite {H c : ℝ} (hc : |c| ≤ H) (P : Prop) [Decidable P] :
    gateF H (if P then 1 else 0) c = if P then c else 0 := by
  split_ifs
  · exact gateF_one
  · exact gateF_zero hc

private lemma sum_ind_eq (q m : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin q, (if m = (i : ℕ) + 1 then f i else 0) =
      if 1 ≤ m ∧ m ≤ q then f (m - 1) else 0 := by
  split_ifs with hm
  · rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin q)]
    · rw [ite_eq_left (by dsimp only; omega)]
    · intro i _ hi
      rw [ite_eq_right]; intro h; apply hi; ext; simp; omega
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right]; intro h; apply hm; have := i.isLt; omega

private lemma segF_step {h q H ζ : ℕ} {lam : ℝ} {DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ}
    (hDX : ∀ b : ℕ → ℕ, (∀ k, 1 ≤ k → b k ≤ ζ - 2) → ∀ i : Fin (q + 1),
      DX (fun _ ↦ digitValue ζ b) i =
        if (i : ℕ) < q then (b ((i : ℕ) + 1) : ℝ) else digitValue ζ (fun k ↦ b (q + k)))
    (hh : 1 ≤ h) (b : ℕ → ℕ) (hb : ∀ k, b k ≤ ζ - 2) (u0 : ℕ → ℝ) (p m : ℕ) (z : ℝ) :
    segF h q H lam DX (mkS m z (fun s ↦ stRec h u0 (eDig H lam b) p s)
        (digitValue ζ fun j ↦ b (p + j))) =
      mkS ((m - q : ℕ) : ℝ)
        (z + if 1 ≤ m ∧ m ≤ q then clipF H (stRec h u0 (eDig H lam b) (p + (m - 1)) 0) else 0)
        (fun s ↦ stRec h u0 (eDig H lam b) (p + q) s)
        (digitValue ζ fun j ↦ b (p + q + j)) := by
  have hH0 : (0 : ℝ) ≤ H := by positivity
  simp only [segF, Function.comp_apply]
  rw [stageA_eval hDX (fun j ↦ b (p + j)) (fun k ↦ hb _)]
  simp only [stageC, stageB, mkS, Fin.append_left, Fin.append_right, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, Fin.cons_one]
  have hU : ∀ r : Fin h, affB h q H lam r q (Fin.append
      (Fin.cons (m : ℝ) (Fin.cons z (fun s : Fin h ↦ stRec h u0 (eDig H lam b) p s) :
        Fin (h + 1) → ℝ))
      (Fin.snoc (fun j : Fin q ↦ (b (p + ((j : ℕ) + 1)) : ℝ))
        (digitValue ζ fun j ↦ b (p + (q + j))))) = stRec h u0 (eDig H lam b) (p + q) r :=
    fun r ↦ affB_eval h q H lam b u0 p r q r.isLt le_rfl _ _ _
  have hY : ∀ i : Fin q, affB h q H lam 0 i (Fin.append
      (Fin.cons (m : ℝ) (Fin.cons z (fun s : Fin h ↦ stRec h u0 (eDig H lam b) p s) :
        Fin (h + 1) → ℝ))
      (Fin.snoc (fun j : Fin q ↦ (b (p + ((j : ℕ) + 1)) : ℝ))
        (digitValue ζ fun j ↦ b (p + (q + j))))) = stRec h u0 (eDig H lam b) (p + i) 0 :=
    fun i ↦ affB_eval h q H lam b u0 p 0 i (by omega) i.isLt.le _ _ _
  simp only [hU, hY, indF_natCast', gateF_ite (abs_clipF_le hH0)]
  rw [sum_ind_eq q m (fun i ↦ clipF H (stRec h u0 (eDig H lam b) (p + i) 0))]
  have h1 : Real.relu ((m : ℝ) - q) = ((m - q : ℕ) : ℝ) := by
    rcases le_total m q with hmq | hmq
    · rw [Real.relu_of_nonpos (by simp [hmq]), Nat.sub_eq_zero_of_le hmq]; simp
    · rw [Real.relu_of_nonneg (by simp [hmq]), Nat.cast_sub hmq]
  have h3 : (fun j ↦ b (p + (q + j))) = fun j ↦ b (p + q + j) := by
    funext j; rw [add_assoc]
  rw [h1, h3]



private lemma segF_iter {h q H ζ : ℕ} {lam : ℝ} {DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ}
    (hDX : ∀ b : ℕ → ℕ, (∀ k, 1 ≤ k → b k ≤ ζ - 2) → ∀ i : Fin (q + 1),
      DX (fun _ ↦ digitValue ζ b) i =
        if (i : ℕ) < q then (b ((i : ℕ) + 1) : ℝ) else digitValue ζ (fun k ↦ b (q + k)))
    (hh : 1 ≤ h) (b : ℕ → ℕ) (hb : ∀ k, b k ≤ ζ - 2) (u0 : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ t, (segF h q H lam DX)^[t] (mkS k 0 (fun s ↦ u0 s) (digitValue ζ b)) =
      mkS ((k - t * q : ℕ) : ℝ)
        (if k ≤ t * q then clipF H (stRec h u0 (eDig H lam b) (k - 1) 0) else 0)
        (fun s ↦ stRec h u0 (eDig H lam b) (t * q) s) (digitValue ζ fun j ↦ b (t * q + j))
  | 0 => by
    simp only [Function.iterate_zero, id_eq, zero_mul, Nat.sub_zero, zero_add]
    rw [ite_eq_right (by omega)]
    rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', segF_iter hDX hh b hb u0 k hk t,
      segF_step hDX hh b hb u0 (t * q) (k - t * q)]
    rw [Nat.add_one_mul]
    congr 1
    · congr 1; rw [Nat.sub_sub]
    · split_ifs <;> first | omega | simp
      congr 3; omega

/-- Input embedding `(k, u, θ) ↦ (k, 0, u, θ)`. -/
private def preF (h : ℕ) (y : Fin (h + 2) → ℝ) : Fin (h + 3) → ℝ :=
  mkS (y 0) 0 (fun s ↦ y s.castSucc.succ) (y (Fin.last _))

/-- Output projection onto the accumulator. -/
private def postF (h : ℕ) (x : Fin (h + 3) → ℝ) : Fin 1 → ℝ := fun _ ↦ x (Fin.castSucc 1)

private lemma preF_mem (h : ℕ) : preF h ∈ fnnClass (h + 2) (h + 3) ((h + 3) * 2) 1 1 := by
  refine fnnClass_coords fun o ↦ ?_
  refine Fin.lastCases ?_ (fun o ↦ ?_) o
  · exact Or.inl ⟨Fin.last _, fun x ↦ by simp [preF, mkS]⟩
  · refine Fin.cases ?_ (fun o ↦ Fin.cases ?_ (fun r ↦ ?_) o) o
    · exact Or.inl ⟨0, fun x ↦ by simp [preF, mkS]⟩
    · exact Or.inr fun x ↦ by
        simp only [preF, mkS, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_zero]
    · exact Or.inl ⟨r.castSucc.succ, fun x ↦ by
        simp only [preF, mkS, Fin.snoc_castSucc, Fin.cons_succ]⟩

private lemma postF_mem (h : ℕ) : postF h ∈ fnnClass (h + 3) 1 (1 * 2) 1 1 :=
  fnnClass_coords fun _ ↦ Or.inl ⟨_, fun _ ↦ rfl⟩



/-! ### Discrete difference facts -/

private lemma fwdDiffIter_zero (y : ℕ → ℝ) (i : ℕ) : fwdDiffIter 0 y i = y i := rfl

private lemma fwdDiffIter_intMul {lam : ℝ} (y : ℕ → ℝ) : ∀ r i,
    (∀ k, k ≤ r → ∃ z : ℤ, y (i + k) = z * lam) → ∃ n : ℤ, fwdDiffIter r y i = n * lam
  | 0, i, hy => by simpa [fwdDiffIter_zero] using hy 0 le_rfl
  | r + 1, i, hy => by
    obtain ⟨n₁, h₁⟩ := fwdDiffIter_intMul y r (i + 1) fun k hk ↦ by
      simpa [add_assoc, add_comm 1 k] using hy (k + 1) (by omega)
    obtain ⟨n₂, h₂⟩ := fwdDiffIter_intMul y r i fun k hk ↦ hy k (by omega)
    exact ⟨n₁ - n₂, by rw [fwdDiffIter_succ, h₁, h₂]; push_cast; ring⟩

private lemma abs_fwdDiffIter_le {M : ℝ} (y : ℕ → ℝ) : ∀ r i,
    (∀ k, k ≤ r → |y (i + k)| ≤ M) → |fwdDiffIter r y i| ≤ 2 ^ r * M
  | 0, i, hy => by simpa [fwdDiffIter_zero] using hy 0 le_rfl
  | r + 1, i, hy => by
    have h₁ := abs_fwdDiffIter_le y r (i + 1) fun k hk ↦ by
      simpa [add_assoc, add_comm 1 k] using hy (k + 1) (by omega)
    have h₂ := abs_fwdDiffIter_le y r i fun k hk ↦ hy k (by omega)
    rw [fwdDiffIter_succ, pow_succ]
    calc |fwdDiffIter r y (i + 1) - fwdDiffIter r y i|
        ≤ |fwdDiffIter r y (i + 1)| + |fwdDiffIter r y i| := abs_sub _ _
      _ ≤ 2 ^ r * M + 2 ^ r * M := by linarith
      _ = 2 ^ r * 2 * M := by ring

private lemma fwdDiffIter_sub (y y' : ℕ → ℝ) : ∀ r i,
    fwdDiffIter r (fun j ↦ y j - y' j) i = fwdDiffIter r y i - fwdDiffIter r y' i
  | 0, i => rfl
  | r + 1, i => by
    rw [fwdDiffIter_succ, fwdDiffIter_succ, fwdDiffIter_succ, fwdDiffIter_sub y y' r,
      fwdDiffIter_sub y y' r]; ring

private lemma fwdDiffIter_shift (y : ℕ → ℝ) (c : ℕ) : ∀ r i,
    fwdDiffIter r (fun j ↦ y (c + j)) i = fwdDiffIter r y (c + i)
  | 0, i => rfl
  | r + 1, i => by
    rw [fwdDiffIter_succ, fwdDiffIter_succ, fwdDiffIter_shift y c r, fwdDiffIter_shift y c r,
      add_assoc]

/-! ### Lemma B.2 -/

private lemma blockEvaluator_aux (h : ℕ) (hh : 1 ≤ h) (H ζ q L' : ℕ) (hH : H = 2 ^ (h + 2))
    (hζ : ζ = 2 * H + 2) (lam : ℝ) (hl0 : 0 < lam)
    (DX : (Fin 1 → ℝ) → Fin (q + 1) → ℝ)
    (hDX : ∀ b : ℕ → ℕ, (∀ k, 1 ≤ k → b k ≤ ζ - 2) → ∀ i : Fin (q + 1),
      DX (fun _ ↦ digitValue ζ b) i =
        if (i : ℕ) < q then (b ((i : ℕ) + 1) : ℝ) else digitValue ζ (fun k ↦ b (q + k)))
    (T : ℕ) (ybar : ℕ → ℝ) (hT1 : 1 ≤ T) (hTL : T ≤ (L' + 1) * q)
    (hint : ∀ j, 1 ≤ j → j ≤ T → ∃ z : ℤ, ybar j = z * lam)
    (hdiff : ∀ r, r ≤ min (h - 1) (T - 1) → ∀ j, 1 ≤ j → j + r ≤ T →
      |fwdDiffIter r ybar j| ≤ (H : ℝ))
    (hdiffh : ∀ j, 1 ≤ j → j + h ≤ T → |fwdDiffIter h ybar j| ≤ (H : ℝ) * lam) :
    ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (H : ℝ)) ∧ θ ∈ Set.Icc 0 1 ∧
      ∀ k, 1 ≤ k → k ≤ T →
        (postF h ∘ ((segF h q H lam DX)^[L' + 1] ∘ preF h))
          (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar k := by
  have hH0 : (0 : ℝ) ≤ H := by positivity
  -- integer `h`-th differences
  have hdz : ∀ j, ∃ d : ℤ, |d| ≤ H ∧ (1 ≤ j → j + h ≤ T → fwdDiffIter h ybar j = d * lam) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j + h ≤ T
    · obtain ⟨n, hn⟩ := fwdDiffIter_intMul ybar h j fun k hk ↦ hint (j + k) (by omega)
        (by omega)
      refine ⟨n, ?_, fun _ _ ↦ hn⟩
      have := hdiffh j hj.1 hj.2
      rw [hn, abs_mul, abs_of_pos hl0] at this
      have : |(n : ℝ)| ≤ H := le_of_mul_le_mul_right this hl0
      exact_mod_cast this
    · exact ⟨0, by simp, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hj⟩
  choose dz hdzb hdze using hdz
  set b : ℕ → ℕ := fun j ↦ (dz j + H).toNat with hbdef
  have hbH : ∀ j, ((b j : ℕ) : ℝ) - H = dz j := by
    intro j
    have h1 := (abs_le.1 (hdzb j)).1
    have : ((b j : ℕ) : ℤ) = dz j + H := Int.toNat_of_nonneg (by omega)
    have : ((b j : ℕ) : ℝ) = (dz j : ℝ) + H := by exact_mod_cast this
    linarith
  have hb : ∀ j, b j ≤ ζ - 2 := by
    intro j
    have h1 := (abs_le.1 (hdzb j)).2
    have h2 := (abs_le.1 (hdzb j)).1
    have : ((b j : ℕ) : ℤ) = dz j + H := Int.toNat_of_nonneg (by omega)
    omega
  set u0 : ℕ → ℝ := fun r ↦ if r < T then fwdDiffIter r ybar 1 else 0 with hu0
  refine ⟨fun r ↦ u0 r, digitValue ζ b, fun r ↦ ?_, digitValue_mem (by omega) b hb, ?_⟩
  · simp only [hu0]
    split_ifs with hr
    · exact hdiff r (by have := r.isLt; omega) 1 le_rfl (by omega)
    · simp
  intro k hk1 hkT
  have hpre : preF h (Fin.cons (k : ℝ) (Fin.snoc (fun r : Fin h ↦ u0 r) (digitValue ζ b) :
      Fin (h + 1) → ℝ)) = mkS k 0 (fun s ↦ u0 s) (digitValue ζ b) := by
    simp only [preF, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc]
    congr 1
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  simp only [Function.comp_apply, postF]
  rw [hpre, segF_iter hDX hh b hb u0 k hk1 (L' + 1), ite_eq_left (by omega)]
  have hst : stRec h u0 (eDig H lam b) (k - 1) 0 = ybar k := by
    have := stRec_eq_fwdDiff h T u0 (eDig H lam b) ybar (fun r hr hrT ↦ by simp [hu0, hrT])
      (fun p hp ↦ by simp only [eDig]; rw [hbH, hdze (p + 1) (by omega) (by omega)]; ring)
      (k - 1) 0 (by omega) (by omega)
    rw [this, fwdDiffIter_zero]; congr 1; omega
  have hbd : |stRec h u0 (eDig H lam b) (k - 1) 0| ≤ H := by
    have := hdiff 0 (Nat.zero_le _) k hk1 (by omega)
    rwa [hst, ← fwdDiffIter_zero ybar k]
  simp only [mkS, Fin.snoc_castSucc, Fin.cons_one, Fin.cons_zero]
  rw [clipF_of_abs_le hbd, hst]

/-- Lemma B.2 (block evaluator). With `H = 2^{h+2}` and `ζ = 2H + 2`, for `N ≥ ζ` and
`q ≤ ⌊log_ζ N⌋` there is a decoder `φ_dec ∈ 𝓕̃_{h+2,1}(N, L, N)` (constant depending only on
`h`) such that every block `ȳ₁, …, ȳ_T` (`1 ≤ T ≤ Lq`) of integer multiples of `λ` with
`|Δ^r ȳ_j| ≤ H` for `r < h` and `|Δ^h ȳ_j| ≤ Hλ` is decoded exactly from some stored state
`u ∈ [-H, H]^h` and `θ ∈ [0, 1]`: `φ_dec(k, u₀, …, u_{h-1}, θ) = ȳ_k` for `k = 1, …, T`. -/
theorem blockEvaluator (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : ℕ, 0 < A ∧ ∀ (lam : ℝ) (N L q : ℕ), 0 < lam → lam < 1 → 1 ≤ N → 1 ≤ L → 1 ≤ q →
      q ≤ Nat.log (2 * 2 ^ (h + 2) + 2) N → 2 * 2 ^ (h + 2) + 2 ≤ N →
      ∃ φ ∈ fnnClass (h + 2) 1 (A * N) (A * L) ((A * N : ℕ) : ℝ),
        ∀ (T : ℕ) (ybar : ℕ → ℝ), 1 ≤ T → T ≤ L * q →
          (∀ j, 1 ≤ j → j ≤ T → ∃ z : ℤ, ybar j = z * lam) →
          (∀ r, r ≤ min (h - 1) (T - 1) → ∀ j, 1 ≤ j → j + r ≤ T →
            |fwdDiffIter r ybar j| ≤ (2 ^ (h + 2) : ℕ)) →
          (∀ j, 1 ≤ j → j + h ≤ T → |fwdDiffIter h ybar j| ≤ (2 ^ (h + 2) : ℕ) * lam) →
          ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧ θ ∈ Set.Icc 0 1 ∧
            ∀ k, 1 ≤ k → k ≤ T →
              φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ (h + 2) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 2 * H + 2 := ⟨_, rfl⟩
  rw [← hH, ← hζ]
  have hH1 : 1 ≤ H := hH ▸ Nat.one_le_two_pow
  have hζ0 : 0 < ζ := by omega
  refine ⟨8 * (h + 3) * ζ ^ 2, by positivity, ?_⟩
  intro lam N L q hl0 hl1 hN hL hq hqlog hζN
  have hζ3 : 3 ≤ ζ := by omega
  obtain ⟨DX, hDXmem, hDX⟩ := digitExtraction (ζ := ζ) (n := q) hζ3 hq
  have hζq : ζ ^ q ≤ N := Nat.pow_le_of_le_log (by omega) hqlog
  have hq2 : q * 2 ^ q ≤ N := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 2 ^ q * 2 ^ q ≤ ζ ^ q := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) q
    calc q * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ h1.le
      _ ≤ N := h2.trans hζq
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hseg := segF_mem (h := h) (lam := lam) hDXmem hH1 (by omega) hN hl0.le hl1.le hq2 hζq
  have hB1 : (1 : ℝ) ≤ ((2 * ζ ^ 2 * N : ℕ) : ℝ) := by
    have : 1 ≤ 2 * ζ ^ 2 * N := by have := Nat.one_le_pow 2 ζ (by omega); nlinarith
    exact_mod_cast this
  have hit := fnnClass_iterate hB1 hseg L'
  have hpi := fnnClass_comp le_rfl hB1 (preF_mem h) hit
  have hdec := fnnClass_comp (le_max_left _ _) le_rfl hpi (postF_mem h)
  have hζ2 : 1 ≤ ζ ^ 2 := Nat.one_le_pow _ _ hζ0
  have hA9 : 9 ≤ 8 * (h + 3) * ζ ^ 2 := by nlinarith
  have hdec' := fnnClass_le (le_max_left _ _) (L' := 8 * (h + 3) * ζ ^ 2 * (L' + 1))
    (by nlinarith) le_rfl (le_max_right _ _)
    (le_max_left _ _ |>.trans' le_rfl |>.trans (le_max_left _ _)) hdec
  have hWA : ∀ x, x ≤ 8 * (h + 3) * N → x ≤ 8 * (h + 3) * ζ ^ 2 * N := fun x hx ↦
    hx.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  have hBA : 2 * ζ ^ 2 * N ≤ 8 * (h + 3) * ζ ^ 2 * N := by
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have hBA1 : 1 ≤ 8 * (h + 3) * ζ ^ 2 * N := by nlinarith
  refine ⟨_, fnnClass_mono_WB ?_ ?_ hdec', fun T ybar hT1 hTL hint hdiff hdiffh ↦
    blockEvaluator_aux h hh H ζ q L' hH hζ lam hl0 DX hDX T ybar hT1 hTL hint hdiff hdiffh⟩
  · simp only [max_le_iff]
    refine ⟨⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> apply hWA <;> nlinarith
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> exact_mod_cast (by omega)



/-! ### Proposition 4.3 -/

private lemma abs_sub_floor_le {lam : ℝ} (hl : 0 < lam) (a : ℝ) : |a - ⌊a / lam⌋ * lam| ≤ lam := by
  have h1 : (⌊a / lam⌋ : ℝ) ≤ a / lam := Int.floor_le _
  have h2 : a / lam < ⌊a / lam⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  rw [abs_le]; constructor <;> nlinarith

private lemma abs_fwdDiffIter_floor_le {lam : ℝ} (hl : 0 < lam) (y : ℕ → ℝ) (r i : ℕ) :
    |fwdDiffIter r (fun j ↦ ⌊y j / lam⌋ * lam) i| ≤ |fwdDiffIter r y i| + 2 ^ r * lam := by
  have h1 := fwdDiffIter_sub y (fun j ↦ ⌊y j / lam⌋ * lam) r i
  have h2 := abs_fwdDiffIter_le (M := lam) (fun j ↦ y j - ⌊y j / lam⌋ * lam) r i
    fun k _ ↦ abs_sub_floor_le hl _
  rw [h1] at h2
  have := abs_sub_abs_le_abs_sub (fwdDiffIter r y i)
    (fwdDiffIter r (fun j ↦ ⌊y j / lam⌋ * lam) i)
  rw [abs_sub_comm] at h2
  linarith [abs_sub_abs_le_abs_sub (fwdDiffIter r (fun j ↦ ⌊y j / lam⌋ * lam) i)
    (fwdDiffIter r y i)]


/-- Block data for Proposition 4.3: each block of the rounded sequence is decoded by the
common decoder `φ`. -/
private lemma spf_blocks (h : ℕ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {L q J J' K M : ℕ}
    (hKdef : K = L * q) (hK : 1 ≤ K) (hJ' : J' = max J 1) (hMK1 : M * K ≤ J' + K - 1)
    {φ : (Fin (h + 2) → ℝ) → Fin 1 → ℝ}
    (hφspec : ∀ (T : ℕ) (ybar : ℕ → ℝ), 1 ≤ T → T ≤ L * q →
      (∀ j, 1 ≤ j → j ≤ T → ∃ z : ℤ, ybar j = z * lam) →
      (∀ r, r ≤ min (h - 1) (T - 1) → ∀ j, 1 ≤ j → j + r ≤ T →
        |fwdDiffIter r ybar j| ≤ (2 ^ (h + 2) : ℕ)) →
      (∀ j, 1 ≤ j → j + h ≤ T → |fwdDiffIter h ybar j| ≤ (2 ^ (h + 2) : ℕ) * lam) →
      ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧ θ ∈ Set.Icc 0 1 ∧
        ∀ k, 1 ≤ k → k ≤ T → φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar k)
    (y : ℕ → ℝ) (hdiff : ∀ r, r ≤ h - 1 → ∀ i, 1 ≤ i → i + r ≤ J → |fwdDiffIter r y i| ≤ 1)
    (hdiffh : ∀ i, 1 ≤ i → i + h ≤ J → |fwdDiffIter h y i| ≤ lam) :
    ∃ (U : ℕ → Fin h → ℝ) (Θ : ℕ → ℝ), (∀ m r, |U m r| ≤ (2 ^ (h + 2) : ℕ)) ∧
      (∀ m, Θ m ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ m, 1 ≤ J → 1 ≤ m → m ≤ M → ∀ k, 1 ≤ k →
        k ≤ min K (J - (m - 1) * K) →
        φ (Fin.cons (k : ℝ) (Fin.snoc (U m) (Θ m) : Fin (h + 1) → ℝ)) 0 =
          ⌊y ((m - 1) * K + k) / lam⌋ * lam := by
  set ybar : ℕ → ℝ := fun j ↦ ⌊y j / lam⌋ * lam with hybar
  have hblock : ∀ m, ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧
      θ ∈ Set.Icc (0 : ℝ) 1 ∧ (1 ≤ J → 1 ≤ m → m ≤ M → ∀ k, 1 ≤ k → k ≤ min K (J - (m - 1) * K) →
        φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar ((m - 1) * K + k)) := by
    intro m
    by_cases hm : 1 ≤ J ∧ 1 ≤ m ∧ m ≤ M
    · obtain ⟨hJ1, hm1, hmM⟩ := hm
      have hJJ : J' = J := by rw [hJ']; exact max_eq_left hJ1
      have hcm : (m - 1) * K < J := by
        have : (m - 1) * K ≤ (M - 1) * K := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.sub_one_mul M K] at this; omega
      have h2h : (1 : ℝ) + 2 ^ h ≤ ((2 ^ (h + 2) : ℕ) : ℝ) := by
        push_cast; rw [pow_add]; nlinarith [one_le_pow₀ (M₀ := ℝ) (n := h) one_le_two]
      have hdr : ∀ r, r ≤ min (h - 1) (min K (J - (m - 1) * K) - 1) → ∀ j, 1 ≤ j →
          j + r ≤ min K (J - (m - 1) * K) →
          |fwdDiffIter r (fun k ↦ ybar ((m - 1) * K + k)) j| ≤ ((2 ^ (h + 2) : ℕ) : ℝ) := by
        intro r hr j hj1 hjT
        rw [fwdDiffIter_shift]
        refine (abs_fwdDiffIter_floor_le hl0 y r _).trans ?_
        have h1 := hdiff r (by omega) ((m - 1) * K + j) (by omega) (by omega)
        have h2 : (2 : ℝ) ^ r * lam ≤ 2 ^ h := by
          have := pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (show r ≤ h by omega)
          nlinarith [pow_pos (two_pos (α := ℝ)) r]
        linarith
      have hdh : ∀ j, 1 ≤ j → j + h ≤ min K (J - (m - 1) * K) →
          |fwdDiffIter h (fun k ↦ ybar ((m - 1) * K + k)) j| ≤
            ((2 ^ (h + 2) : ℕ) : ℝ) * lam := by
        intro j hj1 hjT
        rw [fwdDiffIter_shift]
        refine (abs_fwdDiffIter_floor_le hl0 y h _).trans ?_
        have h1 := hdiffh ((m - 1) * K + j) (by omega) (by omega)
        nlinarith
      obtain ⟨u, θ, hu, hθ, hval⟩ := hφspec (min K (J - (m - 1) * K))
        (fun k ↦ ybar ((m - 1) * K + k)) (by omega) (by rw [← hKdef]; omega)
        (fun j _ _ ↦ ⟨_, rfl⟩) hdr hdh
      exact ⟨u, θ, hu, hθ, fun _ _ _ ↦ hval⟩
    · exact ⟨0, 0, fun _ ↦ by simp, ⟨le_rfl, zero_le_one⟩,
        fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hm⟩
  choose U Θ hU hΘ hUΘ using hblock
  exact ⟨U, Θ, hU, hΘ, hUΘ⟩

/-! #### Scalar networks and Proposition 4.1 with `p = 3` -/

private lemma scalar_le {W W' L L' : ℕ} {B B' : ℝ} (hW : W ≤ W') (hL : L ≤ L') (hB : B ≤ B')
    (h2 : 2 ≤ W') (hB1 : 1 ≤ B) {g : ℝ → ℝ} (hg : g ∈ scalarFnnClass W L B) :
    g ∈ scalarFnnClass W' L' B' := by
  obtain ⟨φ, hφ, e⟩ := hg
  exact ⟨φ, fnnClass_le hW hL hB (by omega) hB1 hφ, e⟩

private lemma scalar_comp {W L₁ L₂ : ℕ} {B : ℝ} (hB : 1 ≤ B) (hW : 2 ≤ W) {g₁ g₂ : ℝ → ℝ}
    (h₁ : g₁ ∈ scalarFnnClass W L₁ B) (h₂ : g₂ ∈ scalarFnnClass W L₂ B) :
    (fun x ↦ g₂ (g₁ x)) ∈ scalarFnnClass W (L₁ + L₂ + 1) B := by
  obtain ⟨φ₁, hφ₁, e₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, e₂⟩ := h₂
  refine ⟨φ₂ ∘ φ₁, fnnClass_mono_WB (by omega) (max_self B).le (fnnClass_comp hB hB hφ₁ hφ₂),
    fun x ↦ ?_⟩
  have : φ₁ (fun _ ↦ x) = fun _ ↦ g₁ x := funext fun i ↦ by rw [Subsingleton.elim i 0, e₁]
  simp only [Function.comp_apply, this, e₂]

private lemma scalar_sub {W W' L : ℕ} {B : ℝ} (hB : 1 ≤ B) (hW : 2 * W ≤ W') (hW2 : 2 ≤ W)
    {g₁ g₂ : ℝ → ℝ} (h₁ : g₁ ∈ scalarFnnClass W L B) (h₂ : g₂ ∈ scalarFnnClass W L B) :
    (fun x ↦ g₁ x - g₂ x) ∈ scalarFnnClass W' (L + 1) B := by
  obtain ⟨φ₁, hφ₁, e₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, e₂⟩ := h₂
  refine ⟨_, fnnClass_mono_WB (by omega) ?_ (fnnClass_affineComb hB hB hφ₁ hφ₂ 1 (-1) 0),
    fun x ↦ ?_⟩
  · simp only [max_self, abs_one, abs_neg, abs_zero]
    exact max_le le_rfl (max_le hB (by linarith))
  · simp [e₁, e₂, sub_eq_add_neg]

private lemma scalar_sub_one : (fun z : ℝ ↦ z - 1) ∈ scalarFnnClass 2 0 1 :=
  ⟨_, mem_fnnClass_affine (Equiv.refl (Fin 1)) (fun _ _ ↦ 1) (fun _ ↦ -1) (by simp) (by simp),
    fun x ↦ by simp [sub_eq_add_neg]⟩

private lemma ceil_logb_le {N n e : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (h : n ≤ N ^ e) :
    ⌈Real.logb N n⌉₊ ≤ e := by
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by exact_mod_cast hN) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast h

/-- Proposition 4.1 with `p = 3`. -/
private lemma cpwl_mem3 {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hM : M ≤ N ^ 2 * L) {x y : ℕ → ℝ} {g : ℝ → ℝ} (hg : IsCPwLInterp M x y g) (hx0 : 0 ≤ x 1)
    (hxM : x M ≤ (((N * L) ^ 3 : ℕ) : ℝ))
    (hgap : ∀ i, 1 ≤ i → i < M → 1 ≤ (((N * L) ^ 3 : ℕ) : ℝ) * (x (i + 1) - x i))
    (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ (((N * L) ^ 3 : ℕ) : ℝ)) :
    g ∈ scalarFnnClass (4 * N) (33 * L) N := by
  have hp : ((N * L : ℕ) : ℝ) ^ (3 : ℝ) = (((N * L) ^ 3 : ℕ) : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  have hP : (0 : ℝ) < (((N * L) ^ 3 : ℕ) : ℝ) := by
    have : 0 < N * L := Nat.mul_pos (by omega) (by omega)
    positivity
  have h33 : ⌈5 * (3 : ℝ)⌉₊ + 18 = 33 := by
    rw [show (5 : ℝ) * 3 = ((15 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have := cpwlInterp_mem (p := 3) (by norm_num) hN hL hM1 hM hx0 (hxM.trans hp.ge)
    (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ (hy i h1 h2).trans hp.ge) hg
  · rwa [h33] at this
  · rw [Real.rpow_neg (by positivity), hp, inv_le_iff_one_le_mul₀' hP]
    exact hgap i h1 h2

private lemma cpwl_plateau {M : ℕ} {x y : ℕ → ℝ} {g : ℝ → ℝ} (hg : IsCPwLInterp M x y g)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i < M) (hy : y (i + 1) = y i) {t : ℝ}
    (ht : t ∈ Set.Icc (x i) (x (i + 1))) : g t = y i := by
  rw [hg.2.2 i hi hiM t ht, hy, sub_self, zero_div, zero_mul, add_zero]

private lemma cpwl_knot {M : ℕ} {y : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : IsCPwLInterp M (fun j ↦ (j : ℝ)) y g) {m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    g m = y m := by
  rcases hmM.lt_or_eq with h | rfl
  · rw [hg.2.2 m hm h m ⟨le_rfl, by push_cast; linarith⟩]
    simp
  · exact hg.2.1 _ le_rfl

/-! #### Step 1: block index and position -/

/-- Knots of the staircase `φ_block`, in units of `1 / J`: block `m` is the plateau
`[(m - 1) K + 3/4, m K + 1/4]`, and the ramp to block `m + 1` is `[m K + 1/4, m K + 3/4]`. -/
private def knotX (K j : ℕ) : ℝ := ((j / 2 : ℕ) : ℝ) * K + if j % 2 = 0 then 1 / 4 else 3 / 4

private lemma knotX_gap (K j : ℕ) (hK : 1 ≤ K) : 1 / 2 ≤ knotX K (j + 1) - knotX K j := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
  · unfold knotX
    rw [show (2 * a + 1) / 2 = a by omega, show 2 * a / 2 = a by omega,
      ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  · unfold knotX
    rw [show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * a + 1) / 2 = a by omega,
      ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; nlinarith

/-- The staircase `φ_block` (Proposition 4.1 with width and depth parameters `2N, 2L`): it
equals `m` at the sample points `((m - 1) K + k) / J`, `k = 1, …, K`, of block `m`. -/
private lemma spf_block {N L K M J : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hM1 : 1 ≤ M) (hM : 2 * M ≤ (2 * N) ^ 2 * (2 * L))
    (hMK : M * K + 1 ≤ (2 * N * (2 * L)) ^ 3) (hJN : 2 * J ≤ (2 * N * (2 * L)) ^ 3) :
    ∃ gb ∈ scalarFnnClass (8 * N) (66 * L) (2 * N : ℕ), ∀ m k, 1 ≤ m → m ≤ M → 1 ≤ k →
      k ≤ K → gb ((((m - 1) * K + k : ℕ) : ℝ) / J) = m := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨gb, hgb⟩ := exists_isCPwLInterp (fun j ↦ knotX K j / J)
    (fun j ↦ (((j + 1) / 2 : ℕ) : ℝ)) (2 * M) (by omega) fun i _ _ ↦
      div_lt_div_of_pos_right (by linarith [knotX_gap K i hK]) (by linarith)
  have hMK' : ((M * K + 1 : ℕ) : ℝ) ≤ (((2 * N * (2 * L)) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hMK
  have hJN' : ((2 * J : ℕ) : ℝ) ≤ (((2 * N * (2 * L)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hJN
  push_cast at hMK' hJN'
  refine ⟨gb, ?_, fun m k hm1 hmM hk1 hkK ↦ ?_⟩
  · refine scalar_le (by omega) (by omega) le_rfl (by omega)
      (by exact_mod_cast (by omega : 1 ≤ 2 * N))
      (cpwl_mem3 (by omega) (by omega) (by omega) hM hgb
        (div_nonneg (by norm_num [knotX]) (by linarith)) ?_ (fun i _ _ ↦ ?_) (fun i _ hi ↦ ?_))
    · refine (div_le_self (by unfold knotX; positivity) hJ').trans ?_
      unfold knotX
      rw [show 2 * M / 2 = M by omega, ite_eq_left (by omega)]
      push_cast; linarith
    · have := knotX_gap K i hK
      rw [← sub_div, mul_div_assoc', le_div_iff₀ (by linarith)]
      push_cast; nlinarith
    · rw [abs_of_nonneg (by positivity)]
      have : (i + 1) / 2 ≤ M * K + 1 := by
        have := Nat.le_mul_of_pos_right M (by omega : 0 < K); omega
      have : ((((i + 1) / 2 : ℕ)) : ℝ) ≤ ((M * K + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
  · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
    have e1 : knotX K (2 * m - 1) = ((m : ℝ) - 1) * K + 3 / 4 := by
      unfold knotX
      rw [show (2 * m - 1) / 2 = m - 1 by omega, ite_eq_right (by omega), Nat.cast_sub hm1]
      push_cast; ring
    have e2 : knotX K (2 * m - 1 + 1) = (m : ℝ) * K + 1 / 4 := by
      unfold knotX
      rw [show (2 * m - 1 + 1) / 2 = m by omega, ite_eq_left (by omega)]
    have ht : (((m - 1) * K + k : ℕ) : ℝ) = ((m : ℝ) - 1) * K + k := by
      push_cast [Nat.cast_sub hm1]; ring
    rw [cpwl_plateau hgb (i := 2 * m - 1) (by omega) (by omega)
      (by simp only [show (2 * m - 1 + 1 + 1) / 2 = (2 * m - 1 + 1) / 2 by omega]),
      show (2 * m - 1 + 1) / 2 = m by omega]
    constructor
    · change knotX K (2 * m - 1) / J ≤ _
      rw [e1, ht]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · change _ ≤ knotX K (2 * m - 1 + 1) / J
      rw [e2, ht]; exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- The position `φ_pos(x) = J x - (φ_block(x) - 1) K`, with both scalar multiplications
realized by Lemma A.6. -/
private lemma spf_pos {N L K J : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hKN : K ≤ N ^ (L + 1)) (hJN : J ≤ N ^ (2 * L + 4)) {gb : ℝ → ℝ}
    (hgb : gb ∈ scalarFnnClass (8 * N) (66 * L) (2 * N : ℕ)) :
    (fun x ↦ J * x - K * (gb x - 1)) ∈ scalarFnnClass (16 * N) (72 * L + 1) (2 * N : ℕ) := by
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNB : (N : ℝ) ≤ (2 * N : ℕ) := by push_cast; linarith
  have hW : 2 ≤ 8 * N := by omega
  have hlJ := ceil_logb_le hN hJ hJN
  have hlK := ceil_logb_le hN hK hKN
  have hs : (fun x ↦ gb x - 1) ∈ scalarFnnClass (8 * N) (66 * L + 0 + 1) (2 * N : ℕ) :=
    scalar_comp hB hW hgb (scalar_le (by omega) le_rfl hB hW le_rfl scalar_sub_one)
  have hKs := scalar_comp hB hW hs (scalar_le (by omega) le_rfl hNB hW hN1
    (exists_fnnClass_amplification hN (A := (K : ℝ)) (by exact_mod_cast hK)))
  exact scalar_sub hB (by omega) hW
    (scalar_le (by omega) (by omega) hNB hW hN1
      (exists_fnnClass_amplification hN (A := (J : ℝ)) (by exact_mod_cast hJ)))
    (scalar_le le_rfl (by omega) le_rfl hW hB hKs)

/-! #### Step 2: block parameters -/

/-- A block parameter `v_m`, `m = 1, …, M`, interpolated at the integers `m` by Proposition 4.1
(width and depth parameters `2N, L`) and composed with `φ_block`. -/
private lemma spf_param {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hM : M ≤ (2 * N) ^ 2 * L) {gb : ℝ → ℝ}
    (hgb : gb ∈ scalarFnnClass (8 * N) (66 * L) (2 * N : ℕ)) (v : ℕ → ℝ) (hv : ∀ m, |v m| ≤ N) :
    ∃ g ∈ scalarFnnClass (8 * N) (99 * L + 1) (2 * N : ℕ), ∀ x m, 1 ≤ m → m ≤ M →
      gb x = m → g x = v m := by
  obtain ⟨gv, hgv⟩ := exists_isCPwLInterp (fun j ↦ (j : ℝ)) v M hM1 fun i _ _ ↦ by
    push_cast; linarith
  have h1 : N ≤ 2 * N * L := by nlinarith
  have h2 : 2 * N * L ≤ (2 * N * L) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (2 * N) ^ 2 * L ≤ (2 * N * L) ^ 3 := by
    have := Nat.le_mul_of_pos_right ((2 * N) ^ 2 * L) (by positivity : 0 < 2 * N * L ^ 2)
    exact this.trans (le_of_eq (by ring))
  have hP : (N : ℝ) ≤ (((2 * N * L) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
  have hMP : (M : ℝ) ≤ (((2 * N * L) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hM.trans h3
  have hP1 : (1 : ℝ) ≤ (((2 * N * L) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ N).trans (h1.trans h2)
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  refine ⟨fun x ↦ gv (gb x), ?_, fun x m hm1 hmM hx ↦ ?_⟩
  · have := scalar_comp hB (by omega) hgb (scalar_le (W' := 8 * N) (L' := 33 * L) (by omega) le_rfl
      le_rfl (by omega) hB (cpwl_mem3 (by omega) hL hM1 hM hgv (by simp) (by simpa using hMP)
        (fun i _ _ ↦ by simpa using hP1) fun i _ _ ↦ (hv i).trans hP))
    rwa [show 66 * L + 33 * L + 1 = 99 * L + 1 by ring] at this
  · change gv (gb x) = v m
    rw [hx]; exact cpwl_knot hgv hm1 hmM

private lemma spf_size (Ad h N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    max (max ((h + 1 + 1) * (16 * N)) (Ad * N)) (2 * (h + 1 + 1)) ≤
      (Ad + 16 * (h + 2) + 101) * N ∧ 100 * L + Ad * L + 1 ≤ (Ad + 16 * (h + 2) + 101) * L ∧
    2 * 1 ≤ (Ad + 16 * (h + 2) + 101) * N ∧ 2 * N ≤ (Ad + 16 * (h + 2) + 101) * N ∧
    Ad * N ≤ (Ad + 16 * (h + 2) + 101) * N := by
  refine ⟨max_le (max_le ?_ ?_) ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Proposition 4.3 (smooth point fitting). With `H = 2^{h+2}` and `ζ = 2H + 2`, let
`λ ∈ (0, 1)`, `N ≥ ζ`, `q ≤ ⌊log_ζ N⌋`, and `J ≤ 3N²L²q`. If `|Δ^r yᵢ| ≤ 1` for
`r ≤ h - 1` and `|Δ^h yᵢ| ≤ λ`, there is `φ ∈ 𝓕̃_{1,1}(N, L, N)` (constant depending only on
`h`) with `|φ(i/J) - yᵢ| ≤ λ` for `i = 1, …, J`. -/
theorem smoothPointFitting (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : ℕ, 0 < A ∧ ∀ (lam : ℝ) (N L q J : ℕ), 0 < lam → lam < 1 → 1 ≤ N → 1 ≤ L → 1 ≤ q →
      q ≤ Nat.log (2 * 2 ^ (h + 2) + 2) N → 2 * 2 ^ (h + 2) + 2 ≤ N →
      J ≤ 3 * N ^ 2 * L ^ 2 * q → ∀ y : ℕ → ℝ,
      (∀ r, r ≤ h - 1 → ∀ i, 1 ≤ i → i + r ≤ J → |fwdDiffIter r y i| ≤ 1) →
      (∀ i, 1 ≤ i → i + h ≤ J → |fwdDiffIter h y i| ≤ lam) →
      ∃ g ∈ scalarFnnClass (A * N) (A * L) ((A * N : ℕ) : ℝ),
        ∀ i, 1 ≤ i → i ≤ J → |g ((i : ℝ) / J) - y i| ≤ lam := by
  obtain ⟨Ad, hAd0, hAd⟩ := blockEvaluator h hh
  refine ⟨Ad + 16 * (h + 2) + 101, by omega, ?_⟩
  intro lam N L q J hl0 hl1 hN hL hq hqlog hζN hJ y hdiff hdiffh
  obtain ⟨φ, hφ, hφspec⟩ := hAd lam N L q hl0 hl1 hN hL hq hqlog hζN
  have hN2 : 2 ≤ N := by have := Nat.one_le_two_pow (n := h + 2); omega
  have hqN : q ≤ N := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 2 ^ q ≤ (2 * 2 ^ (h + 2) + 2) ^ q := Nat.pow_le_pow_left (by omega) q
    have h3 := Nat.pow_le_of_le_log (by omega : N ≠ 0) hqlog
    omega
  -- Step 1: block decomposition `i = (m - 1) K + k`, `K = L q`
  obtain ⟨K, hKdef⟩ : ∃ K, K = L * q := ⟨_, rfl⟩
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by rw [hKdef]; positivity)
  obtain ⟨J', hJ'⟩ : ∃ J', J' = max J 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = (J' + K - 1) / K := ⟨_, rfl⟩
  have hMK1 : M * K ≤ J' + K - 1 := hMdef ▸ Nat.div_mul_le_self _ _
  have hJ'1 : 1 ≤ J' := hJ' ▸ le_max_right _ _
  have hMK2 : J' ≤ M * K := by
    have h1 := Nat.div_add_mod (J' + K - 1) K
    rw [← hMdef] at h1
    have h2 := Nat.mod_lt (J' + K - 1) (by omega : K > 0)
    have h3 : K * M = M * K := Nat.mul_comm _ _
    omega
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at hMK2; omega
    · exact h0
  have hJ3 : J' ≤ 3 * N ^ 2 * L * K := by
    have : 0 < 3 * N ^ 2 * L ^ 2 * q := by positivity
    rw [hJ', hKdef]
    refine max_le (hJ.trans (le_of_eq (by ring))) (le_trans this (le_of_eq (by ring)))
  have hM3 : M ≤ 3 * N ^ 2 * L := by
    by_contra hc
    have : (3 * N ^ 2 * L + 1) * K ≤ M * K := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at this; omega
  obtain ⟨U, Θ, hU, hΘ, hUΘ⟩ := spf_blocks h hl0 hl1 hKdef hK hJ' hMK1 hφspec y hdiff hdiffh
  -- size bounds for Proposition 4.1 and Lemma A.6
  have hKN : K ≤ L * N := hKdef ▸ Nat.mul_le_mul_left _ hqN
  have hLN : L ≤ N ^ L := (Nat.lt_pow_self (by omega)).le
  have hKN' : K ≤ N ^ (L + 1) := hKN.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ hLN)
  have hJN : J' ≤ N ^ (2 * L + 4) := by
    rw [hJ']; refine max_le ?_ (Nat.one_le_pow _ _ (by omega))
    calc J ≤ 3 * N ^ 2 * L ^ 2 * q := hJ
      _ ≤ N * N ^ 2 * (N ^ L) ^ 2 * N := by
        have hN3 : 3 ≤ N := by have := Nat.one_le_two_pow (n := h + 2); omega
        gcongr
      _ = N ^ (2 * L + 4) := by ring
  have hJ3' : J' ≤ 3 * (N ^ 3 * L ^ 2) := hJ3.trans (by
    have := Nat.mul_le_mul_left (3 * N ^ 2 * L) hKN
    nlinarith)
  have hP : N ^ 3 * L ^ 2 ≤ N ^ 3 * L ^ 3 ∧ L * N ≤ N ^ 3 * L ^ 3 :=
    ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by norm_num)), by
      rw [Nat.mul_comm (N ^ 3)]
      exact Nat.mul_le_mul (Nat.le_self_pow (by norm_num) L) (Nat.le_self_pow (by norm_num) N)⟩
  have h64 : (2 * N * (2 * L)) ^ 3 = 64 * (N ^ 3 * L ^ 3) := by ring
  obtain ⟨gb, hgb, hgbv⟩ := spf_block hN2 hL hK hJ'1 hM1 (by nlinarith) (by omega) (by omega)
  have hpos := spf_pos hN2 hL hK hJ'1 hKN' hJN hgb
  -- Step 2: block parameters `φ_{u,r} ∘ φ_block` and `φ_θ ∘ φ_block`
  have hHN : ((2 ^ (h + 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ^ (h + 2) ≤ N)
  choose gU hgU hgUv using fun r : Fin h ↦ spf_param hN2 hL hM1 (by nlinarith) hgb
    (fun m ↦ U m r) fun m ↦ (hU m r).trans hHN
  obtain ⟨gΘ, hgΘ, hgΘv⟩ := spf_param hN2 hL hM1 (by nlinarith) hgb Θ fun m ↦ by
    rw [abs_of_nonneg (hΘ m).1]; exact (hΘ m).2.trans (by exact_mod_cast (by omega : 1 ≤ N))
  -- assembly with the block evaluator
  let G : Fin (h + 2) → ℝ → ℝ :=
    Fin.cons (fun x ↦ J' * x - K * (gb x - 1)) (Fin.snoc gU gΘ : Fin (h + 1) → ℝ → ℝ)
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hG : ∀ idx, G idx ∈ scalarFnnClass (16 * N) (100 * L) (2 * N : ℕ) := by
    intro idx
    refine Fin.cases ?_ (fun idx ↦ Fin.lastCases ?_ (fun r ↦ ?_) idx) idx
    · simpa [G] using scalar_le le_rfl (by omega) le_rfl (by omega) hB hpos
    · simpa [G] using scalar_le (by omega) (by omega) le_rfl (by omega) hB hgΘ
    · simpa [G] using scalar_le (by omega) (by omega) le_rfl (by omega) hB (hgU r)
  choose ψ hψ hψe using hG
  have hBd : (1 : ℝ) ≤ ((Ad * N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by positivity) : 1 ≤ Ad * N)
  have hc := fnnClass_comp hB hBd (parallel_mem_fnnClass hB (h + 1) ψ hψ) hφ
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := spf_size Ad h N L (by omega) hL
  refine ⟨fun x ↦ (φ ∘ fun x i ↦ ψ i x 0) (fun _ ↦ x) 0, ⟨_, fnnClass_le hs1 hs2
    (max_le (by exact_mod_cast hs4) (by exact_mod_cast hs5)) hs3 (hB.trans (le_max_left _ _))
      hc, fun x ↦ rfl⟩, ?_⟩
  -- evaluation at the sample points
  intro i hi1 hiJ
  have hJJ : J' = J := by rw [hJ']; exact max_eq_left (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = (i - 1) / K + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (i - 1) % K + 1 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod' (i - 1) K
  have hik : i = (m - 1) * K + k := by
    rw [hm, hk, Nat.add_sub_cancel]; omega
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.le_add_left _ _
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.le_add_left _ _
  have hkK : k ≤ K := by have := Nat.mod_lt (i - 1) (by omega : K > 0); omega
  have hmM : m ≤ M := by
    by_contra hc
    have : M * K ≤ (m - 1) * K := Nat.mul_le_mul_right _ (by omega)
    have hmK : (m - 1) * K + 1 ≤ i := by omega
    generalize (m - 1) * K = P at *
    omega
  have hkJ : k ≤ min K (J - (m - 1) * K) := by omega
  have hb : gb ((i : ℝ) / J) = m := by
    rw [← hJJ, hik]; exact hgbv m k hm1 hmM hk1 hkK
  have hv : (fun idx ↦ ψ idx (fun _ ↦ (i : ℝ) / J) 0) =
      Fin.cons (k : ℝ) (Fin.snoc (U m) (Θ m) : Fin (h + 1) → ℝ) := by
    funext idx
    rw [hψe]
    refine Fin.cases ?_ (fun idx ↦ Fin.lastCases ?_ (fun r ↦ ?_) idx) idx
    · simp only [G, Fin.cons_zero, hb, hJJ]
      have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
      have hi : (i : ℝ) = ((m : ℝ) - 1) * K + k := by
        rw [hik]; push_cast [Nat.cast_sub hm1]; ring
      rw [mul_div_cancel₀ _ hJ0, hi]; ring
    · simp only [G, Fin.cons_succ, Fin.snoc_last]
      exact hgΘv _ m hm1 hmM hb
    · simp only [G, Fin.cons_succ, Fin.snoc_castSucc]
      exact hgUv r _ m hm1 hmM hb
  simp only [Function.comp_apply]
  rw [hv, hUΘ m (by omega) hm1 hmM k hk1 hkJ, ← hik, abs_sub_comm]
  exact abs_sub_floor_le hl0 _

end Papers.arxiv_2610_22693
