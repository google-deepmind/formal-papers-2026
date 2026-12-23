module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Papers.arxiv_2612_02492.Krylov
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A weighted Cayley–Hamilton escape lemma

This module is an auxiliary linear-algebra step for the full-cycle case of Theorem 1 of
`arXiv:2612.02492v1`, which the paper takes from Dubuc's theorem on circular automata. It is
not a numbered result of the paper.

Let letters `c` act by matrices `M c` on `ℚ^ι` (with `d = |ι|`), let `a` be a distinguished
letter whose characteristic polynomial has all coefficients equal to `1`, and let `F` be a
function on words whose first differences are realized linearly:
`F (b :: u) - F u = x b ⬝ (M_u y)`, where `M_u` is the product of the matrices of the letters
of `u`. If prepending `a` never changes `F` and `F` is not constant, then some word of length
at most `d + 1` strictly increases `F` (`exists_escape`).

The proof weights the letters other than `a` by `X` in the pencil `P = ∑_c X^{[c ≠ a]} M_c`
over `ℚ[X]`, applies the Cayley–Hamilton theorem to `P`, and extracts coefficients by induction
on the weight; a Krylov argument (`exists_short_act`) handles words longer than `d`.
-/

public section

namespace Papers.arxiv_2612_02492

open Polynomial Matrix

variable {K ι : Type*}

/-- The weight of a letter: `0` for the distinguished letter `a`, `1` otherwise. -/
private def price [DecidableEq K] (a c : K) : ℕ := if c = a then 0 else 1

/-- The number of letters of `w` different from `a`. -/
private def weight [DecidableEq K] (a : K) (w : List K) : ℕ := (w.map (price a)).sum

private theorem weight_cons [DecidableEq K] (a c : K) (w : List K) :
    weight a (c :: w) = price a c + weight a w := by
  rw [weight, weight, List.map_cons, List.sum_cons]

private theorem ofFn_cons' {j : ℕ} (c : K) (w : Fin j → K) :
    List.ofFn (Fin.cons c w : Fin (j + 1) → K) = c :: List.ofFn w := by
  simp [List.ofFn_succ]

/-- The weighted pencil `∑_c X^{[c ≠ a]} M_c` over `ℚ[X]`. -/
private noncomputable def pencil [Fintype K] [DecidableEq K] (M : K → Matrix ι ι ℚ) (a : K) :
    Matrix ι ι ℚ[X] :=
  ∑ c, (X ^ price a c : ℚ[X]) • (M c).map C

private theorem pencil_mulVec [Fintype K] [DecidableEq K] [Fintype ι]
    (M : K → Matrix ι ι ℚ) (a : K) (z : ι → ℚ) :
    pencil M a *ᵥ (C ∘ z) = ∑ c, (X ^ price a c : ℚ[X]) • (C ∘ (M c *ᵥ z)) := by
  rw [pencil, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mulVec]
  congr 1
  funext i
  exact (RingHom.map_mulVec C (M c) z i).symm

/-- Expansion of the powers of the pencil applied to a constant vector. -/
private theorem pencil_pow_mulVec [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℚ) (a : K) (y : ι → ℚ) (j : ℕ) :
    pencil M a ^ j *ᵥ (C ∘ y) = ∑ w : Fin j → K,
      (X ^ weight a (List.ofFn w) : ℚ[X]) • (C ∘ (((List.ofFn w).map M).prod *ᵥ y)) := by
  induction j with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, Fintype.sum_unique, List.ofFn_zero, weight, List.map_nil,
      List.sum_nil, pow_zero, one_smul, List.map_nil, List.prod_nil, Matrix.one_mulVec]
  | succ j ih =>
    have hR : ∑ w : Fin (j + 1) → K, (X ^ weight a (List.ofFn w) : ℚ[X]) •
        (C ∘ (((List.ofFn w).map M).prod *ᵥ y)) = ∑ w : Fin j → K, ∑ c,
        (X ^ weight a (c :: List.ofFn w) : ℚ[X]) •
          (C ∘ (((c :: List.ofFn w).map M).prod *ᵥ y)) := by
      rw [← (Fin.consEquiv fun _ : Fin (j + 1) => K).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      simp only [Fin.consEquiv_apply, ofFn_cons']
    rw [hR, pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mulVec_smul, pencil_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, ← pow_add, weight_cons, add_comm, List.map_cons, List.prod_cons,
      ← Matrix.mulVec_mulVec]

private theorem coeff_dot_pencil_pow [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℚ) (a : K) (xb y : ι → ℚ)
    (j r : ℕ) : ((C ∘ xb) ⬝ᵥ (pencil M a ^ j *ᵥ (C ∘ y))).coeff r = ∑ w : Fin j → K,
      if r = weight a (List.ofFn w) then xb ⬝ᵥ (((List.ofFn w).map M).prod *ᵥ y) else 0 := by
  rw [pencil_pow_mulVec, dotProduct_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← RingHom.map_dotProduct, mul_comm, coeff_C_mul_X_pow]

/-- Only the constant term of `q` survives in `(q * z).coeff r` when the lower coefficients of
`z` vanish. -/
private theorem coeff_mul_of_lower (q z : ℚ[X]) (r : ℕ) (hz : ∀ t < r, z.coeff t = 0) :
    (q * z).coeff r = q.coeff 0 * z.coeff r := by
  rw [coeff_mul, Finset.sum_eq_single (0, r)]
  · rintro ⟨i, t⟩ hit hne
    have hit' : i + t = r := Finset.mem_antidiagonal.mp hit
    have ht : t < r := by
      by_contra hge
      have hi : i = 0 := by omega
      have htr : t = r := by omega
      exact hne (by rw [hi, htr])
    rw [hz t ht, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add r)) h

private theorem constantCoeff_pencil [Fintype K] [DecidableEq K] (M : K → Matrix ι ι ℚ) (a : K) :
    (pencil M a).map constantCoeff = M a := by
  ext i j
  rw [Matrix.map_apply, pencil, Matrix.sum_apply, map_sum, Finset.sum_eq_single a]
  · simp [price]
  · intro c _ hc
    simp [price, hc]
  · intro h
    exact absurd (Finset.mem_univ a) h

private theorem coeff_zero_charpoly_coeff [Fintype K] [DecidableEq K] [Fintype ι]
    [DecidableEq ι] (M : K → Matrix ι ι ℚ) (a : K) (j : ℕ) :
    ((pencil M a).charpoly.coeff j).coeff 0 = (M a).charpoly.coeff j := by
  rw [← constantCoeff_pencil M a, Matrix.charpoly_map, coeff_map, constantCoeff_apply]

/-- The Cayley–Hamilton relation for the pencil, read off at the coefficient of `X ^ r`. -/
private theorem pencil_relation [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℚ) (a : K) (xb y : ι → ℚ)
    (hchar : ∀ j ≤ Fintype.card ι, (M a).charpoly.coeff j = 1) (r : ℕ)
    (hlow : ∀ w : List K, w.length ≤ Fintype.card ι → weight a w < r →
      xb ⬝ᵥ ((w.map M).prod *ᵥ y) = 0) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1), ∑ w : Fin j → K,
      (if r = weight a (List.ofFn w) then xb ⬝ᵥ (((List.ofFn w).map M).prod *ᵥ y) else 0)
      = 0 := by
  set P := pencil M a
  have hCH : ∑ j ∈ Finset.range (Fintype.card ι + 1), P.charpoly.coeff j • P ^ j = 0 := by
    have h := Matrix.aeval_self_charpoly P
    rwa [aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim] at h
  have hdot : ∑ j ∈ Finset.range (Fintype.card ι + 1),
      P.charpoly.coeff j * ((C ∘ xb) ⬝ᵥ (P ^ j *ᵥ (C ∘ y))) = 0 := by
    have h := congrArg (fun N => (C ∘ xb) ⬝ᵥ (N *ᵥ (C ∘ y))) hCH
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Matrix.zero_mulVec, dotProduct_zero] using h
  have hcoeff := congrArg (fun q => q.coeff r) hdot
  rw [finsetSum_coeff, coeff_zero] at hcoeff
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hcoeff
  have hjd : j ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_mul_of_lower _ _ r ?_, coeff_dot_pencil_pow, coeff_zero_charpoly_coeff,
    hchar j hjd, one_mul]
  intro t ht
  rw [coeff_dot_pencil_pow]
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with htw
  · exact hlow _ (by rw [List.length_ofFn]; exact hjd) (htw ▸ ht)
  · rfl

/-- Prepending `a` keeps `F`, and prepending other letters to words of smaller weight keeps
`F`; hence `F` is unchanged on short words of weight at most `r`. -/
private theorem eq_nil_of_weight_le [DecidableEq K] (a : K) (F : List K → ℚ)
    (left : ∀ u, F (a :: u) = F u)
    (L r : ℕ) (ih : ∀ r' < r, ∀ b w, w.length ≤ L → weight a w = r' → F (b :: w) = F w) :
    ∀ w : List K, w.length ≤ L → weight a w ≤ r → F w = F [] := by
  intro w
  induction w with
  | nil => exact fun _ _ => rfl
  | cons c w ihw =>
    intro hlen hwt
    rw [List.length_cons] at hlen
    rw [weight_cons] at hwt
    have hw : F w = F [] := ihw (by omega) (by omega)
    by_cases hc : c = a
    · rw [hc, left, hw]
    · have hp : price a c = 1 := by simp [price, hc]
      rw [ih (weight a w) (by omega) c w (by omega) rfl, hw]

/-- If no word of length at most `d + 1` increases `F`, then prepending any letter to a word
of length at most `d` keeps `F`. -/
private theorem flat [Finite K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℚ) (a : K) (x : K → ι → ℚ) (y : ι → ℚ)
    (F : List K → ℚ) (realize : ∀ b u, x b ⬝ᵥ ((u.map M).prod *ᵥ y) = F (b :: u) - F u)
    (left : ∀ u, F (a :: u) = F u) (hchar : ∀ j ≤ Fintype.card ι, (M a).charpoly.coeff j = 1)
    (hfail : ∀ w : List K, w.length ≤ Fintype.card ι + 1 → F w ≤ F []) (r : ℕ) :
    ∀ b w, w.length ≤ Fintype.card ι → weight a w = r → F (b :: w) = F w := by
  let _ : Fintype K := Fintype.ofFinite K
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro b w hlen hwt
  have hobs := eq_nil_of_weight_le a F left _ r ih
  have hnonpos : ∀ j ∈ Finset.range (Fintype.card ι + 1), ∀ v : Fin j → K,
      (if r = weight a (List.ofFn v) then x b ⬝ᵥ (((List.ofFn v).map M).prod *ᵥ y) else 0)
        ≤ 0 := by
    intro j hj v
    have hjd : j ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hv
    · rw [realize, hobs _ (by rw [List.length_ofFn]; exact hjd) hv.ge, sub_nonpos]
      exact hfail _ (by rw [List.length_cons, List.length_ofFn]; omega)
    · exact le_rfl
  have hrel := pencil_relation M a (x b) y hchar r fun v hv hvr => by
    rw [realize]
    exact sub_eq_zero.mpr (ih _ hvr b v hv rfl)
  have hmem : w.length ∈ Finset.range (Fintype.card ι + 1) := Finset.mem_range.mpr (by omega)
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun j hj =>
    Finset.sum_nonpos fun v _ => hnonpos j hj v).mp hrel w.length hmem
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => hnonpos _ hmem v).mp hzero
    w.get (Finset.mem_univ _)
  rw [List.ofFn_get, ite_eq_left hwt.symm, realize] at hterm
  exact sub_eq_zero.mp hterm

/-- The functional `z ↦ v ⬝ z`. -/
private def dotLin [Fintype ι] (v : ι → ℚ) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun z := v ⬝ᵥ z
  map_add' := dotProduct_add v
  map_smul' c z := dotProduct_smul c v z

private theorem dotLin_apply [Fintype ι] (v z : ι → ℚ) : dotLin v z = v ⬝ᵥ z := rfl

private theorem act_mulVecLin [Fintype ι] [DecidableEq ι] (M : K → Matrix ι ι ℚ) (u : List K)
    (y : ι → ℚ) :
    act (fun c => (M c).mulVecLin) u y = (u.map M).prod *ᵥ y := by
  induction u with
  | nil => rw [act_nil, List.map_nil, List.prod_nil, Matrix.one_mulVec]
  | cons c u ih =>
    rw [act_cons, ih, Matrix.mulVecLin_apply, List.map_cons, List.prod_cons,
      Matrix.mulVec_mulVec]

private theorem eq_nil_of_cons {F : List K → ℚ} (h : ∀ b u, F (b :: u) = F u) :
    ∀ w, F w = F [] := by
  intro w
  induction w with
  | nil => rfl
  | cons b w ih => rw [h, ih]

/-- **Escape lemma.** Let letters act by matrices `M c` on `ℚ^ι`, where the distinguished
letter `a` has characteristic polynomial `1 + X + ⋯ + X^d` (`d = |ι|`), and let `F` be a
function on words with `F (b :: u) - F u = x b ⬝ (M_u y)` and `F (a :: u) = F u`. If `F` is
not constant, some word of length at most `d + 1` strictly increases `F`. -/
theorem exists_escape [Finite K] [Fintype ι] [DecidableEq ι] (M : K → Matrix ι ι ℚ) (a : K)
    (x : K → ι → ℚ) (y : ι → ℚ)
    (F : List K → ℚ) (realize : ∀ b u, x b ⬝ᵥ ((u.map M).prod *ᵥ y) = F (b :: u) - F u)
    (left : ∀ u, F (a :: u) = F u)
    (hchar : ∀ j ≤ Fintype.card ι, (M a).charpoly.coeff j = 1)
    (escape : ∃ w, F w ≠ F []) :
    ∃ w : List K, w.length ≤ Fintype.card ι + 1 ∧ F [] < F w := by
  classical
  by_contra hcon
  push Not at hcon
  have hall : ∀ b u, F (b :: u) = F u := by
    intro b u
    by_contra hne
    obtain ⟨y', hy', v, hv, hvne⟩ := exists_short_act (fun c => (M c).mulVecLin) {y}
      (dotLin (x b)) ⟨y, rfl, u, by
        rw [dotLin_apply, act_mulVecLin, realize]
        exact sub_ne_zero.mpr hne⟩
    rw [Module.finrank_fintype_fun_eq_card] at hv
    rw [Set.mem_singleton_iff.mp hy', dotLin_apply, act_mulVecLin, realize] at hvne
    exact hvne (sub_eq_zero.mpr
      (flat M a x y F realize left hchar hcon (weight a v) b v (by omega) rfl))
  obtain ⟨w, hw⟩ := escape
  exact hw (eq_nil_of_cons hall w)

end Papers.arxiv_2612_02492
