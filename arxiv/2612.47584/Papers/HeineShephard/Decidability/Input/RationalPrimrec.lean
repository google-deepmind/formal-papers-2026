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

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Papers.HeineShephard.Decidability.Input.RationalCode

namespace Papers.HeineShephard

/- A separated rational fractional encoding of arbitrary binary words. -/

@[expose] public section FractionalWords

namespace MixedVolume.FractionalWords

/-- Binary letters represented by the nonzero rational digits one and two. -/
def digit : Bool → ℚ
  | false => 1
  | true => 2

/-- Base-four fractional digits one and two. Their separation prevents the
trailing-digit ambiguity that an unrestricted positional code would have. -/
def value : List Bool → ℚ
  | [] => 0
  | b :: w => (digit b + value w) / 4

/-- Contraction by one quarter for each letter of a word. -/
def scale (w : List Bool) : ℚ := (1 / 4) ^ w.length

@[simp] theorem value_nil : value [] = 0 := rfl
@[simp] theorem value_cons (b : Bool) (w : List Bool) :
    value (b :: w) = (digit b + value w) / 4 := rfl
@[simp] theorem scale_nil : scale [] = 1 := by simp [scale]
@[simp] theorem scale_cons (b : Bool) (w : List Bool) :
    scale (b :: w) = scale w / 4 := by simp [scale, pow_succ, div_eq_mul_inv]

theorem scale_pos (w : List Bool) : 0 < scale w := by unfold scale; positivity
theorem scale_le_one (w : List Bool) : scale w ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem value_bounds (w : List Bool) : 0 ≤ value w ∧ value w ≤ 2 / 3 := by
  induction w with
  | nil => norm_num
  | cons b w ih =>
    cases b <;> simp only [value_cons, digit] <;> constructor <;> linarith [ih.1, ih.2]

theorem value_cons_lower (b : Bool) (w : List Bool) : 1 / 4 ≤ value (b :: w) := by
  cases b <;> simp only [value_cons, digit] <;> linarith [(value_bounds w).1]

theorem scale_append (u v : List Bool) : scale (u ++ v) = scale u * scale v := by
  simp [scale, pow_add]

theorem value_append (u v : List Bool) :
    value (u ++ v) = value u + scale u * value v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.cons_append, value_cons, scale_cons, ih]
    ring

/-- A uniform, asymmetric separation bound valid for all finite words,
including words of unequal length and the empty word. -/
theorem separated {u v : List Bool} (huv : u ≠ v) :
    scale u / 4 ≤ |value u - value v| := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim (huv rfl)
    | cons b v =>
      simp only [scale_nil, value_nil, zero_sub, abs_neg]
      rw [abs_of_nonneg (value_bounds _).1]
      exact value_cons_lower b v
  | cons b u ih =>
    cases v with
    | nil =>
      simp only [value_nil, sub_zero, abs_of_nonneg (value_bounds _).1]
      have hs := scale_le_one (b :: u)
      have hv := value_cons_lower b u
      linarith
    | cons c v =>
      by_cases hbc : b = c
      · subst c
        have huv' : u ≠ v := by intro h; exact huv (congrArg (List.cons b) h)
        have h := ih huv'
        have he : value (b :: u) - value (b :: v) = (value u - value v) / 4 := by
          rw [value_cons, value_cons]
          ring
        rw [scale_cons, he, abs_div]
        rw [abs_of_pos (by norm_num : (0 : ℚ) < 4)]
        linarith
      · have hu := value_bounds u
        have hv := value_bounds v
        have hs := scale_le_one u
        have ha := le_abs_self (value (b :: u) - value (c :: v))
        have hb := neg_le_abs (value (b :: u) - value (c :: v))
        cases b <;> cases c <;> try contradiction
        all_goals simp only [value_cons, digit] at ha hb ⊢
        all_goals rw [scale_cons]
        all_goals linarith [hu.1, hu.2, hv.1, hv.2]

theorem value_injective : Function.Injective value := by
  intro u v h
  by_contra hne
  have hs := separated hne
  rw [h, sub_self, abs_zero] at hs
  exact (not_le_of_gt (div_pos (scale_pos u) (by norm_num))) hs

/-- The six-dimensional matrix representation will compute this exact score. -/
def score (u v : List Bool) : ℚ :=
  -(value u - value v) ^ 2 + scale u ^ 2 / 32

theorem score_pos_of_eq {u v : List Bool} (h : u = v) : 0 < score u v := by
  subst v
  simp only [score, sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_add]
  exact div_pos (sq_pos_of_pos (scale_pos u)) (by norm_num)

theorem score_neg_of_ne {u v : List Bool} (h : u ≠ v) : score u v < 0 := by
  have hg := separated h
  have hp := scale_pos u
  have hm := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ |value u - value v| +
    scale u / 4 by positivity)
  have he : (|value u - value v| - scale u / 4) *
      (|value u - value v| + scale u / 4) =
      |value u - value v| ^ 2 - (scale u / 4) ^ 2 := by ring
  rw [he] at hm
  rw [sq_abs] at hm
  unfold score
  nlinarith [sq_pos_of_pos hp]

theorem score_pos_iff (u v : List Bool) : 0 < score u v ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    exact (not_lt_of_ge (score_neg_of_ne hne).le) h
  · exact score_pos_of_eq

theorem score_nonneg_iff (u v : List Bool) : 0 ≤ score u v ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    exact (not_lt_of_ge h) (score_neg_of_ne hne)
  · intro h
    exact (score_pos_of_eq h).le

end MixedVolume.FractionalWords

end FractionalWords

/- Exact effective rational arithmetic, including unbounded word encodings. -/

@[expose] public section RationalPrimrec
open Matrix
open scoped BigOperators

namespace MixedVolume

/-- A rational-valued function has a primitive-recursive exact rational output
code. This is a property of its actual value, not a restriction on input sizes. -/
def RationalPrimrec {α : Type*} [Primcodable α] (f : α → ℚ) : Prop :=
  ∃ c : α → RationalCode.Code, Primrec c ∧ ∀ x, RationalCode.eval (c x) = f x

namespace RationalPrimrec

open RationalCode
variable {α β : Type*} [Primcodable α] [Primcodable β] {f g : α → ℚ}

theorem const (q : ℚ) : RationalPrimrec (fun _ : α => q) := by
  obtain ⟨c, hc⟩ := eval_surjective q
  exact ⟨fun _ => c, Primrec.const c, fun _ => hc⟩

theorem eval : RationalPrimrec RationalCode.eval := ⟨id, Primrec.id, fun _ => rfl⟩

theorem of_eq (hf : RationalPrimrec f) (h : ∀ x, f x = g x) : RationalPrimrec g := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨c, hc, fun x => (he x).trans (h x)⟩

theorem comp (hf : RationalPrimrec f) {h : β → α} (hh : Primrec h) :
    RationalPrimrec (fun x => f (h x)) := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨c ∘ h, hc.comp hh, fun x => he (h x)⟩

theorem neg (hf : RationalPrimrec f) : RationalPrimrec (fun x => -f x) := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨fun x => RationalCode.neg (c x), neg_primrec.comp hc, by intro x; simp [he]⟩

theorem inv (hf : RationalPrimrec f) : RationalPrimrec (fun x => (f x)⁻¹) := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨fun x => RationalCode.inv (c x), inv_primrec.comp hc, by intro x; simp [he]⟩

theorem abs (hf : RationalPrimrec f) : RationalPrimrec (fun x => |f x|) := by
  obtain ⟨c, hc, he⟩ := hf
  exact ⟨fun x => RationalCode.abs (c x), abs_primrec.comp hc, by intro x; simp [he]⟩

theorem add (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    RationalPrimrec (fun x => f x + g x) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, hdv⟩ := hg
  exact ⟨fun x => RationalCode.add (c x) (d x), add_primrec.comp hc hd,
    by intro x; simp [he, hdv]⟩

theorem mul (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    RationalPrimrec (fun x => f x * g x) := by
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨d, hd, hdv⟩ := hg
  exact ⟨fun x => RationalCode.mul (c x) (d x), mul_primrec.comp hc hd,
    by intro x; simp [he, hdv]⟩

theorem sub (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    RationalPrimrec (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    RationalPrimrec (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem pow (hf : RationalPrimrec f) (n : ℕ) :
    RationalPrimrec (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (α := α) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem nat_cast {f : α → ℕ} (hf : Primrec f) :
    RationalPrimrec (fun x => (f x : ℚ)) :=
  ⟨fun x => RationalCode.nat (f x), nat_primrec.comp hf, fun x => eval_nat (f x)⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → α → ℚ}
    (hf : ∀ i ∈ s, RationalPrimrec (f i)) :
    RationalPrimrec (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) 0)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → α → ℚ}
    (hf : ∀ i ∈ s, RationalPrimrec (f i)) :
    RationalPrimrec (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) 1)
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (hf i (Finset.mem_insert_self i s)).mul
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem finite_sum {ι : Type*} [Fintype ι] {f : ι → α → ℚ}
    (hf : ∀ i, RationalPrimrec (f i)) :
    RationalPrimrec (fun x => ∑ i, f i x) := sum Finset.univ (fun i _ => hf i)

theorem finite_prod {ι : Type*} [Fintype ι] {f : ι → α → ℚ}
    (hf : ∀ i, RationalPrimrec (f i)) :
    RationalPrimrec (fun x => ∏ i, f i x) := prod Finset.univ (fun i _ => hf i)

theorem matrix_mul {ι κ ν : Type*} [Fintype κ]
    {M : α → Matrix ι κ ℚ} {N : α → Matrix κ ν ℚ}
    (hM : ∀ i k, RationalPrimrec (fun x => M x i k))
    (hN : ∀ k j, RationalPrimrec (fun x => N x k j)) (i : ι) (j : ν) :
    RationalPrimrec (fun x => (M x * N x) i j) := by
  exact finite_sum (fun k => (hM i k).mul (hN k j))

theorem vecMul {ι κ : Type*} [Fintype ι]
    {p : α → ι → ℚ} {M : α → Matrix ι κ ℚ}
    (hp : ∀ i, RationalPrimrec (fun x => p x i))
    (hM : ∀ i j, RationalPrimrec (fun x => M x i j)) (j : κ) :
    RationalPrimrec (fun x => (p x ᵥ* M x) j) := by
  exact finite_sum (fun i => (hp i).mul (hM i j))

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : α → Matrix ι ι ℚ} (hM : ∀ i j, RationalPrimrec (fun x => M x i j)) :
    RationalPrimrec (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  exact finite_sum (fun σ => (const _).mul (finite_prod (fun i => hM (σ i) i)))

/-- All finite rational output arrays can be emitted jointly. -/
theorem finite_output {n : ℕ} {f : α → Fin n → ℚ}
    (hf : ∀ i, RationalPrimrec (fun x => f x i)) :
    ∃ c : α → Fin n → Code, Primrec c ∧ ∀ x i, RationalCode.eval (c x i) = f x i := by
  classical
  choose c hc he using hf
  exact ⟨fun x i => c i x, Machines.Primrec.fin_function hc, fun x i => he i x⟩

private def digitCode : Bool → Code
  | false => nat 1
  | true => nat 2

private def valueCode (w : List Bool) : Code :=
  w.foldr (fun b c => RationalCode.div (RationalCode.add (digitCode b) c) (nat 4)) (nat 0)

private theorem valueCode_primrec : Primrec valueCode := by
  unfold valueCode
  apply Primrec.list_foldr (h := fun (_ : List Bool) (p : Bool × Code) =>
    RationalCode.div (RationalCode.add (digitCode p.1) p.2) (nat 4))
    Primrec.id (Primrec.const (nat 0))
  apply Primrec₂.mk
  exact div_primrec.comp
    (add_primrec.comp ((Primrec.dom_finite digitCode).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const (nat 4))

private theorem valueCode_eval (w : List Bool) :
    RationalCode.eval (valueCode w) = FractionalWords.value w := by
  induction w with
  | nil => simp [valueCode]
  | cons b w ih =>
    change RationalCode.eval (RationalCode.div
      (RationalCode.add (digitCode b) (valueCode w)) (nat 4)) = _
    simp only [eval_div, eval_add, eval_nat, ih, FractionalWords.value_cons]
    cases b <;> simp [digitCode, FractionalWords.digit]

theorem word_value : RationalPrimrec FractionalWords.value :=
  ⟨valueCode, valueCode_primrec, valueCode_eval⟩

private def scaleCode (w : List Bool) : Code :=
  w.foldr (fun _ c => RationalCode.div c (nat 4)) (nat 1)

private theorem scaleCode_primrec : Primrec scaleCode := by
  unfold scaleCode
  apply Primrec.list_foldr (h := fun (_ : List Bool) (p : Bool × Code) =>
    RationalCode.div p.2 (nat 4)) Primrec.id (Primrec.const (nat 1))
  apply Primrec₂.mk
  exact div_primrec.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (nat 4))

private theorem scaleCode_eval (w : List Bool) :
    RationalCode.eval (scaleCode w) = FractionalWords.scale w := by
  induction w with
  | nil => simp [scaleCode]
  | cons b w ih =>
    change RationalCode.eval (RationalCode.div (scaleCode w) (nat 4)) = _
    simp only [eval_div, eval_nat, ih, FractionalWords.scale_cons, Nat.cast_ofNat]

theorem word_scale : RationalPrimrec FractionalWords.scale :=
  ⟨scaleCode, scaleCode_primrec, scaleCode_eval⟩

end RationalPrimrec
end MixedVolume

end RationalPrimrec

end Papers.HeineShephard
