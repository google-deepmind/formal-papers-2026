/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "A Calculator for Twin-Prime Bounds". Copyright (c) 2026 Brian Mingus.
DOI 10.83249/0a6k-8r10, https://zenodo.org/records/25637759
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The source is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: Selected results were formalized in Lean 4 and reorganized into modules
under Papers.twin_prime_sieve_bounds. The companion proofs were adapted from
https://github.com/mingusb/twin-primes-palomar and https://github.com/mingusb/twin-primes.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Chain and Zero Sieve-Summary Minimization

Ordered-field elimination and sharp minimum for nested sieve summaries (`Calculator.Chain`).
-/

namespace Papers.twin_prime_sieve_bounds

@[expose] public section

/-!
# The sharp lower bound from nested sieve summaries

Each cutoff retains some shifted primes. The filters are nested along a finite
preorder. Given the summary constraints at each cutoff, how small could the
common twin count be? This is a relaxation over an ordered field. It says
what the summaries force even when the unknown counts need not be integers.
It does not supply asymptotic estimates for primes.
-/

namespace Calculator.Surface
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A lower bound h on the total, an upper bound d on triples, a ceiling
f on the far fraction, a score cap s and an optional second score cap w. -/
structure Input (K : Type) where
  /-- Lower bound on the total pool plus triples. -/
  h : K
  /-- Upper bound on the triple count. -/
  d : K
  /-- Ceiling on the far-factor fraction. -/
  f : K
  /-- Linear score cap linking primes, triples, and twins. -/
  s : K
  /-- Optional secondary score cap. -/
  w : Option K

variable (a b : Input K) (n t : K)

/-- Validity box for normalized sieve summary inputs. -/
def domain (a : Input K) : Prop :=
  0 ≤ a.h ∧ 0 ≤ a.d ∧ 0 ≤ a.f ∧ a.f ≤ 1 ∧ -1 ≤ a.s ∧ a.s ≤ 1

/-- P excludes three-factor partners, D counts precisely those.
N is common to both filters. The remaining P - T - N partners are the far ones. -/
def row (a : Input K) (t N P D : K) : Prop :=
  0 ≤ D ∧ D ≤ a.d ∧ a.h ≤ P + D ∧ t + N ≤ P ∧
  P - (t + N) ≤ a.f * P ∧ P - D - 2 * t ≤ a.s * (P + D) ∧
  (∀ w, a.w = some w → 3 * P - D - 12 * t ≤ w)

/-- Maximum permitted far-partner share `1 - a.f`. -/
def r (a : Input K) := 1 - a.f
/-- Score elimination inequality summarizing linear constraints on `(p, d)`. -/
def sums (a : Input K) (t p d : K) : Prop :=
  (1 - a.s) * p ≤ 2 * t + (1 + a.s) * d ∧ (∀ w, a.w = some w → 3 * p ≤ 12 * t + d + w)
variable {a b n t}

/-- Eliminated linear twin lower bound from the `s` score inequality. -/
def S (i : Input K) (p d : K) := ((1 - i.s) * p - (1 + i.s) * d) / 2
/-- Eliminated linear twin lower bound from the optional `w` inequality. -/
def W (i : Input K) (p d : K) :=
  match i.w with
  | none => 0
  | some w => (3 * p - d - w) / 12
/-- Lower bound forced on `t` even when `P` vanishes. -/
def W0 (i : Input K) (d : K) :=
  match i.w with
  | none => 0
  | some w => (-d - w) / 9

theorem share (ha : domain a) : 0 ≤ r a ∧ r a ≤ 1 :=
  ⟨sub_nonneg.mpr ha.2.2.2.1, sub_le_self _ ha.2.2.1⟩

theorem scores {p d P D N : K} (ha : domain a) (hp : p ≤ P) (hd : D ≤ d)
    (h : row a t N P D) : sums a t p d := by
  obtain ⟨_,_,_,_,_,s,w⟩ := h
  have m := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha.2.2.2.2.2)
  have k := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 1 + a.s by linarith only [ha.2.2.2.2.1])
  exact ⟨by linarith only [m,k,s],fun x hx => by linarith only [w x hx,hp,hd]⟩

theorem shortfall {p x : K} (ha : domain a) (xp : x ≤ p) (p0 : 0 ≤ p) :
    r a * x ≤ p :=
  (mul_le_mul_of_nonneg_left xp (share ha).1).trans (mul_le_of_le_one_left p0 (share ha).2)

end Calculator.Surface

/-! Exact elimination for any nonempty finite collection of ordered cutoffs.
An interval has common twins and common close products. Its pools and
triple counts can only shrink along the order. -/
namespace Calculator.Chain
open Surface Finset
noncomputable section

variable {ι K : Type} [Preorder ι] [Fintype ι] [Nonempty ι]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (a : ι → Input K)
open Classical in
/-- Monotone upper bound on triple counts along the cutoff preorder. -/
def cap (i : ι) :=
  (univ.filter (· ≤ i)).inf' ⟨i,by simp⟩ (fun j => (a j).d)
open Classical in
/-- Forced nonnegative lower bound on `P` along the cutoff preorder. -/
def floor (i : ι) :=
  max 0 ((univ.filter (i ≤ ·)).sup' ⟨i,by simp⟩ fun j => (a j).h - cap a j)
/-- Common twin-and-close contribution `r * floor` across cutoffs. -/
def shared := univ.sup' univ_nonempty (fun j => r (a j) * floor a j)
/-- Effective lower bound combining `floor` and `shared`. -/
def lower (i : ι) := max (floor a i) (shared a)

/-- Existence of antitone `(P, D)` and `N ≤ n` satisfying all `row` constraints. -/
def feasible (n t : K) := ∃ (N : K) (P D : ι → K), 0 ≤ N ∧ N ≤ n ∧
  Antitone P ∧ Antitone D ∧ ∀ i, row (a i) t N (P i) (D i)

/-- Closed-form eliminated feasibility condition. -/
def tests (n t : K) := shared a ≤ t + n ∧ ∀ i, sums (a i) t (lower a i) (cap a i)

omit [Nonempty ι] [Field K] [IsStrictOrderedRing K] in
theorem cap_le (i : ι) : cap a i ≤ (a i).d := by
  classical
  exact inf'_le _ (by simp : i ∈ univ.filter (· ≤ i))

omit [Nonempty ι] [Field K] [IsStrictOrderedRing K] in
theorem cp : Antitone (cap a) := by
  classical
  intro i j h
  apply le_inf'
  intro k hk
  exact inf'_le _ (by simp [(mem_filter.mp hk).2.trans h] : k ∈ univ.filter (· ≤ j))

omit [Nonempty ι] [IsStrictOrderedRing K] in
theorem fl : Antitone (floor a) := by
  classical
  intro i j h
  apply max_le (le_max_left _ _)
  apply sup'_le
  intro k hk
  refine (le_sup' (fun j => (a j).h - cap a j) ?_).trans (le_max_right _ _)
  simp [h.trans (mem_filter.mp hk).2]

omit [Nonempty ι] [IsStrictOrderedRing K] in
theorem needed (i : ι) : (a i).h - cap a i ≤ floor a i := by
  classical
  exact (le_sup' (fun j => (a j).h - cap a j) (by simp : i ∈ univ.filter (i ≤ ·))).trans
    (le_max_right _ _)

omit [IsStrictOrderedRing K] in
theorem carry (i : ι) : r (a i) * floor a i ≤ shared a :=
  le_sup' (fun j => r (a j) * floor a j) (mem_univ i)

variable {a} {n t : K}

theorem only_if (ha : ∀ i, domain (a i)) (ht : 0 ≤ t)
    (h : feasible a n t) : tests a n t := by
  classical
  obtain ⟨N,P,D,g,k,p,d,f⟩ := h
  have u (i : ι) : D i ≤ cap a i := by
    apply le_inf'
    intro j hj
    exact (d (mem_filter.mp hj).2).trans (f j).2.1
  have l (i : ι) : floor a i ≤ P i := by
    apply max_le ((add_nonneg ht g).trans (f i).2.2.2.1)
    apply sup'_le
    intro j hj
    apply le_trans _ (p (mem_filter.mp hj).2)
    linarith only [u j,(f j).2.2.1]
  have r0 : shared a ≤ t + N := by
    apply sup'_le
    intro i _
    apply (mul_le_mul_of_nonneg_left (l i) (share (ha i)).1).trans
    unfold r
    linarith only [(f i).2.2.2.2.1]
  exact ⟨r0.trans (by gcongr),fun i => scores (ha i)
    (max_le (l i) (r0.trans (f i).2.2.2.1)) (u i) (f i)⟩

theorem iff_tests (ha : ∀ i, domain (a i)) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    feasible a n t ↔ tests a n t ∧ ∀ i, W0 (a i) (cap a i) ≤ t := by
  classical
  constructor
  · intro h
    refine ⟨only_if ha ht h,?_⟩
    obtain ⟨N,P,D,g,_,_,d,rows⟩ := h
    intro i
    have c : D i ≤ cap a i := by
      apply le_inf'
      intro j hj
      exact (d (mem_filter.mp hj).2).trans (rows j).2.1
    unfold W0
    split
    · exact ht
    · next w e =>
        linarith only [c,g,(rows i).2.2.2.1,(rows i).2.2.2.2.2.2 w e]
  rintro ⟨⟨z,s⟩,u⟩
  let R := max t (shared a)
  have tr : t ≤ R := le_max_left _ _
  have kr : shared a ≤ R := le_max_right _ _
  have zr : R ≤ t + n := max_le (le_add_of_nonneg_right hn) z
  refine ⟨R - t, fun i => max t (lower a i), cap a, sub_nonneg.mpr tr,
    by linarith only [zr], ?_,cp a,?_⟩
  · exact fun i j h => max_le_max le_rfl (max_le_max (fl a h) le_rfl)
  intro i
  have d : 0 ≤ cap a i := by
    apply le_inf'
    exact fun j _ => (ha j).2.1
  have p : floor a i ≤ lower a i := le_max_left _ _
  have r : shared a ≤ lower a i := le_max_right _ _
  have g : Calculator.Surface.r (a i) * (max t (lower a i)) ≤ R := by
    rcases max_choice t (lower a i) with e|e
    · rw [e]
      exact shortfall (ha i) tr (ht.trans tr)
    rw [e]
    rcases max_choice (floor a i) (shared a) with w|w
    · unfold lower
      rw [w]
      exact (carry a i).trans kr
    unfold lower
    rw [w]
    exact shortfall (ha i) kr (ht.trans tr)
  have ma : t ≤ max t (lower a i) := le_max_left _ _
  have mb : lower a i ≤ max t (lower a i) := le_max_right _ _
  have rr : R ≤ max t (lower a i) := max_le ma (r.trans mb)
  dsimp only
  refine ⟨d,cap_le a i, by linarith only [needed a i,p,mb],by linarith only [rr],?_,?_,?_⟩
  · unfold Calculator.Surface.r at g
    linarith only [g]
  · rcases max_choice t (lower a i) with e|e <;> rw [e]
    · have h : 0 ≤ 1 + (a i).s := by linarith only [(ha i).2.2.2.2.1]
      linarith only [mul_nonneg h (add_nonneg ht d)]
    linarith only [(s i).1]
  intro w e
  rcases max_choice t (lower a i) with g|g <;> rw [g]
  · specialize u i
    rw [W0,e] at u
    linarith only [u]
  linarith only [(s i).2 w e]


/-- Per-cutoff twin lower bound combining `S`, `W`, and `W0`. -/
def localBound (a : ι → Input K) (i : ι) :=
  max (S (a i) (lower a i) (cap a i))
    (max (W (a i) (lower a i) (cap a i)) (W0 (a i) (cap a i)))

/-- Exact global minimum twin count forced across all cutoffs. -/
def minimum (a : ι → Input K) (n : K) :=
  max 0 (max (shared a - n) (univ.sup' univ_nonempty (localBound a)))

theorem local_iff (i : ι) (ht : 0 ≤ t) :
    localBound a i ≤ t ↔ sums (a i) t (lower a i) (cap a i) ∧ W0 (a i) (cap a i) ≤ t := by
  unfold localBound S sums W W0
  cases h : (a i).w with
  | none =>
    simp only [max_self, max_le_iff, ht, and_true, reduceCtorEq,
      IsEmpty.forall_iff, implies_true]
    constructor <;> intro e <;> linarith only [e]
  | some w =>
    simp only [max_le_iff,Option.some.injEq,forall_eq']
    constructor
    · rintro ⟨x,y,z⟩
      exact ⟨⟨by linarith only [x],by linarith only [y]⟩,z⟩
    rintro ⟨⟨x,y⟩,z⟩
    exact ⟨by linarith only [x],by linarith only [y],z⟩

theorem exact_minimum (ha : ∀ i, domain (a i)) (hn : 0 ≤ n) :
    0 ≤ t ∧ feasible a n t ↔ minimum a n ≤ t := by
  unfold minimum
  rw [max_le_iff,max_le_iff,sub_le_iff_le_add,Finset.sup'_le_iff]
  apply and_congr_right
  intro ht
  rw [iff_tests ha hn ht]
  simp only [tests,mem_univ,forall_true_left,local_iff _ ht,forall_and,and_assoc]

theorem attained (ha : ∀ i, domain (a i)) (hn : 0 ≤ n) :
    feasible a n (minimum a n) := ((exact_minimum ha hn).mpr le_rfl).2


/-- A strengthened row accepts a subset of the original count tables. -/
def tightens (x y : Input K) : Prop :=
  y.h ≤ x.h ∧ x.d ≤ y.d ∧ x.f ≤ y.f ∧ x.s ≤ y.s ∧
    ∀ w, y.w = some w → ∃ v, x.w = some v ∧ v ≤ w

theorem relax {x y : Input K} {N P D : K}
    (lt : tightens x y) (ht : 0 ≤ t) (g : 0 ≤ N) (h : row x t N P D) :
    row y t N P D := by
  obtain ⟨e,i,j,k,z⟩ := lt
  obtain ⟨d,u,v,p,f,s,w⟩ := h
  have pp := (add_nonneg ht g).trans p
  refine ⟨d,u.trans i,e.trans v,p,f.trans (mul_le_mul_of_nonneg_right j pp),
    s.trans (mul_le_mul_of_nonneg_right k (add_nonneg pp d)),?_⟩
  intro b hb
  obtain ⟨c,hc,l⟩ := z b hb
  exact (w c hc).trans l

theorem monotone {b : ι → Input K} {m : K}
    (ha : ∀ i, domain (a i)) (hb : ∀ i, domain (b i))
    (h : ∀ i, tightens (a i) (b i)) (hn : 0 ≤ n) (k : n ≤ m) :
    minimum b m ≤ minimum a n := by
  have e : 0 ≤ minimum a n := le_max_left _ _
  apply (exact_minimum hb (hn.trans k)).mp
  obtain ⟨N,P,D,g,l,p,d,w⟩ := attained ha hn
  exact ⟨e,N,P,D,g,l.trans k,p,d,fun i => relax (h i) e g (w i)⟩

theorem no_separator (ha : ∀ i, domain (a i)) (hn : 0 ≤ n)
    (h : ∀ i, (a i).f = 1 ∧ (a i).s = 1 ∧ (a i).w = none) :
    minimum a n = 0 := by
  obtain ⟨N,P,D,g,l,p,d,w⟩ := attained ha hn
  have e : 0 ≤ minimum a n := le_max_left _ _
  refine le_antisymm ((exact_minimum ha hn).mp ⟨le_rfl,N,P,D,g,l,p,d,?_⟩) e
  intro i
  obtain ⟨x,y,z,k,_,_,_⟩ := w i
  refine ⟨x,y,z,by linarith only [k,e],?_,?_,?_⟩
  · rw [(h i).1,one_mul]
    linarith only [g]
  · rw [(h i).2.1,one_mul]
    linarith only [x]
  · simp [(h i).2.2]


/-- Two distinct cutoffs, with pool bounds 7 and 5 and triple caps 2 and 1. -/
def twoCutoffs (q : ℚ) (w : Option ℚ) (i : Fin 2) : Input ℚ :=
  ⟨if i = 0 then 7 else 5, if i = 0 then 2 else 1, q, q, w⟩

/-- With the optional score cap tightened from 4 to 1, the first row forces a twin.
The two strictly decreasing count tables attain this bound simultaneously. -/
theorem chain_witness :
    let a := twoCutoffs (1 / 2) (some 1)
    let b := twoCutoffs (1 / 2) (some 4)
    (∀ i, domain (a i)) ∧ (∀ i, domain (b i)) ∧ (∀ i, tightens (a i) (b i)) ∧
      0 < minimum a 2 ∧ minimum a 2 = 1 ∧ feasible a 2 (minimum a 2) ∧
      (tests a 2 (minimum a 2) ∧ ∀ i, W0 (a i) (cap a i) ≤ minimum a 2) ∧
      minimum b 2 ≤ minimum a 2 := by
  intro a b
  have ha : ∀ i, domain (a i) := by
    intro i
    fin_cases i <;> norm_num [a, twoCutoffs, domain]
  have hb : ∀ i, domain (b i) := by
    intro i
    fin_cases i <;> norm_num [b, twoCutoffs, domain]
  have hab : ∀ i, tightens (a i) (b i) := by
    intro i
    norm_num [a, b, twoCutoffs, tightens]
  have hn : (0 : ℚ) ≤ 2 := by norm_num
  have hm := attained ha hn
  have lowerBound : 1 ≤ minimum a 2 := by
    obtain ⟨_, P, D, _, _, _, _, rows⟩ := hm
    obtain ⟨_, hd, hh, _, _, _, hw⟩ := rows 0
    change D 0 ≤ 2 at hd
    change 7 ≤ P 0 + D 0 at hh
    linarith only [hd, hh, hw 1 rfl]
  have one : feasible a 2 1 := by
    refine ⟨2, (fun i => if i = 0 then 5 else 4), (fun i => if i = 0 then 2 else 1),
      hn, le_rfl, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i
      fin_cases i <;> norm_num [a, twoCutoffs, row]
  have pos := zero_lt_one.trans_le lowerBound
  exact ⟨ha, hb, hab, pos, le_antisymm ((exact_minimum ha hn).mp ⟨zero_le_one, one⟩) lowerBound,
    hm, (iff_tests ha hn pos.le).mp hm, monotone ha hb hab hn le_rfl⟩

/-- Removing the separating scores leaves the same positive pool and triple bounds. -/
theorem no_separator_witness :
    let a := twoCutoffs 1 none
    (∀ i, domain (a i) ∧ 0 < (a i).h ∧ 0 < (a i).d) ∧ minimum a 2 = 0 := by
  intro a
  have h : ∀ i, domain (a i) ∧ 0 < (a i).h ∧ 0 < (a i).d := by
    intro i
    fin_cases i <;> norm_num [a, twoCutoffs, domain]
  exact ⟨h, no_separator (fun i => (h i).1) (by norm_num) (fun _ => ⟨rfl, rfl, rfl⟩)⟩

end
end Calculator.Chain

end

end Papers.twin_prime_sieve_bounds
