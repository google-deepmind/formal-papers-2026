/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.Jets

/-! # The scalar equations and the first nonzero side difference -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides

/-- For one directed edge U these are U·U, U·U' and U'·U'. -/
structure Row where
  /-- Squared length of the edge. -/
  s : Trace
  /-- Inner product of the edge with its velocity. -/
  h : Trace
  /-- Squared relative speed. -/
  v : Trace

/-- The three edges are B−A, C−B, A−C, in that order.
The signed entry is U·V'−U'·V for any two consecutive edges. -/
structure Shape where
  /-- Row for edge AB. -/
  a : Row
  /-- Row for edge BC. -/
  b : Row
  /-- Row for edge CA. -/
  c : Row
  /-- Alternating part of the two mixed products. -/
  d : Trace

/-- U·V and its derivative, for consecutive edges U,V,W with sum zero. -/
def mid (x y z : Row) (t : ℝ) := (1 / 2 : ℝ) * (z.s t - x.s t - y.s t)

/-- Time derivative of the inner product of the first two edges. -/
def changeMid (x y z : Row) (t : ℝ) := z.h t - x.h t - y.h t

/-- T is G times the total mass. i is G times the mass opposite edge U.
Then U'' = along U + across V, where the two coefficients are scalar. -/
def along (T i : ℝ) (x z : Row) (t : ℝ) :=
  (-T) * factor x.s t + i * (factor x.s t - factor z.s t)

/-- Coefficient of the next directed edge in the relative acceleration. -/
def across (i : ℝ) (y z : Row) (t : ℝ) :=
  i * (factor y.s t - factor z.s t)

/-- Product of the first edge with its acceleration. -/
def force (T i : ℝ) (x y z : Row) (t : ℝ) :=
  along T i x z t * x.s t + across i y z t * mid x y z t

/-- Part of the squared speed derivative determined by the three rows. -/
def work (T i : ℝ) (x y z : Row) (t : ℝ) :=
  2 * along T i x z t * x.h t + across i y z t * changeMid x y z t

/-- Derivative of the alternating product, expressed in the scalar data. -/
def twist (T i j : ℝ) (x y z : Row) (t : ℝ) :=
  (along T j y x t - along T i x z t) * mid x y z t +
    across j z x t * mid z x y t - across i y z t * y.s t

/-- Scalar equations (1) near a regular observation of the first edge. -/
structure Law (T i : ℝ) (d : Trace) (x y z : Row) : Prop where
  mass : 0 < i
  pos : 0 < x.s 0
  size : Rate x.s (fun t => 2 * x.h t)
  slope : Rate x.h (fun t => x.v t + force T i x y z t)
  speed : Rate x.v (fun t => work T i x y z t - across i y z t * d t)

/-- The three cyclic systems and the evolution of the alternating product. -/
structure Dynamics (T i j k : ℝ) (p : Shape) : Prop where
  first : Law T i p.d p.a p.b p.c
  second : Law T j p.d p.b p.c p.a
  third : Law T k p.d p.c p.a p.b
  last : Rate p.d (twist T i j p.a p.b p.c)

/-- All three entries of two edge rows agree through order n. -/
structure Close (n : ℕ) (x y : Row) : Prop where
  s : Same n x.s y.s
  h : Same n x.h y.h
  v : Same n x.v y.v

/-- Corresponding squared lengths in two motions agree through order n. -/
structure Three (n : ℕ) (p q : Shape) : Prop where
  a : Same n p.a.s q.a.s
  b : Same n p.b.s q.b.s
  c : Same n p.c.s q.c.s

/-- All nine scalar entries in two motions agree through order n. -/
structure Rows (n : ℕ) (p q : Shape) : Prop where
  a : Close n p.a q.a
  b : Close n p.b q.b
  c : Close n p.c q.c

variable {x y z u v w : Row} {p q : Shape} {d l : Trace}
  {T i j k r : ℝ} {m n : ℕ}

lemma Close.symm (h : Close n x y) : Close n y x :=
  ⟨h.s.symm, h.h.symm, h.v.symm⟩

lemma Close.trans (h : Close n x y) (k : Close n y z) : Close n x z :=
  ⟨h.s.trans k.s, h.h.trans k.h, h.v.trans k.v⟩

lemma Rows.sizes (h : Rows n p q) : Three n p q := ⟨h.a.s, h.b.s, h.c.s⟩

lemma Three.lower (h : Three n p q) (hm : m ≤ n) : Three m p q :=
  ⟨h.a.lower hm, h.b.lower hm, h.c.lower hm⟩

lemma middle (hx : Same n x.s u.s) (hy : Same n y.s v.s) (hz : Same n z.s w.s) :
    Same n (mid x y z) (mid u v w) :=
  ((hz.sub hx).sub hy).scale _

lemma almost (hx : Close n x u) (hy : Close n y v) (hz : Close n z w) :
    Same n (changeMid x y z) (changeMid u v w) :=
  (hz.h.sub hx.h).sub hy.h

lemma main_coeff (T i : ℝ) (hx : Same n x.s u.s) (hz : Same n z.s w.s)
    (px : 0 < x.s 0) (pz : 0 < z.s 0) :
    Same n (along T i x z) (along T i u w) :=
  ((hx.gravity px).scale _).add (((hx.gravity px).sub (hz.gravity pz)).scale _)

lemma cross_coeff (i : ℝ) (hy : Same n y.s v.s) (hz : Same n z.s w.s)
    (py : 0 < y.s 0) (pz : 0 < z.s 0) :
    Same n (across i y z) (across i v w) :=
  ((hy.gravity py).sub (hz.gravity pz)).scale _

lemma forces (hx : Same n x.s u.s) (hy : Same n y.s v.s) (hz : Same n z.s w.s)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w)) :
    Same n (force T i x y z) (force T r u v w) :=
  (ha.mul hx).add (hb.mul (middle hx hy hz))

lemma powers (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w)) :
    Same n (work T i x y z) (work T r u v w) :=
  ((ha.scale 2).mul hx.h).add (hb.mul (almost hx hy hz))

lemma advance (H : Law T i d x y z) (K : Law T r l u v w)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (ha : Same n (along T i x z) (along T r u w))
    (hb : Same n (across i y z) (across r v w))
    (hd : Same n (fun t => across i y z t * d t) (fun t => across r v w t * l t)) :
    Close (n + 1) x u :=
  ⟨(hx.h.scale 2).rise hx.s.value H.size K.size,
    (hx.v.add (forces hx.s hy.s hz.s ha hb)).rise hx.h.value H.slope K.slope,
    ((powers hx hy hz ha hb).sub hd).rise hx.v.value H.speed K.speed⟩

lemma step (H : Law T i d x y z) (K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (hd : Same n d l) : Close (n + 1) x u :=
  advance H K hx hy hz (main_coeff T i hx.s hz.s H.pos pz)
    (cross_coeff i hy.s hz.s py pz) ((cross_coeff i hy.s hz.s py pz).mul hd)

lemma signed_rate (P : Dynamics T i j k p) (h : Three n p q) :
    Same n (twist T i j p.a p.b p.c) (twist T i j q.a q.b q.c) := by
  have a := P.first.pos
  have b := P.second.pos
  have c := P.third.pos
  exact ((((main_coeff T j h.b h.a b a).sub (main_coeff T i h.a h.c a c)).mul
    (middle h.a h.b h.c)).add
    ((cross_coeff j h.c h.a c a).mul (middle h.c h.a h.b))).sub
    ((cross_coeff i h.b h.c b c).mul h.b)

theorem aligned (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (hd : p.d 0 = q.d 0) (n : ℕ) : Rows n p q ∧ Same n p.d q.d := by
  induction n with
  | zero => exact ⟨h, Same.zero hd⟩
  | succ n ih =>
    obtain ⟨hh, hk⟩ := ih
    exact ⟨⟨step P.first Q.first P.second.pos P.third.pos hh.a hh.b hh.c hk,
      step P.second Q.second P.third.pos P.first.pos hh.b hh.c hh.a hk,
      step P.third Q.third P.first.pos P.second.pos hh.c hh.a hh.b hk⟩,
      (signed_rate P hh.sizes).rise hd P.last Q.last⟩

/-! ## Equal rows -/

lemma Close.self (x : Row) : Close 0 x x :=
  ⟨Same.zero rfl, Same.zero rfl, Same.zero rfl⟩

theorem Dynamics.regular (P : Dynamics T i j k p) (n : ℕ) :
    Rows n p p ∧ Same n p.d p.d :=
  aligned P P ⟨.self _, .self _, .self _⟩ rfl n

lemma zero_cross (i : ℝ) (h : Same n y.s z.s) (py : 0 < y.s 0) :
    Same n (across i y z) (fun _ => 0) := by
  have hh := h.gravity py
  apply ((hh.sub hh.right.same).scale i).congr EventuallyEq.rfl
  filter_upwards with t
  ring

lemma only_main (T i : ℝ) (h : Same n x.s z.s) (px : 0 < x.s 0) :
    Same n (along T i x z) (fun t => (-T) * factor x.s t) := by
  have hh := h.gravity px
  apply ((hh.left.same.scale (-T)).add (zero_cross i h px)).congr EventuallyEq.rfl
  filter_upwards with t
  ring

lemma no_twist {a : Trace} (h : Same n a (fun _ => 0)) (hd : Regular n d) :
    Same n (fun t => a t * d t) (fun _ => 0) := by
  apply (h.mul hd.same).congr EventuallyEq.rfl
  filter_upwards with t
  ring

/-- No common opposite mass or signed motion is required here. -/
lemma equal_step (H : Law T i d x y z) (K : Law T r l u v w)
    (py : 0 < y.s 0) (pv : 0 < v.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w)
    (hxy : Same n x.s y.s) (hyz : Same n y.s z.s)
    (hd : Regular n d) (hl : Regular n l) : Close (n + 1) x u := by
  have ha := only_main T i (hxy.trans hyz) H.pos
  have hb := only_main T r (hx.s.symm.trans ((hxy.trans hyz).trans hz.s)) K.pos
  have h₁ := zero_cross i hyz py
  have h₂ := zero_cross r (hy.s.symm.trans (hyz.trans hz.s)) pv
  exact advance H K hx hy hz
    (ha.trans (((hx.s.gravity H.pos).scale (-T)).trans hb.symm))
    (h₁.trans h₂.symm) ((no_twist h₁ hd).trans (no_twist h₂ hl).symm)

/-- The three squared lengths within one motion agree through order n. -/
structure EqualLengths (n : ℕ) (p : Shape) : Prop where
  ab : Same n p.a.s p.b.s
  bc : Same n p.b.s p.c.s

lemma EqualLengths.ca (h : EqualLengths n p) : Same n p.c.s p.a.s :=
  (h.ab.trans h.bc).symm

lemma EqualLengths.lower (h : EqualLengths n p) (hm : m ≤ n) : EqualLengths m p :=
  ⟨h.ab.lower hm, h.bc.lower hm⟩

theorem rows_step (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows n p q) (hv : EqualLengths n p) : Rows (n + 1) p q := by
  have hd := (P.regular n).2.left
  have hl := (Q.regular n).2.left
  exact ⟨equal_step P.first Q.first P.second.pos Q.second.pos h.a h.b h.c hv.ab hv.bc hd hl,
    equal_step P.second Q.second P.third.pos Q.third.pos h.b h.c h.a hv.bc hv.ca hd hl,
    equal_step P.third Q.third P.first.pos Q.first.pos h.c h.a h.b hv.ca hv.ab hd hl⟩

theorem round (P : Dynamics T i j k p) (hab : Close 0 p.a p.b) (hbc : Close 0 p.b p.c)
    (n : ℕ) : Close n p.a p.b ∧ Close n p.b p.c := by
  induction n with
  | zero => exact ⟨hab, hbc⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    have hc := (ha.trans hb).symm
    have hd := (P.regular n).2.left
    exact ⟨equal_step P.first P.second P.second.pos P.third.pos ha hb hc ha.s hb.s hd hd,
      equal_step P.second P.third P.third.pos P.first.pos hb hc ha hb.s hc.s hd hd⟩

/-! ## Detecting the remaining angular datum -/

lemma recover_h (H : Law T i d x y z) (K : Law T r l u v w)
    (h : Same (n + 1) x.s u.s) : Same n x.h u.h := by
  apply ((h.next H.size K.size).scale (1 / 2)).congr <;> filter_upwards with t <;> ring

lemma recover_row (H : Law T i d x y z) (K : Law T r l u v w)
    (h : Same (n + 2) x.s u.s)
    (hf : Same n (force T i x y z) (force T r u v w)) : Close n x u := by
  have hh := recover_h H K h
  refine ⟨h.drop.drop, hh.drop,?_⟩
  apply ((hh.next H.slope K.slope).sub hf).congr <;> filter_upwards with t <;> ring

lemma columns (H : Law T i d x y z) (_K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0) (hx : Same n x.s u.s)
    (hy : Same n y.s v.s) (hz : Same n z.s w.s) :
    Same n (force T i x y z) (force T i u v w) :=
  forces hx hy hz (main_coeff T i hx hz H.pos pz) (cross_coeff i hy hz py pz)

theorem recover (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Three (n + 2) p q) : Rows n p q := by
  have a := P.first.pos
  have b := P.second.pos
  have c := P.third.pos
  have o := h.lower (show n ≤ n + 2 by omega)
  exact ⟨recover_row P.first Q.first h.a (columns P.first Q.first b c o.a o.b o.c),
    recover_row P.second Q.second h.b (columns P.second Q.second c a o.b o.c o.a),
    recover_row P.third Q.third h.c (columns P.third Q.third a b o.c o.a o.b)⟩

lemma extend_row (H : Law T i d x y z) (K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0)
    (hx : Close n x u) (hy : Close n y v) (hz : Close n z w) : Same (n + 2) x.s u.s := by
  have hf := columns H K py pz hx.s hy.s hz.s
  have hh := (hx.v.add hf).rise hx.h.value H.slope K.slope
  exact (hh.scale 2).rise hx.s.value H.size K.size

theorem extend (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows n p q) : Three (n + 2) p q :=
  ⟨extend_row P.first Q.first P.second.pos P.third.pos h.a h.b h.c,
    extend_row P.second Q.second P.third.pos P.first.pos h.b h.c h.a,
    extend_row P.third Q.third P.first.pos P.second.pos h.c h.a h.b⟩

lemma reveal (H : Law T i d x y z) (K : Law T i l u v w)
    (py : 0 < y.s 0) (pz : 0 < z.s 0)
    (hx : Close (n + 1) x u) (hy : Close (n + 1) y v) (hz : Close (n + 1) z w)
    (hd : Regular (n + 1) d) (hl : Regular (n + 1) l) (hne : d 0 ≠ l 0) :
    Same n y.s z.s := by
  have hh := hx.v.next H.speed K.speed
  have ha := main_coeff T i hx.s hz.s H.pos pz
  have hb := cross_coeff i hy.s hz.s py pz
  have hw := powers hx hy hz ha hb
  have hc : Same n (fun t => across i y z t * d t) (fun t => across i v w t * l t) := by
    apply (hw.drop.sub hh).congr <;> filter_upwards with t <;> ring
  have he := eliminate hc hb.drop hd hl hne
  have hi := H.mass.ne'
  apply remove_factor hy.s.left hz.s.left py pz
  apply extract (hz.s.drop.gravity pz).left
  apply (he.scale i⁻¹).congr
  · filter_upwards with t
    exact inv_mul_cancel_left₀ hi _
  filter_upwards with t
  ring

theorem hidden (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Three (n + 3) p q) (hne : p.d 0 ≠ q.d 0) : EqualLengths n p := by
  have hv : Rows (n + 1) p q := recover P Q h
  have hd := (P.regular (n + 1)).2.left
  have hl := (Q.regular (n + 1)).2.left
  exact ⟨reveal P.third Q.third P.first.pos P.second.pos hv.c hv.a hv.b hd hl hne,
    reveal P.first Q.first P.second.pos P.third.pos hv.a hv.b hv.c hd hl hne⟩

lemma equal_pair (H : Law T i d x y z) (K : Law T j d y z x) (pz : 0 < z.s 0)
    (ha : Same 2 x.s y.s) (hb : Same 2 y.s z.s) (hc : Same 2 z.s x.s) : Close 0 x y := by
  have hs := (only_main T i hc.symm H.pos).trans
    (((ha.gravity H.pos).scale (-T)).trans (only_main T j ha.symm K.pos).symm)
  have ht := (zero_cross i hb K.pos).trans (zero_cross j hc pz).symm
  exact recover_row H K ha (forces ha hb hc hs ht).drop.drop

end Papers.PrescribedRates.Space.Sides

namespace Papers.PrescribedRates.Space.Sides

variable {T i j k : ℝ} {n : ℕ} {p q : Shape}

theorem second (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three 2 p q ↔ Rows 0 p q :=
  ⟨fun h => recover P Q h, fun h => extend P Q h⟩

lemma hold (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (he : EqualLengths n p) : Rows (n + 1) p q := by
  induction n with
  | zero => exact rows_step P Q h he
  | succ n ih => exact rows_step P Q (ih (he.lower (Nat.le_succ _))) he

/-- If the signed terms differ, the lengths in each motion must agree with one
another through order n for the motions to match through order n+3. -/
theorem compare_orders (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three (n + 3) p q ↔ Rows 0 p q ∧ (p.d 0 = q.d 0 ∨ EqualLengths n p) := by
  constructor
  · intro h
    exact ⟨(second P Q).mp (h.lower (by omega)), or_iff_not_imp_left.mpr (hidden P Q h)⟩
  rintro ⟨h, hd|he⟩
  · exact (aligned P Q h hd _).1.sizes
  exact extend P Q (hold P Q h he)

/-- All three edges in one motion have identical initial scalar data. -/
def EqualRows (p : Shape) : Prop := Close 0 p.a p.b ∧ Close 0 p.b p.c

theorem second_inside (P : Dynamics T i j k p) :
    EqualLengths 2 p ↔ EqualRows p := by
  constructor
  · intro hh
    exact ⟨equal_pair P.first P.second P.third.pos hh.ab hh.bc hh.ca,
      equal_pair P.second P.third P.first.pos hh.bc hh.ca hh.ab⟩
  rintro ⟨ha, hb⟩
  have hh := round P ha hb 2
  exact ⟨hh.1.s, hh.2.s⟩

theorem compare_all (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three 5 p q ↔ Rows 0 p q ∧ (p.d 0 = q.d 0 ∨ EqualRows p) := by
  rw [compare_orders (n := 2) P Q, second_inside P]

end Papers.PrescribedRates.Space.Sides

end
end
