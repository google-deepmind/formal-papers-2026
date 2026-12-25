module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.Contraction

/-!
# MinCut1

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u v

/-! ## Section 1: Ordered weight monoids and boundary regions -/

/-- Linearly ordered commutative additive monoid with cancellative order used as an edge-weight domain (with non-negative edge weights). -/
class OrderedWeightMonoid (W : Type u) extends Zero W, Add W, LE W where
  /-- Field `add_assoc`. -/
  add_assoc   : ∀ a b c : W, (a + b) + c = a + (b + c)
  /-- Field `add_comm`. -/
  add_comm    : ∀ a b : W, a + b = b + a
  /-- Field `zero_add`. -/
  zero_add    : ∀ a : W, 0 + a = a
  /-- Field `add_zero`. -/
  add_zero    : ∀ a : W, a + 0 = a
  /-- Field `le_refl`. -/
  le_refl     : ∀ a : W, a ≤ a
  /-- Field `le_trans`. -/
  le_trans    : ∀ {a b c : W}, a ≤ b → b ≤ c → a ≤ c
  /-- Field `le_antisymm`. -/
  le_antisymm : ∀ {a b : W}, a ≤ b → b ≤ a → a = b
  /-- Field `le_total`. -/
  le_total    : ∀ a b : W, a ≤ b ∨ b ≤ a
  /-- Field `decLe`. -/
  decLe       : DecidableRel (· ≤ · : W → W → Prop)
  /-- Field `add_le_add`. -/
  add_le_add  : ∀ {a b c d : W}, a ≤ b → c ≤ d → a + c ≤ b + d
  /-- Field `le_of_add_le_add_right`. -/
  le_of_add_le_add_right : ∀ {a b c : W}, a + c ≤ b + c → a ≤ b

/-- Canonical natural-number scalar multiple `n • w` in any additive weight type with `0` and `+`. -/
def nsmulW {W : Type u} [Zero W] [Add W] : Nat → W → W
  | 0, _ => 0
  | n + 1, w => nsmulW n w + w

section OrderedWeightMonoidLemmas
variable {W : Type u} [inst : OrderedWeightMonoid W]

theorem owm_add_assoc (a b c : W) : (a + b) + c = a + (b + c) := inst.add_assoc a b c
theorem owm_add_comm (a b : W) : a + b = b + a := inst.add_comm a b
theorem owm_zero_add (a : W) : (0 : W) + a = a := inst.zero_add a
theorem owm_add_zero (a : W) : a + (0 : W) = a := inst.add_zero a
theorem owm_le_refl (a : W) : a ≤ a := inst.le_refl a
theorem owm_le_trans {a b c : W} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := inst.le_trans h1 h2
theorem owm_le_antisymm {a b : W} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := inst.le_antisymm h1 h2
theorem owm_le_total (a b : W) : a ≤ b ∨ b ≤ a := inst.le_total a b
theorem owm_add_le_add {a b c d : W} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := inst.add_le_add h1 h2

theorem owm_add_left_comm (a b c : W) : a + (b + c) = b + (a + c) := by
  rw [← owm_add_assoc, owm_add_comm a b, owm_add_assoc]

theorem nsmulW_zero (w : W) : nsmulW 0 w = 0 := rfl

theorem nsmulW_one (w : W) : nsmulW 1 w = w := by
  simp [nsmulW, owm_zero_add]

theorem nsmulW_add (a b : Nat) (w : W) : nsmulW (a + b) w = nsmulW a w + nsmulW b w := by
  induction b with
  | zero => simp [nsmulW, owm_add_zero]
  | succ b ih =>
    have hsucc : a + (b + 1) = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [nsmulW, ih, owm_add_assoc]

theorem nsmulW_zero_right (n : Nat) : nsmulW n (0 : W) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nsmulW, ih, owm_add_zero]

theorem nsmulW_add_right (n : Nat) (u v : W) : nsmulW n (u + v) = nsmulW n u + nsmulW n v := by
  induction n with
  | zero => simp [nsmulW, owm_zero_add]
  | succ n ih =>
    simp only [nsmulW, ih]
    rw [owm_add_assoc, ← owm_add_assoc (nsmulW n v) u v, owm_add_comm (nsmulW n v) u,
        owm_add_assoc u (nsmulW n v) v, ← owm_add_assoc]

theorem nsmulW_nonneg (n : Nat) {w : W} (hw : (0 : W) ≤ w) : (0 : W) ≤ nsmulW n w := by
  induction n with
  | zero => exact owm_le_refl 0
  | succ n ih =>
    simpa [nsmulW, owm_zero_add] using owm_add_le_add ih hw

theorem nsmulW_mono_left {a b : Nat} (hab : a ≤ b) {w : W} (hw : (0 : W) ≤ w) :
    nsmulW a w ≤ nsmulW b w := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, nsmulW_add]
  have hnn : (0 : W) ≤ nsmulW (b - a) w := nsmulW_nonneg (b - a) hw
  have h0 : nsmulW a w + 0 ≤ nsmulW a w + nsmulW (b - a) w :=
    owm_add_le_add (owm_le_refl _) hnn
  rwa [owm_add_zero] at h0

end OrderedWeightMonoidLemmas

/-! ### Weight domain instances (`Nat`, `Int`, `RatWeight`, order embeddings) -/

instance : OrderedWeightMonoid Nat where
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  le_antisymm := Nat.le_antisymm
  le_total := Nat.le_total
  decLe := inferInstance
  add_le_add := Nat.add_le_add
  le_of_add_le_add_right := Nat.le_of_add_le_add_right

instance : OrderedWeightMonoid Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  le_refl := Int.le_refl
  le_trans := fun h1 h2 => Int.le_trans h1 h2
  le_antisymm := fun h1 h2 => Int.le_antisymm h1 h2
  le_total := Int.le_total
  decLe := inferInstance
  add_le_add := fun h1 h2 => Int.add_le_add h1 h2
  le_of_add_le_add_right := Int.le_of_add_le_add_right

/-- Unreduced rational representative `(num, d)` denoting `num / (d + 1)`. -/
abbrev PreRat : Type := Int × Nat

/-- Auxiliary definition `preDen` in `MinCut1`. -/
def preDen (a : PreRat) : Int := Int.ofNat a.2 + 1

/-- Auxiliary definition `preEquiv` in `MinCut1`. -/
def preEquiv (a b : PreRat) : Prop :=
  a.1 * preDen b = b.1 * preDen a

/-- Auxiliary definition `preAdd` in `MinCut1`. -/
def preAdd (a b : PreRat) : PreRat :=
  (a.1 * preDen b + b.1 * preDen a, a.2 * b.2 + a.2 + b.2)

/-- Auxiliary definition `preLeBool` in `MinCut1`. -/
def preLeBool (a b : PreRat) : Bool :=
  decide (a.1 * preDen b ≤ b.1 * preDen a)

theorem preDen_pos (a : PreRat) : 0 < preDen a := by
  have h : 0 < a.2 + 1 := Nat.succ_pos a.2
  exact Int.ofNat_lt.mpr h

theorem preDen_add (a b : PreRat) : preDen (preAdd a b) = preDen a * preDen b := by
  have h : (a.2 * b.2 + a.2 + b.2) + 1 = (a.2 + 1) * (b.2 + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  exact congrArg Int.ofNat h

/-- Rational weight type `ℚ` constructed as a quotient of `PreRat`. -/
abbrev RatWeight : Type := Quot preEquiv

namespace RatWeight

/-- Constructs the rational number `num / den` for `0 < den`. -/
def mkRat (num : Int) (den : Nat) (_hpos : 0 < den) : RatWeight :=
  Quot.mk preEquiv (num, den - 1)

theorem add_congr {a1 a2 b1 b2 : PreRat} (ha : preEquiv a1 a2) (hb : preEquiv b1 b2) :
    preEquiv (preAdd a1 b1) (preAdd a2 b2) := by
  unfold preEquiv at *
  rw [preDen_add, preDen_add]
  dsimp only [preAdd]
  have lhs1 : (a1.1 * preDen b1 + b1.1 * preDen a1) * (preDen a2 * preDen b2) =
      (a1.1 * preDen a2) * (preDen b1 * preDen b2) + (b1.1 * preDen b2) * (preDen a1 * preDen a2) := by
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen b1) (preDen a2), Int.mul_assoc (preDen a2) (preDen b1) (preDen b2), ← Int.mul_assoc]
    · rw [Int.mul_assoc, ← Int.mul_assoc (preDen a1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen a1 * preDen a2) (preDen b2), ← Int.mul_assoc]
  have rhs1 : (a2.1 * preDen b2 + b2.1 * preDen a2) * (preDen a1 * preDen b1) =
      (a2.1 * preDen a1) * (preDen b1 * preDen b2) + (b2.1 * preDen b1) * (preDen a1 * preDen a2) := by
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b2) (preDen a1) (preDen b1),
          Int.mul_comm (preDen b2) (preDen a1), Int.mul_assoc (preDen a1) (preDen b2) (preDen b1),
          Int.mul_comm (preDen b2) (preDen b1), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (preDen a1) (preDen b1),
          ← Int.mul_assoc (preDen a2) (preDen b1) (preDen a1),
          Int.mul_comm (preDen a2) (preDen b1), Int.mul_assoc (preDen b1) (preDen a2) (preDen a1),
          Int.mul_comm (preDen a2) (preDen a1), ← Int.mul_assoc]
  rw [lhs1, rhs1, ha, hb]

theorem leBool_congr {a1 a2 b1 b2 : PreRat} (ha : preEquiv a1 a2) (hb : preEquiv b1 b2) :
    preLeBool a1 b1 = preLeBool a2 b2 := by
  unfold preEquiv at ha hb
  have hp1 : 0 < preDen a1 * preDen b1 := by
    simpa using Int.mul_lt_mul_of_pos_right (preDen_pos a1) (preDen_pos b1)
  have hp2 : 0 < preDen a2 * preDen b2 := by
    simpa using Int.mul_lt_mul_of_pos_right (preDen_pos a2) (preDen_pos b2)
  have hid1 : (a1.1 * preDen b1) * (preDen a2 * preDen b2) = (a2.1 * preDen b2) * (preDen a1 * preDen b1) := by
    have t1 : (a1.1 * preDen b1) * (preDen a2 * preDen b2) = (a1.1 * preDen a2) * (preDen b1 * preDen b2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (preDen b1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen b1) (preDen a2), Int.mul_assoc (preDen a2) (preDen b1) (preDen b2), ← Int.mul_assoc]
    have t2 : (a2.1 * preDen b2) * (preDen a1 * preDen b1) = (a2.1 * preDen a1) * (preDen b1 * preDen b2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (preDen b2) (preDen a1) (preDen b1),
          Int.mul_comm (preDen b2) (preDen a1), Int.mul_assoc (preDen a1) (preDen b2) (preDen b1),
          Int.mul_comm (preDen b2) (preDen b1), ← Int.mul_assoc]
    rw [t1, t2, ha]
  have hid2 : (b1.1 * preDen a1) * (preDen a2 * preDen b2) = (b2.1 * preDen a2) * (preDen a1 * preDen b1) := by
    have t1 : (b1.1 * preDen a1) * (preDen a2 * preDen b2) = (b1.1 * preDen b2) * (preDen a1 * preDen a2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (preDen a1) (preDen a2) (preDen b2),
          Int.mul_comm (preDen a1 * preDen a2) (preDen b2), ← Int.mul_assoc]
    have t2 : (b2.1 * preDen a2) * (preDen a1 * preDen b1) = (b2.1 * preDen b1) * (preDen a1 * preDen a2) := by
      rw [Int.mul_assoc, Int.mul_comm (preDen a1) (preDen b1),
          ← Int.mul_assoc (preDen a2) (preDen b1) (preDen a1),
          Int.mul_comm (preDen a2) (preDen b1), Int.mul_assoc (preDen b1) (preDen a2) (preDen a1),
          Int.mul_comm (preDen a2) (preDen a1), ← Int.mul_assoc]
    rw [t1, t2, hb]
  have hiff : (a1.1 * preDen b1 ≤ b1.1 * preDen a1) ↔ (a2.1 * preDen b2 ≤ b2.1 * preDen a2) := by
    constructor
    · intro h; have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp2); rw [hid1, hid2] at hm
      exact Int.le_of_mul_le_mul_right hm hp1
    · intro h; have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp1); rw [← hid1, ← hid2] at hm
      exact Int.le_of_mul_le_mul_right hm hp2
  unfold preLeBool
  by_cases h : a1.1 * preDen b1 ≤ b1.1 * preDen a1
  · simp [h, hiff.mp h]
  · have h2 : ¬ (a2.1 * preDen b2 ≤ b2.1 * preDen a2) := fun hc => h (hiff.mpr hc)
    simp [h, h2]

/-- Auxiliary definition `add` in `MinCut1`. -/
def add : RatWeight → RatWeight → RatWeight :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk preEquiv (preAdd a b))
      (fun _ _ hb => Quot.sound (add_congr rfl hb)))
    (fun _ _ ha => by funext q; refine Quot.inductionOn q (fun _ => Quot.sound (add_congr ha rfl)))

/-- Auxiliary definition `leBool` in `MinCut1`. -/
def leBool : RatWeight → RatWeight → Bool :=
  Quot.lift
    (fun a => Quot.lift (fun b => preLeBool a b) (fun _ _ hb => leBool_congr rfl hb))
    (fun _ _ ha => by funext q; refine Quot.inductionOn q (fun _ => leBool_congr ha rfl))

instance : Zero RatWeight := ⟨Quot.mk preEquiv (0, 0)⟩
instance : Add RatWeight := ⟨add⟩
instance : LE RatWeight := ⟨fun x y => leBool x y = true⟩

instance : OrderedWeightMonoid RatWeight := by
  have hle_iff : ∀ a b : PreRat,
      ((Quot.mk preEquiv a : RatWeight) ≤ (Quot.mk preEquiv b : RatWeight)) ↔
        a.1 * preDen b ≤ b.1 * preDen a := by
    intro a b; change preLeBool a b = true ↔ _; simp [preLeBool]
  have hmpos : ∀ a b : PreRat, 0 < preDen a * preDen b := fun a b => by
    simpa using Int.mul_lt_mul_of_pos_right (preDen_pos a) (preDen_pos b)
  refine
    { add_assoc := fun x y z => ?_
      add_comm := fun x y => ?_
      zero_add := fun x => ?_
      add_zero := fun x => ?_
      le_refl := fun x => ?_
      le_trans := fun {x y z} hxy hyz => ?_
      le_antisymm := fun {x y} hxy hyx => ?_
      le_total := fun x y => ?_
      decLe := fun x y => (inferInstance : Decidable (leBool x y = true))
      add_le_add := fun {x1 x2 y1 y2} hx hy => ?_
      le_of_add_le_add_right := fun {x y z} h => ?_ }
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_)))
    apply Quot.sound; unfold preEquiv
    rw [preDen_add (preAdd a b) c, preDen_add a b, preDen_add a (preAdd b c), preDen_add b c]
    have h1 : (preAdd (preAdd a b) c).1 =
        (a.1 * preDen b + b.1 * preDen a) * preDen c + c.1 * (preDen a * preDen b) := by
      change (preAdd a b).1 * preDen c + c.1 * preDen (preAdd a b) = _
      rw [preDen_add]; rfl
    have h2 : (preAdd a (preAdd b c)).1 =
        a.1 * (preDen b * preDen c) + (b.1 * preDen c + c.1 * preDen b) * preDen a := by
      change a.1 * preDen (preAdd b c) + (preAdd b c).1 * preDen a = _
      rw [preDen_add]; rfl
    rw [h1, h2]
    have hL : ((a.1 * preDen b + b.1 * preDen a) * preDen c + c.1 * (preDen a * preDen b)) =
              (a.1 * (preDen b * preDen c) + (b.1 * preDen c + c.1 * preDen b) * preDen a) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc b.1 (preDen a) (preDen c),
          Int.mul_comm (preDen a) (preDen c), ← Int.mul_assoc b.1 (preDen c) (preDen a),
          Int.mul_comm (preDen a) (preDen b), ← Int.mul_assoc c.1 (preDen b) (preDen a), Int.add_assoc]
    rw [hL, Int.mul_assoc (preDen a) (preDen b) (preDen c)]
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    apply Quot.sound; unfold preEquiv; rw [preDen_add, preDen_add]; dsimp only [preAdd]
    rw [Int.add_comm (a.1 * preDen b) (b.1 * preDen a), Int.mul_comm (preDen a) (preDen b)]
  · refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound; unfold preEquiv; rw [preDen_add]; dsimp only [preAdd]
    have hd0 : preDen (0, 0) = 1 := rfl
    rw [hd0]
    simp [Int.zero_mul, Int.one_mul, Int.mul_one, Int.zero_add]
  · refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound; unfold preEquiv; rw [preDen_add]; dsimp only [preAdd]
    have hd0 : preDen (0, 0) = 1 := rfl
    rw [hd0]
    simp [Int.zero_mul, Int.mul_one, Int.add_zero]
  · refine Quot.inductionOn x (fun a => ?_); rw [hle_iff]; exact Int.le_refl _
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_))) hxy hyz
    intro h1 h2; rw [hle_iff] at h1 h2 ⊢
    have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (preDen_pos c))
    have hm2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (preDen_pos a))
    have e1 : (a.1 * preDen b) * preDen c = (a.1 * preDen c) * preDen b := by
      rw [Int.mul_assoc, Int.mul_comm (preDen b) (preDen c), ← Int.mul_assoc]
    have e2 : (b.1 * preDen a) * preDen c = (b.1 * preDen c) * preDen a := by
      rw [Int.mul_assoc, Int.mul_comm (preDen a) (preDen c), ← Int.mul_assoc]
    have e3 : (c.1 * preDen b) * preDen a = (c.1 * preDen a) * preDen b := by
      rw [Int.mul_assoc, Int.mul_comm (preDen b) (preDen a), ← Int.mul_assoc]
    rw [e1, e2] at hm1; rw [e3] at hm2
    exact Int.le_of_mul_le_mul_right (Int.le_trans hm1 hm2) (preDen_pos b)
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy hyx
    intro h1 h2; rw [hle_iff] at h1 h2; exact Quot.sound (Int.le_antisymm h1 h2)
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    rw [hle_iff, hle_iff]; exact Int.le_total _ _
  · refine Quot.inductionOn x1 (fun a1 => Quot.inductionOn x2 (fun a2 =>
      Quot.inductionOn y1 (fun b1 => Quot.inductionOn y2 (fun b2 => ?_)))) hx hy
    intro h1 h2; rw [hle_iff] at h1 h2
    change (Quot.mk preEquiv (preAdd a1 b1) : RatWeight) ≤ Quot.mk preEquiv (preAdd a2 b2)
    rw [hle_iff, preDen_add, preDen_add]; dsimp only [preAdd]
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (hmpos b1 b2))
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (hmpos a1 a2))
    have lhs_eq : (a1.1 * preDen b1 + b1.1 * preDen a1) * (preDen a2 * preDen b2) =
        (a1.1 * preDen a2) * (preDen b1 * preDen b2) + (b1.1 * preDen b2) * (preDen a1 * preDen a2) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b1) (preDen a2) (preDen b2),
            Int.mul_comm (preDen b1) (preDen a2), Int.mul_assoc (preDen a2) (preDen b1) (preDen b2), ← Int.mul_assoc]
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen a1) (preDen a2) (preDen b2),
            Int.mul_comm (preDen a1 * preDen a2) (preDen b2), ← Int.mul_assoc]
    have rhs_eq : (a2.1 * preDen b2 + b2.1 * preDen a2) * (preDen a1 * preDen b1) =
        (a2.1 * preDen a1) * (preDen b1 * preDen b2) + (b2.1 * preDen b1) * (preDen a1 * preDen a2) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen b2) (preDen a1) (preDen b1),
            Int.mul_comm (preDen b2) (preDen a1), Int.mul_assoc (preDen a1) (preDen b2) (preDen b1),
            Int.mul_comm (preDen b2) (preDen b1), ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm (preDen a1) (preDen b1),
            ← Int.mul_assoc (preDen a2) (preDen b1) (preDen a1),
            Int.mul_comm (preDen a2) (preDen b1), Int.mul_assoc (preDen b1) (preDen a2) (preDen a1),
            Int.mul_comm (preDen a2) (preDen a1), ← Int.mul_assoc]
    rw [lhs_eq, rhs_eq]; exact Int.add_le_add m1 m2
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_))) h
    intro hle
    change (Quot.mk preEquiv (preAdd a c) : RatWeight) ≤ Quot.mk preEquiv (preAdd b c) at hle
    rw [hle_iff] at hle ⊢; rw [preDen_add, preDen_add] at hle; dsimp only [preAdd] at hle
    have hc2 : 0 < preDen c * preDen c := hmpos c c
    have hL : (a.1 * preDen c + c.1 * preDen a) * (preDen b * preDen c) =
        (a.1 * preDen b) * (preDen c * preDen c) + (c.1 * preDen c) * (preDen a * preDen b) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen c) (preDen b) (preDen c),
            Int.mul_comm (preDen c) (preDen b), Int.mul_assoc (preDen b) (preDen c) (preDen c), ← Int.mul_assoc]
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen a) (preDen b) (preDen c),
            Int.mul_comm (preDen a * preDen b) (preDen c), ← Int.mul_assoc]
    have hR : (b.1 * preDen c + c.1 * preDen b) * (preDen a * preDen c) =
        (b.1 * preDen a) * (preDen c * preDen c) + (c.1 * preDen c) * (preDen a * preDen b) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, ← Int.mul_assoc (preDen c) (preDen a) (preDen c),
            Int.mul_comm (preDen c) (preDen a), Int.mul_assoc (preDen a) (preDen c) (preDen c), ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm (preDen a) (preDen c),
            ← Int.mul_assoc (preDen b) (preDen c) (preDen a),
            Int.mul_comm (preDen b) (preDen c), Int.mul_assoc (preDen c) (preDen b) (preDen a),
            Int.mul_comm (preDen b) (preDen a), ← Int.mul_assoc]
    rw [hL, hR] at hle
    have hsub : (a.1 * preDen b) * (preDen c * preDen c) ≤ (b.1 * preDen a) * (preDen c * preDen c) := by omega
    exact Int.le_of_mul_le_mul_right hsub hc2

end RatWeight

/-- Checks `1/3 + 1/6 = 1/2` in `RatWeight`. -/
theorem ratWeight_third_plus_sixth_eq_half :
    RatWeight.mkRat 1 3 (Nat.succ_pos 2) + RatWeight.mkRat 1 6 (Nat.succ_pos 5) =
      RatWeight.mkRat 1 2 (Nat.succ_pos 1) :=
  Quot.sound rfl

/-- Pullback of an `OrderedWeightMonoid` along an injective additive order-embedding. -/
@[instance_reducible]
def OrderedWeightMonoid.ofOrderEmbedding
    {R : Type v} {W : Type u} [Zero R] [Add R] [LE R]
    [instW : OrderedWeightMonoid W]
    (decLeR : DecidableRel (· ≤ · : R → R → Prop))
    (ι : R → W)
    (hInj  : Function.Injective ι)
    (hZero : ι 0 = 0)
    (hAdd  : ∀ x y : R, ι (x + y) = ι x + ι y)
    (hLe   : ∀ x y : R, x ≤ y ↔ ι x ≤ ι y) :
    OrderedWeightMonoid R where
  add_assoc := fun a b c => hInj (by simp only [hAdd, owm_add_assoc])
  add_comm := fun a b => hInj (by simp only [hAdd, owm_add_comm])
  zero_add := fun a => hInj (by simp only [hAdd, hZero, owm_zero_add])
  add_zero := fun a => hInj (by simp only [hAdd, hZero, owm_add_zero])
  le_refl := fun a => (hLe a a).mpr (owm_le_refl _)
  le_trans := fun h1 h2 => (hLe _ _).mpr (owm_le_trans ((hLe _ _).mp h1) ((hLe _ _).mp h2))
  le_antisymm := fun h1 h2 => hInj (owm_le_antisymm ((hLe _ _).mp h1) ((hLe _ _).mp h2))
  le_total := fun a b =>
    match owm_le_total (ι a) (ι b) with
    | Or.inl h => Or.inl ((hLe a b).mpr h)
    | Or.inr h => Or.inr ((hLe b a).mpr h)
  decLe := decLeR
  add_le_add := fun h1 h2 =>
    (hLe _ _).mpr (by rw [hAdd, hAdd]; exact owm_add_le_add ((hLe _ _).mp h1) ((hLe _ _).mp h2))
  le_of_add_le_add_right := fun {a b c} h =>
    (hLe a b).mpr (instW.le_of_add_le_add_right (c := ι c)
      (by rw [← hAdd, ← hAdd]; exact (hLe _ _).mp h))

/-! ### Polymorphic Sums & Undirected Graph Cut Capacity `cutWeightW` -/

/-- Polymorphic finite sum `∑_{i : Fin n} g i` in any additive weight domain `W`. -/
def sumFinW {W : Type u} [Zero W] [Add W] : (n : Nat) → (Fin n → W) → W
  | 0, _ => 0
  | n + 1, g => sumFinW n (fun i => g i.castSucc) + g (Fin.last n)

section SumFinWLemmas
variable {W : Type u} [OrderedWeightMonoid W]

theorem sumFinW_zero (n : Nat) : sumFinW n (fun _ => (0 : W)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinW, ih, owm_add_zero]

theorem sumFinW_congr (n : Nat) (g h : Fin n → W) (heq : ∀ i, g i = h i) :
    sumFinW n g = sumFinW n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinW]
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => heq i.castSucc), heq (Fin.last n)]

theorem sumFinW_add (n : Nat) (g h : Fin n → W) :
    sumFinW n (fun i => g i + h i) = sumFinW n g + sumFinW n h := by
  induction n with
  | zero => simp [sumFinW, owm_zero_add]
  | succ n ih =>
    simp only [sumFinW, ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
    rw [owm_add_assoc, ← owm_add_assoc (sumFinW n (fun i => h i.castSucc)) (g (Fin.last n)) (h (Fin.last n)),
        owm_add_comm (sumFinW n (fun i => h i.castSucc)) (g (Fin.last n)),
        owm_add_assoc (g (Fin.last n)) _ _, ← owm_add_assoc]

theorem sumFinW_le (n : Nat) (g h : Fin n → W) (hle : ∀ i, g i ≤ h i) :
    sumFinW n g ≤ sumFinW n h := by
  induction n with
  | zero => exact owm_le_refl 0
  | succ n ih =>
    simp only [sumFinW]
    exact owm_add_le_add (ih _ _ (fun i => hle i.castSucc)) (hle (Fin.last n))

theorem sumFinW_nsmulW (n : Nat) (c : Fin n → Nat) (w : W) :
    sumFinW n (fun i => nsmulW (c i) w) = nsmulW (sumFin n c) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinW, sumFin, nsmulW_add]
    rw [ih (fun i => c i.castSucc)]

end SumFinWLemmas

/-- Polymorphic weighted cut capacity of `cut : Fin V → Bool` on an undirected edge list
    `edges : List (Fin V × Fin V × W)`. -/
def cutWeightW {W : Type u} [Zero W] [Add W] {V : Nat}
    (edges : List (Fin V × Fin V × W)) (cut : Fin V → Bool) : W :=
  match edges with
  | [] => 0
  | (u, v, w) :: rest =>
    (if cut u != cut v then w else 0) + cutWeightW rest cut

/-- Weighted contraction-map cut inequality over an `OrderedWeightMonoid W` with non-negative edge weights. -/
theorem weighted_contraction_implies_cut_inequality_W {W : Type u} [OrderedWeightMonoid W]
    {V M R : Nat}
    (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hcontr : ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val)
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (lhsCuts : Fin M → Fin V → Bool) :
    sumFinW R (fun r => cutWeightW edges (inducedRhsCut f lhsCuts r)) ≤
      sumFinW M (fun l => nsmulW (alpha l) (cutWeightW edges (lhsCuts l))) := by
  have sumFinW_weighted_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (alpha : Fin m → Nat)
      (edges : List (Fin V × Fin V × W))
      (cuts : Fin m → Fin V → Bool) :
      sumFinW m (fun i => nsmulW (alpha i) (cutWeightW edges (cuts i))) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun i => if cuts i u != cuts i v then alpha i else 0)) w +
          sumFinW m (fun i => nsmulW (alpha i) (cutWeightW rest (cuts i))) := by
    cases edges with
    | nil =>
      have h0 : sumFinW m (fun i => nsmulW (alpha i) (cutWeightW ([] : List (Fin V × Fin V × W)) (cuts i))) =
                sumFinW m (fun _ => (0 : W)) := by
        apply sumFinW_congr; intro i; simp [cutWeightW, nsmulW_zero_right]
      rw [h0, sumFinW_zero]
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      have hsplit : sumFinW m (fun i => nsmulW (alpha i) (cutWeightW ((u, v, w) :: rest) (cuts i))) =
          sumFinW m (fun i =>
            nsmulW (if cuts i u != cuts i v then alpha i else 0) w +
            nsmulW (alpha i) (cutWeightW rest (cuts i))) := by
        apply sumFinW_congr
        intro i
        simp only [cutWeightW, nsmulW_add_right]
        cases (cuts i u != cuts i v)
        · simp [nsmulW_zero_right, nsmulW_zero]
        · simp
      rw [hsplit, sumFinW_add, sumFinW_nsmulW]
  have sumFinW_cutWeightW_eq_edge_sum {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
      (edges : List (Fin V × Fin V × W)) (cuts : Fin m → Fin V → Bool) :
      sumFinW m (fun i => cutWeightW edges (cuts i)) =
        match edges with
        | [] => 0
        | (u, v, w) :: rest =>
          nsmulW (sumFin m (fun i => if cuts i u != cuts i v then 1 else 0)) w +
          sumFinW m (fun i => cutWeightW rest (cuts i)) := by
    cases edges with
    | nil =>
      simpa [cutWeightW] using sumFinW_zero (W := W) m
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      simp only [cutWeightW]
      rw [sumFinW_add]
      have h1 : sumFinW m (fun i => if cuts i u != cuts i v then w else (0 : W)) =
                sumFinW m (fun i => nsmulW (if cuts i u != cuts i v then 1 else 0) w) := by
        apply sumFinW_congr
        intro i
        cases (cuts i u != cuts i v)
        · simp [nsmulW]
        · simp [nsmulW_one]
      rw [h1, sumFinW_nsmulW]
  induction edges with
  | nil =>
    rw [sumFinW_cutWeightW_eq_edge_sum, sumFinW_weighted_cutWeightW_eq_edge_sum]
    exact owm_le_refl 0
  | cons e rest ih =>
    rcases e with ⟨u, v, w⟩
    rw [sumFinW_cutWeightW_eq_edge_sum, sumFinW_weighted_cutWeightW_eq_edge_sum]
    dsimp only
    let xu : Fin (2 ^ M) := encodeBits M (fun l => lhsCuts l u)
    let xv : Fin (2 ^ M) := encodeBits M (fun l => lhsCuts l v)
    have hL : sumFin M (fun l => if lhsCuts l u != lhsCuts l v then alpha l else 0) =
              weightedHammingDistNat M alpha xu.val xv.val := by
      unfold weightedHammingDistNat
      apply sumFin_congr
      intro l
      rw [bitAt_encodeBits M (fun l => lhsCuts l u) l, bitAt_encodeBits M (fun l => lhsCuts l v) l]
    have hR : sumFin R (fun r => if inducedRhsCut f lhsCuts r u != inducedRhsCut f lhsCuts r v then 1 else 0) =
              hammingDistNat R (f xu).val (f xv).val := rfl
    rw [hL, hR]
    have hw0 : (0 : W) ≤ w := hw (u, v, w) (.head rest)
    have hedge : nsmulW (hammingDistNat R (f xu).val (f xv).val) w ≤
                 nsmulW (weightedHammingDistNat M alpha xu.val xv.val) w :=
      nsmulW_mono_left (hcontr xu xv) hw0
    exact owm_add_le_add hedge (ih (fun e' he' => hw e' (.tail _ he')))


/-! ### Disjoint Multi-Vertex Boundary Region Colorings & Single-Terminal Embeddings -/

/-- Well-formed disjoint multi-vertex boundary region coloring `bdyRegion : Fin V → Option (Fin P)`:
    every boundary party `p : Fin P` (including purifier) owns at least one boundary vertex in `Fin V`
    (disjointness across distinct parties is automatic because `bdyRegion` is single-valued). -/
def ValidBdyRegion {V P : Nat} (bdyRegion : Fin V → Option (Fin P)) : Prop :=
  ∀ p : Fin P, ∃ v : Fin V, bdyRegion v = some p

/-- A cut `cut : Fin V → Bool` is homologous to party subset `X : Fin P → Bool` under multi-vertex
    boundary region coloring `bdyRegion` iff `cut` agrees with `X p` on every vertex colored `some p`. -/
def IsHomologousRegion {V P : Nat}
    (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) : Prop :=
  ∀ (v : Fin V) (p : Fin P), bdyRegion v = some p → cut v = X p

/-- Single-terminal boundary homology for `bdy : Fin P → Fin V`. -/
def IsHomologousTerminal {V P : Nat}
    (bdy : Fin P → Fin V) (cut : Fin V → Bool) (X : Fin P → Bool) : Prop :=
  ∀ p : Fin P, cut (bdy p) = X p

/-- Constructive finite search over `Fin n` returning the first `i : Fin n` satisfying `pred i = true`. -/
def findFinOpt : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, pred =>
    match findFinOpt n (fun i => pred i.castSucc) with
    | some i => some i.castSucc
    | none => if pred (Fin.last n) then some (Fin.last n) else none

/-- Canonical lift of a single-terminal boundary assignment `bdy : Fin P → Fin V` to a
    multi-vertex boundary region coloring `Fin V → Option (Fin P)`. -/
def terminalToRegion {V P : Nat} (bdy : Fin P → Fin V) (v : Fin V) : Option (Fin P) :=
  findFinOpt P (fun p => bdy p == v)

theorem terminalToRegion_eq_some_iff {V P : Nat} {bdy : Fin P → Fin V}
    (hbdy : Function.Injective bdy) (v : Fin V) (p : Fin P) :
    terminalToRegion bdy v = some p ↔ bdy p = v := by
  have hsome : ∀ {n : Nat} (pred : Fin n → Bool) {i : Fin n},
      findFinOpt n pred = some i → pred i = true := by
    intro n; induction n with
    | zero => intro pred i _; exact Fin.elim0 i
    | succ n ih =>
      intro pred i h; simp only [findFinOpt] at h
      cases hm : findFinOpt n (fun j => pred j.castSucc) with
      | some j => rw [hm] at h; injection h with hi; subst hi; exact ih _ hm
      | none =>
        rw [hm] at h; dsimp only at h
        by_cases hl : pred (Fin.last n) = true
        · rw [hl] at h; simp only [↓reduceIte] at h; injection h with hi; subst hi; exact hl
        · rw [Bool.eq_false_iff.mpr hl] at h; simp at h
  have hnone : ∀ {n : Nat} (pred : Fin n → Bool),
      findFinOpt n pred = none → ∀ i : Fin n, pred i = false := by
    intro n; induction n with
    | zero => intro pred _ i; exact Fin.elim0 i
    | succ n ih =>
      intro pred h i; simp only [findFinOpt] at h
      cases hm : findFinOpt n (fun j => pred j.castSucc) with
      | some j => rw [hm] at h; simp at h
      | none =>
        rw [hm] at h; dsimp only at h
        refine Fin.lastCases ?_ ?_ i
        · cases hl : pred (Fin.last n)
          · rfl
          · rw [hl] at h; simp at h
        · intro j; exact ih _ hm j
  unfold terminalToRegion
  constructor
  · intro h; exact eq_of_beq (hsome (fun q => bdy q == v) h)
  · intro h
    cases hf : findFinOpt P (fun q => bdy q == v) with
    | some q =>
      have hq : bdy q = v := eq_of_beq (hsome (fun r => bdy r == v) hf)
      have hpq : q = p := hbdy (hq.trans h.symm)
      subst hpq; rfl
    | none =>
      have hn := hnone (fun q => bdy q == v) hf p
      rw [beq_iff_eq.mpr h] at hn; cases hn

/-! ## Section 2: Finite cut enumeration, `minCutEntropy`, and contraction soundness -/

/-- Decode a bitmask `mask : Fin (2 ^ V)` into a vertex cut `Fin V → Bool` (inverse to `encodeBits V`). -/
def decodeCut (V : Nat) (mask : Fin (2 ^ V)) (v : Fin V) : Bool :=
  bitAt V mask.val v

/-- Boolean conjunction over `Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allFin n (fun i => f i.castSucc) && f (Fin.last n)


theorem allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
    allFin n f = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero =>
    simp only [allFin, true_iff]
    intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hinit, hlast⟩ i
      refine Fin.lastCases hlast hinit i
    · intro hall
      exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩

/-- Decidable boolean check for `IsHomologousRegion bdyRegion cut X`. -/
def isHomologousRegionBool {V P : Nat}
    (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) : Bool :=
  allFin V (fun v =>
    match bdyRegion v with
    | some p => cut v == X p
    | none   => true)

/-- Canonical cut homologous to `X` under `bdyRegion` (assigning `false` to bulk vertices). -/
def canonicalRegionCut {V P : Nat}
    (bdyRegion : Fin V → Option (Fin P)) (X : Fin P → Bool) (v : Fin V) : Bool :=
  match bdyRegion v with
  | some p => X p
  | none   => false

/-- Constructive scan over the first `m` cut bitmasks `0 .. m - 1` (`m ≤ 2 ^ V`), keeping a
    homologous cut of minimum `cutWeightW` in `W`. -/
def minHomologousScan {W : Type u} [inst : OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    Nat → (Fin V → Bool) → (Fin V → Bool)
  | 0, best => best
  | m + 1, best =>
    let prev := minHomologousScan edges bdyRegion X m best
    if hm : m < 2 ^ V then
      let cand := decodeCut V ⟨m, hm⟩
      if isHomologousRegionBool bdyRegion cand X then
        if @decide (cutWeightW edges cand ≤ cutWeightW edges prev) (inst.decLe _ _) then
          cand
        else
          prev
      else
        prev
    else
      prev

/-- Constructive minimum-weight homologous cut achieving `S_G(X)` over all `2 ^ V` cuts `Fin V → Bool`. -/
def optimalHomologousCut {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) : Fin V → Bool :=
  minHomologousScan edges bdyRegion X (2 ^ V) (canonicalRegionCut bdyRegion X)

/-- Min-cut entropy `S_G(X) = min_{C ~ X} cutWeightW(C)` over all `2^V` cuts homologous to `X`. -/
def minCutEntropy {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) : W :=
  cutWeightW edges (optimalHomologousCut edges bdyRegion X)

/-- Single-terminal specialization of `minCutEntropy` for `bdy : Fin P → Fin V`. -/
def minCutEntropyTerminal {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdy : Fin P → Fin V)
    (X : Fin P → Bool) : W :=
  minCutEntropy edges (terminalToRegion bdy) X

theorem optimalHomologousCut_homologous {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    IsHomologousRegion bdyRegion (optimalHomologousCut edges bdyRegion X) X := by
  have isHomologousRegionBool_eq_true_iff {V P : Nat}
      (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) :
      isHomologousRegionBool bdyRegion cut X = true ↔ IsHomologousRegion bdyRegion cut X := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold isHomologousRegionBool IsHomologousRegion
    rw [allFin_eq_true_iff]
    constructor
    · intro h v p hv
      have hv' := h v
      rw [hv] at hv'
      exact eq_of_beq hv'
    · intro h v
      cases hv : bdyRegion v with
      | none => rfl
      | some p => exact beq_iff_eq.mpr (h v p hv)
  have hcan : IsHomologousRegion bdyRegion (canonicalRegionCut bdyRegion X) X := by
    intro v p hv; unfold canonicalRegionCut; rw [hv]
  have hscan : ∀ m : Nat, IsHomologousRegion bdyRegion
      (minHomologousScan edges bdyRegion X m (canonicalRegionCut bdyRegion X)) X := by
    intro m; induction m with
    | zero => exact hcan
    | succ m ih =>
      simp only [minHomologousScan]
      by_cases hm : m < 2 ^ V
      · simp only [hm, ↓reduceDIte]
        by_cases hhom : isHomologousRegionBool bdyRegion (decodeCut V ⟨m, hm⟩) X = true
        · simp only [hhom, ↓reduceIte]
          split
          · exact (isHomologousRegionBool_eq_true_iff bdyRegion _ X).mp hhom
          · exact ih
        · simp only [Bool.eq_false_iff.mpr hhom]; exact ih
      · simp only [hm, ↓reduceDIte]; exact ih
  exact hscan (2 ^ V)

/-- `minCutEntropy edges bdyRegion X` is at most the weight of any homologous cut. -/
theorem minCutEntropy_le_of_homologous {W : Type u} [inst : OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool)
    (cut : Fin V → Bool)
    (hhom : IsHomologousRegion bdyRegion cut X) :
    minCutEntropy edges bdyRegion X ≤ cutWeightW edges cut := by
  have isHomologousRegionBool_eq_true_iff {V P : Nat}
      (bdyRegion : Fin V → Option (Fin P)) (cut : Fin V → Bool) (X : Fin P → Bool) :
      isHomologousRegionBool bdyRegion cut X = true ↔ IsHomologousRegion bdyRegion cut X := by
    have allFin_eq_true_iff {n : Nat} {f : Fin n → Bool} :
        allFin n f = true ↔ ∀ i : Fin n, f i = true := by
      induction n with
      | zero =>
        simp only [allFin, true_iff]
        intro i; exact Fin.elim0 i
      | succ n ih =>
        simp only [allFin, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast hinit i
        · intro hall
          exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩
    unfold isHomologousRegionBool IsHomologousRegion
    rw [allFin_eq_true_iff]
    constructor
    · intro h v p hv
      have hv' := h v
      rw [hv] at hv'
      exact eq_of_beq hv'
    · intro h v
      cases hv : bdyRegion v with
      | none => rfl
      | some p => exact beq_iff_eq.mpr (h v p hv)
  let best := canonicalRegionCut bdyRegion X
  have hstep : ∀ m : Nat,
      cutWeightW edges (minHomologousScan edges bdyRegion X (m + 1) best) ≤
        cutWeightW edges (minHomologousScan edges bdyRegion X m best) := by
    intro m; simp only [minHomologousScan]
    by_cases hm : m < 2 ^ V
    · simp only [hm, ↓reduceDIte]
      by_cases hh : isHomologousRegionBool bdyRegion (decodeCut V ⟨m, hm⟩) X = true
      · simp only [hh, ↓reduceIte]
        letI : Decidable (cutWeightW edges (decodeCut V ⟨m, hm⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X m best)) := inst.decLe _ _
        by_cases hle : cutWeightW edges (decodeCut V ⟨m, hm⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X m best)
        · simp only [decide_eq_true hle, ↓reduceIte]; exact hle
        · simp only [decide_eq_false hle]; exact owm_le_refl _
      · simp only [Bool.eq_false_iff.mpr hh]; exact owm_le_refl _
    · simp only [hm, ↓reduceDIte]; exact owm_le_refl _
  have hmask : ∀ (m j : Nat) (hj : j < 2 ^ V), j < m →
      IsHomologousRegion bdyRegion (decodeCut V ⟨j, hj⟩) X →
      cutWeightW edges (minHomologousScan edges bdyRegion X m best) ≤
        cutWeightW edges (decodeCut V ⟨j, hj⟩) := by
    intro m; induction m with
    | zero => intro j _ hlt; omega
    | succ m ih =>
      intro j hj hlt hh
      by_cases hjm : j < m
      · exact owm_le_trans (hstep m) (ih j hj hjm hh)
      · have heq : j = m := by omega
        subst heq
        simp only [minHomologousScan, hj, ↓reduceDIte]
        rw [(isHomologousRegionBool_eq_true_iff bdyRegion _ X).mpr hh]
        simp only [↓reduceIte]
        letI : Decidable (cutWeightW edges (decodeCut V ⟨j, hj⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X j best)) := inst.decLe _ _
        by_cases hle : cutWeightW edges (decodeCut V ⟨j, hj⟩) ≤
            cutWeightW edges (minHomologousScan edges bdyRegion X j best)
        · simp only [decide_eq_true hle, ↓reduceIte]; exact owm_le_refl _
        · simp only [decide_eq_false hle]
          rcases owm_le_total (cutWeightW edges (decodeCut V ⟨j, hj⟩))
              (cutWeightW edges (minHomologousScan edges bdyRegion X j best)) with h1 | h2
          · exact absurd h1 hle
          · exact h2
  unfold minCutEntropy optimalHomologousCut
  let mask := encodeBits V cut
  have hdec : decodeCut V ⟨mask.val, mask.isLt⟩ = cut := by
    funext v; exact bitAt_encodeBits V cut v
  have hhom' : IsHomologousRegion bdyRegion (decodeCut V ⟨mask.val, mask.isLt⟩) X := by rwa [hdec]
  have hle := hmask (2 ^ V) mask.val mask.isLt mask.isLt hhom'
  rwa [hdec] at hle

/-- `optimalHomologousCut` is homologous to `X` and achieves `minCutEntropy`. -/
theorem minCutEntropy_exists_minimizer {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    ∃ C : Fin V → Bool,
      IsHomologousRegion bdyRegion C X ∧
      cutWeightW edges C = minCutEntropy edges bdyRegion X ∧
      ∀ C' : Fin V → Bool, IsHomologousRegion bdyRegion C' X →
        cutWeightW edges C ≤ cutWeightW edges C' :=
  ⟨optimalHomologousCut edges bdyRegion X,
   optimalHomologousCut_homologous edges bdyRegion X,
   rfl,
   fun C' hC' => minCutEntropy_le_of_homologous edges bdyRegion X C' hC'⟩

/-- Minimizer existence and optimality for `minCutEntropyTerminal` when `bdy` is injective. -/
theorem minCutEntropyTerminal_exists_minimizer {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    {bdy : Fin P → Fin V}
    (hbdy : Function.Injective bdy)
    (X : Fin P → Bool) :
    ∃ C : Fin V → Bool,
      IsHomologousTerminal bdy C X ∧
      cutWeightW edges C = minCutEntropyTerminal edges bdy X ∧
      ∀ C' : Fin V → Bool, IsHomologousTerminal bdy C' X →
        cutWeightW edges C ≤ cutWeightW edges C' := by
  have isHomologousRegion_terminalToRegion_iff {V P : Nat} {bdy : Fin P → Fin V}
      (hbdy : Function.Injective bdy) (cut : Fin V → Bool) (X : Fin P → Bool) :
      IsHomologousRegion (terminalToRegion bdy) cut X ↔ IsHomologousTerminal bdy cut X := by
    constructor
    · intro h p
      exact h (bdy p) p ((terminalToRegion_eq_some_iff hbdy (bdy p) p).mpr rfl)
    · intro h v p hv
      have hbp : bdy p = v := (terminalToRegion_eq_some_iff hbdy v p).mp hv
      rw [← hbp]
      exact h p
  refine ⟨optimalHomologousCut edges (terminalToRegion bdy) X, ?_, rfl, ?_⟩
  · exact (isHomologousRegion_terminalToRegion_iff hbdy _ X).mp
      (optimalHomologousCut_homologous edges (terminalToRegion bdy) X)
  · intro C' hC'
    exact minCutEntropy_le_of_homologous edges (terminalToRegion bdy) X C'
      ((isHomologousRegion_terminalToRegion_iff hbdy C' X).mpr hC')

/-- Empty boundary subset has zero min-cut entropy on any non-negatively weighted graph. -/
theorem minCutEntropy_empty_eq_zero {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    minCutEntropy edges bdyRegion (fun _ => false) = 0 := by
  have hfalse : ∀ es : List (Fin V × Fin V × W), cutWeightW es (fun _ => false) = 0 := by
    intro es; induction es with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨u, v, w⟩
      change (if false != false then w else 0) + cutWeightW rest (fun _ => false) = 0
      rw [ih]; exact owm_zero_add 0
  have hnn : ∀ (es : List (Fin V × Fin V × W)),
      (∀ e ∈ es, (0 : W) ≤ e.2.2) → ∀ cut : Fin V → Bool, (0 : W) ≤ cutWeightW es cut := by
    intro es; induction es with
    | nil => intro _ _; exact owm_le_refl 0
    | cons e rest ih =>
      intro hwe cut; rcases e with ⟨u, v, w⟩
      have hw0 : (0 : W) ≤ w := hwe (u, v, w) (.head rest)
      have hhead : (0 : W) ≤ (if cut u != cut v then w else 0) := by
        cases (cut u != cut v)
        · exact owm_le_refl 0
        · exact hw0
      have hrest : (0 : W) ≤ cutWeightW rest cut := ih (fun e' he' => hwe e' (.tail _ he')) cut
      have hsum := owm_add_le_add hhead hrest
      rwa [owm_zero_add] at hsum
  have h1 : minCutEntropy edges bdyRegion (fun _ => false) ≤ 0 := by
    have hle := minCutEntropy_le_of_homologous edges bdyRegion (fun _ => false) (fun _ => false)
      (fun _ _ _ => rfl)
    rwa [hfalse edges] at hle
  exact owm_le_antisymm h1 (hnn edges hw _)

/-- Pure-state purification symmetry: `S_G(X^c) = S_G(X)` for all party subsets `X : Fin P → Bool`. -/
theorem minCutEntropy_compl_eq {W : Type u} [OrderedWeightMonoid W] {V P : Nat}
    (edges : List (Fin V × Fin V × W))
    (bdyRegion : Fin V → Option (Fin P))
    (X : Fin P → Bool) :
    minCutEntropy edges bdyRegion (fun p => !(X p)) = minCutEntropy edges bdyRegion X := by
  have hcompl : ∀ (es : List (Fin V × Fin V × W)) (cut : Fin V → Bool),
      cutWeightW es (fun v => !(cut v)) = cutWeightW es cut := by
    intro es cut; induction es with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨u, v, w⟩
      have hb : ((!cut u) != (!cut v)) = (cut u != cut v) := by
        cases cut u <;> cases cut v <;> rfl
      change (if (!cut u) != (!cut v) then w else 0) + cutWeightW rest (fun v => !(cut v)) =
             (if cut u != cut v then w else 0) + cutWeightW rest cut
      rw [hb, ih]
  apply owm_le_antisymm
  · let C := optimalHomologousCut edges bdyRegion X
    have hC : IsHomologousRegion bdyRegion (fun v => !(C v)) (fun p => !(X p)) := by
      intro v p hv; dsimp only [C]
      rw [optimalHomologousCut_homologous edges bdyRegion X v p hv]
    have hle := minCutEntropy_le_of_homologous edges bdyRegion (fun p => !(X p)) (fun v => !(C v)) hC
    rwa [hcompl] at hle
  · let C' := optimalHomologousCut edges bdyRegion (fun p => !(X p))
    have hC' : IsHomologousRegion bdyRegion (fun v => !(C' v)) X := by
      intro v p hv; dsimp only [C']
      rw [optimalHomologousCut_homologous edges bdyRegion (fun p => !(X p)) v p hv, Bool.not_not]
    have hle := minCutEntropy_le_of_homologous edges bdyRegion X (fun v => !(C' v)) hC'
    rwa [hcompl] at hle

/-! ### General Polymorphic Contraction-to-`minCutEntropy` Soundness Theorem -/

/-- A weighted Hamming contraction satisfying the party boundary conditions yields a valid inequality
    for `minCutEntropy` on every graph with non-negative weights in an `OrderedWeightMonoid W`. -/
theorem weighted_contraction_implies_minCutEntropy_inequality
    {W : Type u} [OrderedWeightMonoid W] {V P M R : Nat}
    (alpha : Fin M → Nat)
    (f : Fin (2 ^ M) → Fin (2 ^ R))
    (hcontr : ∀ x y : Fin (2 ^ M),
      hammingDistNat R (f x).val (f y).val ≤ weightedHammingDistNat M alpha x.val y.val)
    (occL : Fin P → Fin (2 ^ M))
    (occR : Fin P → Fin (2 ^ R))
    (hbdy_map : ∀ p : Fin P, f (occL p) = occR p)
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    sumFinW R (fun r => minCutEntropy edges bdyRegion (fun p => bitAt R (occR p).val r)) ≤
      sumFinW M (fun l => nsmulW (alpha l)
        (minCutEntropy edges bdyRegion (fun p => bitAt M (occL p).val l))) := by
  let lhsOpt : Fin M → Fin V → Bool :=
    fun l => optimalHomologousCut edges bdyRegion (fun p => bitAt M (occL p).val l)
  have hR_le : sumFinW R (fun r => minCutEntropy edges bdyRegion (fun p => bitAt R (occR p).val r)) ≤
      sumFinW R (fun r => cutWeightW edges (inducedRhsCut f lhsOpt r)) := by
    apply sumFinW_le
    intro r
    apply minCutEntropy_le_of_homologous
    intro v p hv
    unfold inducedRhsCut
    have henc : encodeBits M (fun l => lhsOpt l v) = occL p := by
      apply fin_eq_of_bitAt_eq
      intro l
      rw [bitAt_encodeBits]
      exact optimalHomologousCut_homologous edges bdyRegion (fun q => bitAt M (occL q).val l) v p hv
    rw [henc, hbdy_map p]
  have hCut_le := weighted_contraction_implies_cut_inequality_W alpha f hcontr edges hw lhsOpt
  exact owm_le_trans hR_le hCut_le

end HECK24

end

end Papers.hec_ladder_facets
