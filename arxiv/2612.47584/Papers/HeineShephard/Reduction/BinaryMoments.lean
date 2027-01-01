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

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.FinCases
public import Papers.HeineShephard.Decidability.Input.RationalPrimrec
public import Papers.HeineShephard.Decidability.Machines.Computability
public import Papers.HeineShephard.Decidability.Machines.Words

/-!
# The six quadratic coordinates in §6.3

A leading one protects the initial zeros of a binary word. The displayed
matrix acts on columns and reads one tile by right concatenation.
The corresponding lengths are signed before the realization test.
-/

@[expose] public section

namespace Papers.HeineShephard.Arithmetic.Binary

open Matrix MixedVolume Machines

/-- Unsigned value of a binary word, most significant bit first. -/
def value (u : List Bool) : ℕ := Nat.ofDigits 2 (u.reverse.map Bool.toNat)
/-- Injective binary code obtained by prepending a leading one. -/
def number (u : List Bool) : ℕ := value (true :: u)

theorem number_injective : Function.Injective number := by
  have hd (u : List Bool) :
      Nat.digits 2 (number u) = u.reverse.map Bool.toNat ++ [1] := by
    simp only [number, value, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, Bool.toNat_true]
    apply Nat.digits_ofDigits 2 (by decide)
    · intro l hl
      rcases List.mem_append.mp hl with h | h
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
        cases b <;> decide
      · simp at h
        omega
    · simp
  intro u v huv
  have he := (hd u).symm.trans ((congrArg (Nat.digits 2) huv).trans (hd v))
  have hi : Function.Injective Bool.toNat := by decide
  exact List.reverse_injective (List.map_injective_iff.mpr hi (List.append_cancel_right he))

theorem value_append (u v : List Bool) :
    value (u ++ v) = 2 ^ v.length * value u + value v := by
  simp [value, Nat.ofDigits_append, add_comm]

theorem number_append (u v : List Bool) :
    number (u ++ v) = 2 ^ v.length * number u + value v :=
  value_append (true :: u) v

theorem value_primrec : Primrec value := by
  have h : Primrec₂ fun (_ : List Bool) (z : ℕ × Bool) => 2 * z.1 + z.2.toNat :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_finite _).comp (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldl Primrec.id (Primrec.const 0) h).of_eq
  intro u
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
    rw [value_append]
    dsimp at ih
    simp [ih, show value [b] = b.toNat by cases b <;> decide]

/-- The six rational state coordinates. -/
abbrev Column := Fin 6 → ℚ
/-- A linear update of the six state coordinates. -/
abbrev Transition := Matrix (Fin 6) (Fin 6) ℚ

/-- Moment vector with a final coordinate negative precisely at equality of integer inputs. -/
def p (x y : ℚ) : Column := ![1, x, y, x^2, y^2, 2 * (x - y)^2 - 1]

/-- Pullback of the six polynomials along the pair of affine maps. -/
def update (a b c d : ℚ) : Transition :=
  !![1, 0, 0, 0, 0, 0;
     b, a, 0, 0, 0, 0;
     d, 0, c, 0, 0, 0;
     b^2, 2 * a * b, 0, a^2, 0, 0;
     d^2, 0, 2 * c * d, 0, c^2, 0;
     2 * (b-d)^2 + a*c - 1, 4*a*(b-d), 4*c*(d-b), 2*a*(a-c), 2*c*(c-a), a*c]

theorem update_apply (a b c d x y : ℚ) :
    update a b c d *ᵥ p x y = p (a*x + b) (c*y + d) := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, update, p] <;> ring

/-- The matrix for appending the words `u` and `v` to the two binary strings. -/
def transition (u v : List Bool) : Transition :=
  update (↑(2 ^ u.length : ℕ)) (value u) (↑(2 ^ v.length : ℕ)) (value v)

theorem transition_apply (u v x y : List Bool) :
    transition u v *ᵥ p (number x) (number y) =
      p (number (x ++ u)) (number (y ++ v)) := by
  rw [transition, update_apply, number_append, number_append]
  simp

open MixedVolume.RationalPrimrec in
theorem transition_primrec {α : Type*} [Primcodable α] {u v : α → List Bool}
    (hu : Primrec u) (hv : Primrec v) (i j : Fin 6) :
    RationalPrimrec fun x => transition (u x) (v x) i j := by
  have ha := nat_cast (Machines.Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.list_length.comp hu))
  have hb := nat_cast (value_primrec.comp hu)
  have hc := nat_cast (Machines.Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.list_length.comp hv))
  have hd := nat_cast (value_primrec.comp hv)
  fin_cases i <;> fin_cases j
  all_goals try first | exact ha | exact hb | exact hc | exact hd | exact const _
  · exact hb.pow 2
  · exact ((const 2).mul ha).mul hb
  · exact ha.pow 2
  · exact hd.pow 2
  · exact ((const 2).mul hc).mul hd
  · exact hc.pow 2
  · exact (((const 2).mul ((hb.sub hd).pow 2)).add (ha.mul hc)).sub (const 1)
  · exact ((const 4).mul ha).mul (hb.sub hd)
  · exact ((const 4).mul hc).mul (hd.sub hb)
  · exact ((const 2).mul ha).mul (ha.sub hc)
  · exact ((const 2).mul hc).mul (hc.sub ha)
  · exact ha.mul hc

/-- State after starting with tile one and then reading `w` from left to right. -/
def state (U V : Fin 4 → List Bool) (w : List (Fin 4)) : Column :=
  w.foldl (fun x a => transition (U a) (V a) *ᵥ x) (p (number (U 1)) (number (V 1)))

theorem state_formula (U V : Fin 4 → List Bool) (w : List (Fin 4)) :
    state U V w = p (number (U 1 ++ spell U w)) (number (V 1 ++ spell V w)) := by
  induction w using List.reverseRecOn with
  | nil => simp [state, spell]
  | append_singleton w a ih =>
    simp only [state, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, transition_apply]
    simp [spell]

/-- The last coordinate is negative precisely for the matches in (6.7). -/
theorem match_iff (U V : Fin 4 → List Bool) (w : List (Fin 4)) :
    state U V w 5 < 0 ↔ U 1 ++ spell U w = V 1 ++ spell V w := by
  rw [state_formula, ← number_injective.eq_iff]
  generalize number (U 1 ++ spell U w) = x
  generalize number (V 1 ++ spell V w) = y
  change 2 * ((x : ℚ) - y)^2 - 1 < 0 ↔ x = y
  constructor
  · intro h
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have h' : (x : ℚ) + 1 ≤ y := by exact_mod_cast hxy
      nlinarith
    · exact hxy
    · have h' : (y : ℚ) + 1 ≤ x := by exact_mod_cast hxy
      nlinarith
  · rintro rfl
    norm_num

end Papers.HeineShephard.Arithmetic.Binary
