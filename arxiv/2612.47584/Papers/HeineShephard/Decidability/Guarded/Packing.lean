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

/- Additional source paper attribution (adapted work):
   Vesa Halava and Ville Salo, The Post Correspondence Problem with Four Pairs.
   https://arxiv.org/abs/2612.09469v2 (10 December 2026).
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   New Lean proofs from the mathematical argument. See README.md for adaptations.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Papers.HeineShephard.Decidability.Guarded.Blocks
public import TauCeti.Computability.Primrec.List

/-!
# Filler counts and local token variants

Halava–Salo, §2.2, Lemma 3, part 2. First fit the content and both end
pads to an exact sample length. Then choose the variant of each token
while recording the current position. This gives one primitive recursive
construction for the ordinary tracks and the startup track.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

variable {d N r t : ℕ} {L : List Kind}

theorem tokens_primrec (d : ℕ) : Primrec (tokens d) :=
  Primrec.list_flatMap Primrec.id ((Primrec.dom_finite (token d)).comp₂ Primrec₂.right)

/-- Length of the prescribed sampled word before filling, including both end
pads, plus the uniform bound needed to fill any remaining length exactly. -/
def required (d : ℕ) (L : List Kind) : ℕ :=
  (L.map fun x => padding d x + 1).sum + 2 * (3 * d + 1) + 3 * d * (4 * d + 1)

theorem required_primrec (d : ℕ) : Primrec (required d) := by
  have hp := Primrec.dom_finite (fun x => padding d x + 1)
  have he : Primrec fun L : List Kind => (L.map fun x => padding d x + 1).sum :=
    Primrec.list_sum (Primrec.list_map Primrec.id (hp.comp₂ Primrec₂.right))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp he (Primrec.const _)) (Primrec.const _)

namespace Packing

/-- Count of long fillers. The inverse of 4d + 1 modulo 3d + 1 is −3. -/
def large (d m : ℕ) := (3 * d + 1 - 3) * m % (3 * d + 1)

/-- Count of short fillers after removing the long fillers. -/
def small (d m : ℕ) := (m - large d m * (4 * d + 1)) / (3 * d + 1)

theorem fills (hd : 48 ≤ d) {m : ℕ} (hm : 3 * d * (4 * d + 1) ≤ m) :
    small d m * (3 * d + 1) + large d m * (4 * d + 1) = m := by
  have hv : large d m ≤ 3 * d := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hl := (Nat.mul_le_mul_right (4 * d + 1) hv).trans hm
  have hi : (3 * d + 1 - 3) * (4 * d + 1) = (3 * d + 1) * (4 * d + 1 - 4) + 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    rw [show 3 * (1 + k) + 1 - 3 = 3 * k + 1 by omega,
      show 4 * (1 + k) + 1 - 4 = 4 * k + 1 by omega]
    ring
  have h : large d m * (4 * d + 1) ≡ m [MOD 3 * d + 1] := by
    apply ((Nat.mod_modEq _ _).mul_right _).trans
    rw [mul_right_comm, hi, add_mul, one_mul, mul_assoc]
    exact Nat.ModEq.modulus_mul_add
  rw [small, mul_comm, Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hl).mp h), Nat.sub_add_cancel hl]

/-- Insert the fillers between the content and the final silent pad. -/
def layout (d : ℕ) (L : List Kind) (N : ℕ) : List Kind :=
  let m := N - (L.map fun x => padding d x + 1).sum - 2 * (3 * d + 1)
  .pad false :: (L ++ List.replicate (small d m) (.pad false) ++
    List.replicate (large d m) (.pad true) ++ [.pad false])

theorem layout_size (hd : 48 ≤ d) (hN : required d L ≤ N) :
    ((layout d L N).map fun x => padding d x + 1).sum = N := by
  unfold required at hN
  let m := N - (L.map fun x => padding d x + 1).sum - 2 * (3 * d + 1)
  have hh := fills (m := m) hd (by unfold m; omega)
  simp only [layout, List.map_cons, List.map_append, List.map_replicate, List.map_nil,
    List.sum_cons, List.sum_append, List.sum_replicate_nat, List.sum_nil,
    show padding d (.pad false) = 3 * d from rfl, show padding d (.pad true) = 4 * d from rfl]
  unfold m at hh
  omega

theorem layout_primrec (d : ℕ) : Primrec (fun p : List Kind × ℕ => layout d p.1 p.2) := by
  have hp := Primrec.dom_finite (fun x => padding d x + 1)
  have he : Primrec fun L : List Kind => (L.map fun x => padding d x + 1).sum :=
    Primrec.list_sum (Primrec.list_map Primrec.id (hp.comp₂ Primrec₂.right))
  have hm := Primrec.nat_sub.comp
    (Primrec.nat_sub.comp Primrec.snd (he.comp Primrec.fst)) (Primrec.const (2 * (3 * d + 1)))
  have hb := Primrec.nat_mod.comp
    (Primrec.nat_mul.comp (Primrec.const (3 * d + 1 - 3)) hm) (Primrec.const (3 * d + 1))
  have ha := Primrec.nat_div.comp
    (Primrec.nat_sub.comp hm (Primrec.nat_mul.comp hb (Primrec.const (4 * d + 1))))
    (Primrec.const (3 * d + 1))
  have hu := Primrec.list_replicate.comp ha (Primrec.const (Kind.pad false))
  have hv := Primrec.list_replicate.comp hb (Primrec.const (Kind.pad true))
  exact Primrec.list_cons.comp (Primrec.const (Kind.pad false)) (Primrec.list_concat.comp
    (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst hu) hv)
    (Primrec.const (Kind.pad false)))

/-- If the first variant hits the forbidden residue, use the other variant. -/
def pick (d r : ℕ) (x : Kind) : Block :=
  (x, ((d + delta x + r) % (d - 1) == 0))

theorem pick_allowed (hd : 48 ≤ d) (r : ℕ) (x : Kind) :
    (lead d (pick d r x) + r) % (d - 1) ≠ 0 := by
  by_cases h : (d + delta x + r) % (d - 1) = 0
  · simp only [lead, pick, h, beq_self_eq_true, ite_true]
    rw [add_right_comm, Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : 2 < d - 1),
      zero_add, Nat.mod_eq_of_lt (by omega : 2 < d - 1)]
    decide
  · simp [lead, pick, h]

/-- Select the variants in order. The offset advances by a quantity
depending only on the kind, so later choices are independent of earlier ones. -/
def variants (d r : ℕ) : List Kind → List Block
  | [] => []
  | x :: L => pick d r x :: variants d (r + (padding d x + 1)) L

theorem variants_kind (d r : ℕ) (L : List Kind) : (variants d r L).map Prod.fst = L := by
  induction L generalizing r with
  | nil => rfl
  | cons x L ih => simp [variants, pick, ih]

private def step (d : ℕ) (p : (ℕ × List Block) × Kind) : ℕ × List Block :=
  (p.1.1 + (padding d p.2 + 1), p.1.2 ++ [pick d p.1.1 p.2])

private theorem fold (d : ℕ) (L : List Kind) (r : ℕ) (V : List Block) :
    (L.foldl (fun s x => step d (s, x)) (r, V)).2 = V ++ variants d r L := by
  induction L generalizing r V with
  | nil => simp [variants]
  | cons x L ih =>
    rw [List.foldl_cons, step, ih]
    simp [variants]

theorem variants_primrec (d : ℕ) : Primrec (fun p : List Kind × ℕ => variants d p.2 p.1) := by
  have ha : Primrec (fun p : (ℕ × List Block) × Kind => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb := Primrec.nat_add.comp ((Primrec.dom_finite fun x => d + delta x).comp Primrec.snd) ha
  have hc := Primrec.nat_mod.comp hb (Primrec.const (d - 1))
  have he := Primrec.snd.pair (Primrec.beq.comp hc (Primrec.const 0))
  have hs : Primrec (step d) :=
    (Primrec.nat_add.comp ha
      ((Primrec.dom_finite fun x => padding d x + 1).comp Primrec.snd)).pair
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) he)
  have init : Primrec (fun p : List Kind × ℕ => (p.2, ([] : List Block))) :=
    Primrec.snd.pair (Primrec.const [])
  exact (Primrec.snd.comp (Primrec.list_foldl Primrec.fst init
    (hs.comp₂ Primrec₂.right))).of_eq fun p => by simp [fold]

private theorem room (hd : 48 ≤ d) (x : Block) : d ≤ lead d x ∧ d ≤ trail d x := by
  rcases x with ⟨k, e⟩
  have h : 3 * d ≤ padding d k ∧ delta k ≤ 14 := by
    cases k with
    | bit i | pad i => cases i <;> simp only [padding, delta] <;> omega
    | halt => simp only [padding, delta]; omega
  simp only [lead, trail]
  split <;> omega

private theorem length (hd : 48 ≤ d) (x : Block) :
    (token d x).length = padding d x.1 + 1 := by
  have hb := (room hd x).2
  simp only [token, List.length_append, List.length_replicate, List.length_singleton]
  unfold trail at *
  omega

theorem variants_length (hd : 48 ≤ d) (r : ℕ) (L : List Kind) :
    (tokens d (variants d r L)).length = (L.map fun x => padding d x + 1).sum := by
  induction L generalizing r with
  | nil => rfl
  | cons x L ih =>
    rw [variants, tokens, List.flatMap_cons, List.length_append, length hd]
    change padding d x + 1 + (tokens d (variants d _ L)).length = _
    rw [ih, List.map_cons, List.sum_cons]

private theorem c_at_lead {x : Block} (h : (token d x)[t]? = some .c) : t = lead d x := by
  simp only [token, List.getElem?_append, List.length_append, List.length_replicate,
    List.length_singleton, List.getElem?_replicate] at h
  split_ifs at h <;> first | contradiction | omega

theorem variants_guard (hd : 48 ≤ d) (h : (tokens d (variants d r L))[t]? = some .c) :
    (t + r) % (d - 1) ≠ 0 := by
  induction L generalizing r t with
  | nil => simp [tokens, variants] at h
  | cons x L ih =>
    rw [variants, tokens, List.flatMap_cons, List.getElem?_append] at h
    split at h
    · rw [c_at_lead h]
      exact pick_allowed hd r x
    · have h' := ih h
      rename_i ht
      rw [length hd] at ht h'
      change ¬ t < padding d x + 1 at ht
      change (t - (padding d x + 1) + (r + (padding d x + 1))) % (d - 1) ≠ 0 at h'
      rwa [show t - (padding d x + 1) + (r + (padding d x + 1)) = t + r by omega] at h'

theorem start (hd : 48 ≤ d) {X : List Block} (h : X ≠ []) :
    (tokens d X).take d = List.replicate d .b := by
  cases X with
  | nil => contradiction
  | cons x X =>
    have hh := (room hd x).1
    rw [tokens, List.flatMap_cons, token, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by simpa only [List.length_replicate] using hh),
      List.take_replicate, min_eq_left hh]

theorem finish (hd : 48 ≤ d) {X : List Block} (h : X ≠ []) :
    ∃ V, tokens d X = V ++ List.replicate d .b := by
  induction X with
  | nil => contradiction
  | cons x X ih =>
    rw [tokens, List.flatMap_cons]
    by_cases he : X = []
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((room hd x).2)
      rw [he, List.flatMap_nil, List.append_nil, token, hk, add_comm d k,
        List.replicate_add, ← List.append_assoc]
      exact ⟨_, rfl⟩
    · obtain ⟨V, hV⟩ := ih he
      rw [← tokens, hV, ← List.append_assoc]
      exact ⟨_, rfl⟩

end Packing

open Packing

/-- Fill N sampled positions with the given content and silent padding.
The integer r includes the row and track correction in the guard. -/
def pack (d : ℕ) (L : List Kind) (N r : ℕ) : List Block :=
  variants d r (layout d L N)

theorem pack_primrec (d : ℕ) :
    Primrec (fun p : List Kind × ℕ × ℕ => pack d p.1 p.2.1 p.2.2) :=
  (variants_primrec d).comp (((layout_primrec d).comp
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd))

theorem pack_shape (d : ℕ) (L : List Kind) (N r : ℕ) :
    ∃ A B, (pack d L N r).map Prod.fst = .pad false ::
      (L ++ List.replicate A (.pad false) ++ List.replicate B (.pad true) ++ [.pad false]) := by
  rw [pack, variants_kind]
  exact ⟨_, _, rfl⟩

theorem pack_ne_nil (d : ℕ) (L : List Kind) (N r : ℕ) : pack d L N r ≠ [] := by
  obtain ⟨_, _, h⟩ := pack_shape d L N r
  intro he
  simp [he] at h

theorem pack_length (hd : 48 ≤ d) (hN : required d L ≤ N) (r : ℕ) :
    (tokens d (pack d L N r)).length = N := by
  rw [pack, variants_length hd, layout_size hd hN]

theorem pack_guard (hd : 48 ≤ d) (ht : (tokens d (pack d L N r))[t]? = some .c) :
    (t + r) % (d - 1) ≠ 0 :=
  variants_guard hd ht

theorem pack_take (hd : 48 ≤ d) (L : List Kind) (N r : ℕ) :
    (tokens d (pack d L N r)).take d = List.replicate d .b :=
  start hd (pack_ne_nil d L N r)

theorem pack_drop (hd : 48 ≤ d) (hN : required d L ≤ N) (r : ℕ) :
    (tokens d (pack d L N r)).drop (N - d) = List.replicate d .b := by
  obtain ⟨V, hV⟩ := finish hd (pack_ne_nil d L N r)
  have he := pack_length hd hN r
  rw [hV, List.length_append, List.length_replicate] at he
  rw [hV, show N - d = V.length by omega, List.drop_left]

end Papers.HeineShephard.Machines.Guarded
