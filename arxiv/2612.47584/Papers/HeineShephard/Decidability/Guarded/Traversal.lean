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

public import Papers.HeineShephard.Decidability.Guarded.Packing

/-!
# Legal tag traversals

Halava–Salo, §2.2, parts 3 and 5. The final deletion of a traversal can
extend beyond the block, even with no other blocks waiting. The lower bound
on the sample count guarantees enough letters from previous appendants.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

variable {d s p : ℕ} {U V W : List TagLetter} {X Y : List Block} {x : Block} {i : Fin p}

/-- Formula (3), with no waiting word required. The sampled word has one
letter for each deletion. The exit offset is charged only to the initial
waiting word and the outputs of the preceding deletions. -/
theorem traverse {B : List TagLetter} {z z' : ℕ} (hd : 0 < d) (hz' : z' < d)
    (hlen : z + d * V.length = B.length + z') (henough : z' < W.length + V.length)
    (hread : ∀ j < V.length, B[z + d * j]? = V[j]?) (hne : V ≠ []) :
    Relation.TransGen (TagStep d (tagOutput U)) (B.drop z ++ W)
      ((W ++ spell (tagOutput U) V).drop z') := by
  induction V generalizing W z with
  | nil => contradiction
  | cons a V ih =>
    have hhead : B[z]? = some a := by simpa using hread 0 (by simp)
    obtain ⟨hb, ha⟩ := List.getElem?_eq_some_iff.mp hhead
    rw [List.length_cons, Nat.mul_succ] at hlen
    rw [List.length_cons] at henough
    have hlen' : V.length ≤ d * V.length := Nat.le_mul_of_pos_left V.length hd
    have hstep : d ≤ (B.drop z ++ W).length := by
      rw [List.length_append, List.length_drop]
      omega
    have step := tagStep_one d hd (tagOutput U) (B.drop z ++ W) hstep
    have hfront : (B.drop z ++ W).get ⟨0, hd.trans_le hstep⟩ = a := by
      rw [List.get_eq_getElem, List.getElem_append_left (by simp [hb]), List.getElem_drop]
      simpa using ha
    rw [hfront] at step
    by_cases hnil : V = []
    · subst V
      simp only [List.length_nil, Nat.mul_zero] at hlen henough
      have hlast : d = (B.drop z).length + z' := by rw [List.length_drop]; omega
      have heq : (B.drop z ++ W).drop d = W.drop z' := by
        rw [hlast, ← List.drop_drop, List.drop_left]
      rw [heq] at step
      rw [List.drop_append_of_le_length (by omega)]
      simpa [spell] using Relation.TransGen.single step
    · have hp : d ≤ d * V.length :=
        Nat.le_mul_of_pos_right d (List.length_pos_of_ne_nil hnil)
      rw [List.drop_append_of_le_length (by rw [List.length_drop]; omega),
        List.drop_drop, List.append_assoc] at step
      apply Relation.TransGen.head step
      have hread' : ∀ j < V.length, B[z + d + d * j]? = V[j]? := by
        intro j hj
        have h := hread (j + 1) (by simp [hj])
        rw [List.getElem?_cons_succ, Nat.mul_succ] at h
        rwa [show z + d + d * j = z + (d * j + d) by omega]
      have hroom : z' < (W ++ tagOutput U a).length + V.length := by
        simp only [tagOutput, List.length_append, List.length_cons, List.length_nil]
        omega
      simpa only [spell, List.flatMap_cons, List.append_assoc] using
        ih (z := z + d) (by omega) hroom hread' hnil

private theorem spell_padding (U : List TagLetter) (n : ℕ) :
    spell (tagOutput U) (List.replicate n .b) = List.replicate n .b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change tagOutput U .b ++ spell (tagOutput U) (List.replicate n .b) = _
    rw [ih]
    rfl

/-- Concatenated tokens expand to the corresponding concatenated blocks. -/
theorem spell_tokens (d : ℕ) (U : List TagLetter) (X : List Block) :
    spell (tagOutput U) (tokens d X) = blocks d U X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change spell _ (token d x ++ tokens d X) = block d U x ++ blocks d U X
    rw [spell_append, ih, token, spell_append, spell_append, spell_padding, spell_padding]
    simp [block, spell, show tagOutput U .c = U ++ [.b] from rfl]

/-- Startup reads rows 1 through s − 1 of the distinguished column. -/
theorem startup (hd : 48 ≤ d) (hs : d + 2 ≤ s) (hU : (U ++ [TagLetter.b]).length = d * s)
    (hT : Track d s (d - 2) U (.c :: tokens d X)) :
    Relation.TransGen (TagStep d (tagOutput U)) ((U ++ [TagLetter.b]).drop (2 * (d - 1)))
      ((blocks d U X).drop (d - 2)) := by
  obtain ⟨hlen, hread⟩ := hT
  rw [List.length_cons] at hlen
  have hsize := congrArg (d * ·) hlen
  rw [Nat.mul_succ] at hsize
  have hsamp : ∀ j < (tokens d X).length,
      (U ++ [TagLetter.b])[2 * (d - 1) + d * j]? = (tokens d X)[j]? := by
    intro j hj
    have h := hread (j + 1) (by omega)
    rw [Nat.mul_succ, List.getElem?_cons_succ] at h
    rwa [show 2 * (d - 1) + d * j = d - 2 + (d * j + d) by omega]
  have h := traverse (U := U) (W := []) (z' := d - 2) (by omega) (by omega)
    (by omega) (by rw [List.length_nil]; omega) hsamp (List.ne_nil_of_length_pos (by omega))
  simpa only [List.append_nil, List.nil_append, spell_tokens] using h

private theorem lead_bounds (hd : 48 ≤ d) (x : Block) :
    d ≤ lead d x ∧ lead d x ≤ d + 16 ∧ lead d x + d ≤ padding d x.1 := by
  rcases x with ⟨((_ | _) | (_ | _) | _), v⟩ <;>
    simp only [lead, delta, padding] <;> split_ifs <;> omega

/-- Block length is independent of the chosen variant. -/
theorem guarded_block_length (hd : 48 ≤ d) (hU : (U ++ [TagLetter.b]).length = d * s)
    (x : Block) : (block d U x).length = d * s + padding d x.1 := by
  have hb := (lead_bounds hd x).2.2
  simp only [block, List.length_append, List.length_replicate, trail] at *
  omega

theorem offset_lt (hp : d = 24 * p) (i : Fin p) : offset i < d := by
  unfold offset
  omega

/-- The measured exit offset, including wraparound at the last instruction. -/
private theorem exit (hp : d = 24 * p) (hx : x.1 ≠ .halt) (i : Fin p) :
    offset i + d + d * trailing x (offset i) = padding d x.1 + offset (advance i x) := by
  rcases x with ⟨(_ | v | _), w⟩
  · simp only [trailing, advance, padding]
    by_cases h : i.val + 1 < p
    · rw [ite_eq_left (show 24 ≤ offset i by unfold offset; omega)]
      simp only [offset, CyclicTag.shift, Nat.mod_eq_of_lt h]
      omega
    · rw [ite_eq_right (show ¬ 24 ≤ offset i by unfold offset; omega)]
      simp only [offset, CyclicTag.shift, show i.val + 1 = p by omega, Nat.mod_self]
      omega
  · cases v <;> simp only [trailing, advance, padding] <;> omega
  · exact (hx rfl).elim

/-- One leading sample, the specified column and the trailing samples. -/
private theorem samples (hd : 48 ≤ d) (hU : (U ++ [TagLetter.b]).length = d * s)
    (hp : d = 24 * p) (hx : x.1 ≠ .halt)
    (hT : Track d s (offset i + d - lead d x) U V) :
    let word := TagLetter.b :: (V ++ List.replicate (trailing x (offset i)) TagLetter.b)
    ∀ q < word.length, (block d U x)[offset i + d * q]? = word[q]? := by
  obtain ⟨hV, htrack⟩ := hT
  obtain ⟨hl, hm, _⟩ := lead_bounds hd x
  have hz := offset_lt hp i
  have hz' : 22 ≤ offset i := by unfold offset; omega
  have hpre :
      (List.replicate (lead d x) TagLetter.b ++ (U ++ [TagLetter.b])).length =
        lead d x + d * s := by rw [List.length_append, hU, List.length_replicate]
  intro word q hq
  cases q with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, block, word, List.getElem?_cons_zero]
    rw [List.getElem?_append_left (by rw [hpre]; omega),
      List.getElem?_append_left (by rw [List.length_replicate]; omega),
      List.getElem?_replicate, ite_eq_left (by omega)]
  | succ q =>
    dsimp only [word] at hq ⊢
    rw [List.length_cons, List.length_append, hV, List.length_replicate] at hq
    rw [List.getElem?_cons_succ, Nat.mul_succ]
    by_cases hq' : q < s
    · have hrow := Nat.mul_le_mul_left d hq'
      rw [Nat.mul_succ] at hrow
      rw [block, List.getElem?_append_left (by rw [hpre]; omega),
        List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, List.getElem?_append_left (l₁ := V) (by omega),
        show offset i + (d * q + d) - lead d x = offset i + d - lead d x + d * q by omega,
        htrack q hq']
    · have hs' := Nat.mul_le_mul_left d (Nat.le_of_not_gt hq')
      have hlast := Nat.mul_le_mul_left d
        (show q + 1 ≤ s + trailing x (offset i) by omega)
      rw [Nat.mul_succ, Nat.mul_add] at hlast
      have hnext := offset_lt hp (advance i x)
      have hexit := exit hp hx i
      rw [block, List.getElem?_append_right (by rw [hpre]; omega), hpre,
        List.getElem?_append_right (by omega), hV, List.getElem?_replicate,
        List.getElem?_replicate, ite_eq_left (by unfold trail; omega), ite_eq_left (by omega)]

/-- Ordinary operation appends the specified output after every waiting block. -/
theorem ordinary_step (hd : 48 ≤ d) (hs : d + 2 ≤ s)
    (hU : (U ++ [TagLetter.b]).length = d * s) (hp : d = 24 * p) (hx : x.1 ≠ .halt)
    (hT : Track d s (offset i + d - lead d x) U V)
    (hY : TagLetter.b :: (V ++ List.replicate (trailing x (offset i)) TagLetter.b) =
      tokens d Y) :
    Relation.TransGen (TagStep d (tagOutput U)) ((block d U x).drop (offset i) ++ W)
      ((W ++ blocks d U Y).drop (offset (advance i x))) := by
  have hnext := offset_lt hp (advance i x)
  have he := exit hp hx i
  have h := traverse (U := U) (W := W) (by omega) hnext
    (by rw [guarded_block_length hd hU, List.length_cons, List.length_append,
        hT.1, List.length_replicate, Nat.mul_succ, Nat.mul_add]; omega)
    (by rw [List.length_cons, List.length_append, hT.1]; omega)
    (samples hd hU hp hx hT) (by simp)
  rwa [hY, spell_tokens] at h

/- The parity of the first letter to preserve changes by the length
of every piece that is prepended. -/
private def clean (r : ℕ) (Q : List TagLetter) : Prop :=
  ∀ j (hj : j < Q.length), j % 2 = r % 2 → Q[j] = .b

private theorem clean_append {r : ℕ} (hV : clean r V) (hW : clean (r + V.length) W) :
    clean r (V ++ W) := by
  intro j hj hr
  by_cases hv : j < V.length
  · rw [List.getElem_append_left hv]
    exact hV j hv hr
  · rw [List.getElem_append_right (by omega)]
    apply hW
    omega

private theorem clean_replicate (r n : ℕ) : clean r (List.replicate n .b) :=
  fun _ hj _ => List.getElem_replicate hj

private theorem clean_odd (hd : 48 ≤ d) (hU : (U ++ [TagLetter.b]).length = d * s)
    (hp : d = 24 * p) (hodd : ∀ j < d, j % 2 = 1 → Track d s j U (List.replicate s .b)) :
    clean 1 (U ++ [TagLetter.b]) := by
  intro j hj hor
  have heven : (d * (j / d)) % 2 = 0 := by
    rw [Nat.mul_mod, show d % 2 = 0 by omega]
    simp
  have hdiv := Nat.mod_add_div j d
  have hrow : j / d < s := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm, ← hU]
    exact hj
  have e := (hodd (j % d) (Nat.mod_lt j (by omega)) (by omega)).2 _ hrow
  rw [hdiv, List.getElem?_eq_getElem hj, List.getElem?_replicate, ite_eq_left hrow] at e
  exact Option.some.inj e

private theorem clean_block {r : ℕ} (hc : clean 1 (U ++ [TagLetter.b]))
    (h : (r + lead d x) % 2 = 1) : clean r (block d U x) := by
  rw [block, List.append_assoc]
  apply clean_append (clean_replicate _ _)
  rw [List.length_replicate]
  apply clean_append _ (clean_replicate _ _)
  exact fun j hj hor => hc j hj (hor.trans h)

private theorem clean_ordinary (hd : 48 ≤ d) (hU : (U ++ [TagLetter.b]).length = d * s)
    (hp : d = 24 * p) (hc : clean 1 (U ++ [TagLetter.b])) (hX : Ordinary X) :
    clean 1 (blocks d U X) := by
  induction X with
  | nil =>
    intro j hj
    change j < 0 at hj
    omega
  | cons x X ih =>
    have hx : x.1 ≠ .halt := hX x (by simp)
    have hparity : (1 + lead d x) % 2 = 1 ∧ padding d x.1 % 2 = 0 := by
      rcases x with ⟨((_ | _) | (_ | _) | _), v⟩
      all_goals
        first
        | exact (hx rfl).elim
        | simp only [lead, delta, padding]
          split_ifs <;> omega
    change clean 1 (block d U x ++ blocks d U X)
    apply clean_append (clean_block hc hparity.1)
    have heven : (d * s) % 2 = 0 := by rw [Nat.mul_mod, show d % 2 = 0 by omega]; simp
    rw [guarded_block_length hd hU]
    have ht := ih (fun y hy => hX y (by simp [hy]))
    exact fun j hj hor => ht j hj (by omega)

/-- The halt block is entered at an even offset. Its leading padding and
total length are odd, so it and every following block sample only b's.
The same is true of every new appendant, and the queue strictly shortens. -/
theorem halt_drain (hd : 48 ≤ d) (hU : (U ++ [TagLetter.b]).length = d * s)
    (hp : d = 24 * p) (hodd : ∀ j < d, j % 2 = 1 → Track d s j U (List.replicate s .b))
    (hX : Ordinary X) (v : Bool) :
    TagHaltsFrom d (tagOutput U) ((blocks d U ((.halt, v) :: X)).drop (offset i)) := by
  have hc := clean_odd hd hU hp hodd
  have ht := clean_ordinary hd hU hp hc hX
  have heven : (d * s) % 2 = 0 := by rw [Nat.mul_mod, show d % 2 = 0 by omega]; simp
  have hall : clean 0 (blocks d U ((.halt, v) :: X)) := by
    change clean 0 (block d U (.halt, v) ++ blocks d U X)
    apply clean_append (clean_block hc (by simp only [lead, delta]; split_ifs <;> omega))
    rw [guarded_block_length hd hU]
    simp only [padding]
    exact fun j hj hor => ht j hj (by omega)
  have hzero : ConstantAtMultiples 2 TagLetter.b (blocks d U ((.halt, v) :: X)) :=
    fun j hj h => hall j hj (Nat.mod_eq_zero_of_dvd h)
  have hz : 2 ∣ offset i := by unfold offset; omega
  exact tagHaltsFrom_of_constantAtMultiples d (by omega) (tagOutput U) .b rfl _
    ((hzero.drop _ hz).of_dvd (by omega))

end Papers.HeineShephard.Machines.Guarded
