/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ExpansionFlow

public section

/-! # Indexed descendants in a native inflated tiling

The first-child cuts compose through all substitution levels. A finite
parent block spells exactly its iterated word between these two cuts.
Physical endpoints scale by β at each level.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry Set

/-- Child index of the left endpoint of parent `k` after `n` substitutions.
At level zero every tile is its own parent. -/
def iteratedImageCut (σ : Substitution) (hσ : Nonerasing σ) (x : Subshift σ) (k : ℤ) :
    ℕ → ℤ
  | 0 => k
  | n+1 => imageCut σ ((inflatedRow σ hσ)^[n] x).val (iteratedImageCut σ hσ x k n)

theorem strictMono_iteratedImageCut (σ : Substitution) (hσ : Nonerasing σ) (x : Subshift σ)
    (n : ℕ) : StrictMono (fun k => iteratedImageCut σ hσ x k n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih => exact (strictMono_imageCut σ hσ _).comp ih

/-- Every child at any finite level belongs to exactly one original tile. -/
theorem existsUnique_iteratedImageParent (σ : Substitution) (hσ : Nonerasing σ)
    (x : Subshift σ) (n : ℕ) (c : ℤ) :
    ∃! k : ℤ, iteratedImageCut σ hσ x k n ≤ c ∧ c < iteratedImageCut σ hσ x (k+1) n := by
  have cover : ∀ d : ℤ, ∃ k : ℤ, iteratedImageCut σ hσ x k n ≤ d ∧
      d < iteratedImageCut σ hσ x (k+1) n := by
    induction n with
    | zero => exact fun d => ⟨d, le_rfl, by change d < d+1; omega⟩
    | succ n ih =>
      intro d
      let y := (inflatedRow σ hσ)^[n] x
      obtain ⟨r, ⟨hr, hr'⟩, _⟩ := existsUnique_imageParent σ hσ y.val d
      obtain ⟨k, hk, hk'⟩ := ih r
      have hs := (strictMono_imageCut σ hσ y.val).monotone
      exact ⟨k, (hs hk).trans hr, hr'.trans_le (hs (by omega))⟩
  obtain ⟨k, h₁, h₂⟩ := cover c
  refine ⟨k, ⟨h₁,h₂⟩, ?_⟩
  rintro j ⟨hj,hj'⟩
  have hs := strictMono_iteratedImageCut σ hσ x n
  have := hs.lt_iff_lt.mp (hj.trans_lt h₂)
  have := hs.lt_iff_lt.mp (h₁.trans_lt hj')
  omega

/-- The exact finite word read on the actual infinitely substituted row. -/
theorem block_iteratedInflatedRow (σ : Substitution) (hσ : Nonerasing σ)
    (x : Subshift σ) (k : ℤ) (m n : ℕ) :
    block ((inflatedRow σ hσ)^[n] x).val (iteratedImageCut σ hσ x k n)
        (iterWord σ n (block x.val k m)).length = iterWord σ n (block x.val k m) := by
  induction n with
  | zero => simp [iteratedImageCut, iterWord, block]
  | succ n ih =>
    have hh := block_inflateLetters σ hσ ((inflatedRow σ hσ)^[n] x).val
      (iteratedImageCut σ hσ x k n) (iterWord σ n (block x.val k m)).length
    rw [ih] at hh
    simpa only [Function.iterate_succ_apply', iteratedImageCut, iterWord, inflatedRow] using hh

theorem iteratedImageCut_add_length (σ : Substitution) (hσ : Nonerasing σ)
    (x : Subshift σ) (k : ℤ) (m n : ℕ) :
    iteratedImageCut σ hσ x (k+(m : ℤ)) n = iteratedImageCut σ hσ x k n +
      (iterWord σ n (block x.val k m)).length := by
  induction n with
  | zero => simp [iteratedImageCut, iterWord, block]
  | succ n ih =>
    simp only [iteratedImageCut, ih, imageCut_add_length, block_iteratedInflatedRow, iterWord]

/-- A parent boundary is a genuine child boundary at exactly β times its old
physical position, for every integer index and every suspension offset. -/
theorem nativeVertex_imageCut (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (x : Subshift σ) (s : ℝ) (k : ℤ) :
    nativeVertex σ ℓ (inflatedRow σ hσ x, β*s) (imageCut σ x.val k) =
      β * nativeVertex σ ℓ (x,s) k := by
  have hnext (j : ℤ) :
      nativeVertex σ ℓ (inflatedRow σ hσ x, β*s) (imageCut σ x.val (j+1)) =
        nativeVertex σ ℓ (inflatedRow σ hσ x, β*s) (imageCut σ x.val j) + β * ℓ (x.val j) := by
    rw [imageCut_succ, nativeVertex_block_length]
    change _ + physicalHeight ℓ (population
      (block (inflateLetters σ hσ x.val) (imageCut σ x.val j) (σ (x.val j)).length)) = _
    rw [block_inflateLetters_one, physicalHeight_imageLetter σ β ℓ hlen]
  induction k using Int.induction_on with
  | zero => simp [nativeVertex]
  | succ n ih => rw [hnext, ih, nativeVertex_succ, nativeVertexLabel_eq_symbol, mul_add]
  | pred n ih =>
    have hf := hnext (-(n : ℤ)-1)
    have hg := nativeVertex_succ σ ℓ (x,s) (-(n : ℤ)-1)
    rw [sub_add_cancel] at hf hg
    rw [nativeVertexLabel_eq_symbol] at hg
    rw [hf, hg, mul_add] at ih
    exact add_right_cancel ih

theorem nativeVertex_iteratedImageCut (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (x : Subshift σ) (s : ℝ)
    (k : ℤ) (n : ℕ) :
    nativeVertex σ ℓ ((inflatedRow σ hσ)^[n] x, β^n*s) (iteratedImageCut σ hσ x k n) =
      β^n * nativeVertex σ ℓ (x,s) k := by
  induction n with
  | zero => simp [iteratedImageCut]
  | succ n ih =>
    rw [Function.iterate_succ_apply', iteratedImageCut, pow_succ', mul_assoc,
      nativeVertex_imageCut σ β ℓ hσ hlen, ih, mul_assoc]

private theorem block_split_at_letter (x : ℤ → Letter) (k : ℤ) {r m : ℕ} (hr : r < m) :
    block x k m = block x k r ++ x (k+r) :: block x (k+r+1) (m-r-1) := by
  conv_lhs => rw [show m = r + (1+(m-r-1)) by omega, block_split, block_split]
  simp [block]

/-- Exact prefix positions of the native tiles in any half-open finite
block. Both its label and its left endpoint are tested in the quotient. -/
theorem hasNativeTile_in_block_iff (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (v : Subshift σ × ℝ) (k : ℤ) (m : ℕ) (i : Letter) (b : ℝ) :
    (HasNativeTile σ ℓ (Quot.mk (roofRelation σ ℓ) v) i b ∧
      b ∈ Ico (nativeVertex σ ℓ v k) (nativeVertex σ ℓ v (k+m))) ↔
    ∃ p q : Word, block v.1.val k m = p ++ i :: q ∧
      b = nativeVertex σ ℓ v k + physicalHeight ℓ (population p) := by
  rw [hasNativeTile_mk_iff σ ℓ hℓ]
  have hs := strictMono_nativeVertex σ ℓ hℓ v
  constructor
  · rintro ⟨⟨j,hj,hi⟩, hl, hr⟩
    rw [← hj] at hl hr
    have h₁ := hs.le_iff_le.mp hl
    have h₂ := hs.lt_iff_lt.mp hr
    let d := (j-k).toNat
    have hd : d < m := by dsimp [d]; omega
    have he : k + (d : ℤ) = j := by dsimp [d]; omega
    refine ⟨block v.1.val k d, block v.1.val (j+1) (m-d-1), ?_, ?_⟩
    · simpa only [he, hi] using block_split_at_letter v.1.val k hd
    · rw [← nativeVertex_block_length, he, hj]
  · rintro ⟨p,q,hw,hb⟩
    have hlen := congrArg List.length hw
    simp [block] at hlen
    have hr : p.length < m := by omega
    have hf := (block_split_at_letter v.1.val k hr).symm.trans hw
    obtain ⟨hp, ht⟩ := List.append_inj hf (by simp [block])
    have hpos := nativeVertex_block_length σ ℓ v k p.length
    rw [hp, ← hb] at hpos
    refine ⟨⟨_, hpos, (List.cons.inj ht).1⟩, ?_⟩
    rw [← hpos]
    exact ⟨hs.monotone (by omega), hs (by omega)⟩

/-- All and only the positioned children of a finite parent block. The
interval uses its actual native boundaries scaled by β^n. -/
theorem nativeInflation_block_tiles_iff (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (x : Subshift σ) (s : ℝ)
    (k : ℤ) (m n : ℕ) (i : Letter) (b : ℝ) :
    (HasNativeTile σ ℓ
        ((nativeInflation σ β ℓ hσ hlen)^[n] (Quot.mk (roofRelation σ ℓ) (x,s))) i b ∧
      b ∈ Ico (β^n * nativeVertex σ ℓ (x,s) k) (β^n * nativeVertex σ ℓ (x,s) (k+m))) ↔
    ∃ p q : Word, iterWord σ n (block x.val k m) = p ++ i :: q ∧
      b = β^n * nativeVertex σ ℓ (x,s) k + physicalHeight ℓ (population p) := by
  rw [iterate_nativeInflation_mk]
  have hright := nativeVertex_iteratedImageCut σ β ℓ hσ hlen x s (k+(m : ℤ)) n
  rw [iteratedImageCut_add_length] at hright
  have hh := hasNativeTile_in_block_iff σ ℓ hlen.1 ((inflatedRow σ hσ)^[n] x, β^n*s)
    (iteratedImageCut σ hσ x k n) (iterWord σ n (block x.val k m)).length i b
  simpa only [Prod.fst, block_iteratedInflatedRow, hright,
    nativeVertex_iteratedImageCut σ β ℓ hσ hlen] using hh


end Papers.pisot.Pisot.Native
