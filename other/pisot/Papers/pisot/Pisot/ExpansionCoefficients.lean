/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ExpansionDescendants

public section

/-! # Native inflated tiles and finite Laurent coefficients

The quotient tile predicate describes every descendant of every parent.
On a registered finite parent block the Laurent coefficient equals the
indicator of the corresponding actual tile in the scaled half-open cut.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry Set

/-- The full tile set of the iterated image, including its physical
positions, is the union of the actual iterated words of the parent tiles. -/
theorem hasNativeTile_iterate_nativeInflation_iff (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (T : Suspension σ ℓ)
    (n : ℕ) (i : Letter) (b : ℝ) :
    HasNativeTile σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] T) i b ↔
      ∃ (a : Letter) (s : ℝ) (p q : Word), HasNativeTile σ ℓ T a s ∧
        iterWord σ n [a] = p ++ i :: q ∧
        b = β^n * s + physicalHeight ℓ (population p) := by
  obtain ⟨⟨x,t⟩,rfl⟩ := Quot.exists_rep T
  have one (k : ℤ) : block x.val k 1 = [x.val k] := by simp [block]
  constructor
  · intro hchild
    have hh := hchild
    rw [iterate_nativeInflation_mk, hasNativeTile_mk_iff σ ℓ hlen.1] at hh
    obtain ⟨c,hc,_⟩ := hh
    obtain ⟨k, ⟨hl,hr⟩, _⟩ := existsUnique_iteratedImageParent σ hσ x n c
    have hs := strictMono_nativeVertex σ ℓ hlen.1 ((inflatedRow σ hσ)^[n] x, β^n*t)
    have hleft := hs.monotone hl
    have hright := hs hr
    rw [hc, nativeVertex_iteratedImageCut σ β ℓ hσ hlen] at hleft hright
    have hp := (nativeInflation_block_tiles_iff σ β ℓ hσ hlen x t k 1 n i b).mp
      ⟨hchild,hleft,by simpa only [Nat.cast_one] using hright⟩
    rw [one] at hp
    obtain ⟨p,q,hword,hpos⟩ := hp
    exact ⟨x.val k, nativeVertex σ ℓ (x,t) k, p, q,
      (hasNativeTile_mk_iff σ ℓ hlen.1 _ _ _).mpr ⟨k,rfl,rfl⟩, hword, hpos⟩
  · rintro ⟨a,s,p,q,htile,hw,hb⟩
    obtain ⟨k, hk, ha⟩ := (hasNativeTile_mk_iff σ ℓ hlen.1 (x,t) a s).mp htile
    apply ((nativeInflation_block_tiles_iff σ β ℓ hσ hlen x t k 1 n i b).mpr ?_).1
    refine ⟨p,q,?_,?_⟩
    · rw [one, ha, hw]
    · rwa [hk]

/-- A coefficient of the iterated chain is nonzero precisely when the actual
inflated native tiling has the requested labeled start in the registered
block. The arbitrary grid origin `u` is retained on both sides. -/
theorem iterate_wordChain_coeff_ne_zero_iff_nativeTile (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) (x : Subshift σ) (t : ℝ) (k : ℤ) (m n : ℕ)
    (u v : Population) (i : Letter) :
    let b := β^n * (nativeVertex σ ℓ (x,t) k - physicalHeight ℓ u) + physicalHeight ℓ v
    ((edgeSubstitution σ)^[n] (wordChain u (block x.val k m)) i).coeff v ≠ 0 ↔
      HasNativeTile σ ℓ
        ((nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (Quot.mk (roofRelation σ ℓ) (x,t))) i b ∧
      b ∈ Ico (β^n * nativeVertex σ ℓ (x,t) k) (β^n * nativeVertex σ ℓ (x,t) (k+m)) := by
  dsimp only
  rw [iterate_wordChain_coeff_ne_zero_iff, nativeInflation_block_tiles_iff]
  constructor
  · rintro ⟨p,q,hw,hv⟩
    refine ⟨p,q,hw,?_⟩
    rw [hv, map_add, physicalHeight_iterate_pushPopulation σ β ℓ hlen]
    ring
  · rintro ⟨p,q,hw,hb⟩
    refine ⟨p,q,hw,physicalHeight_injective σ β ℓ hP hlen ?_⟩
    rw [map_add, physicalHeight_iterate_pushPopulation σ β ℓ hlen]
    linear_combination hb

open Classical in
/-- Exact multiplicity for one native row at every finite depth. The right
boundary belongs to the next block, including when the parent block is empty. -/
theorem iterate_wordChain_coeff_nativeTile (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) (x : Subshift σ) (t : ℝ) (k : ℤ) (m n : ℕ)
    (u v : Population) (i : Letter) :
    let b := β^n * (nativeVertex σ ℓ (x,t) k - physicalHeight ℓ u) + physicalHeight ℓ v
    ((edgeSubstitution σ)^[n] (wordChain u (block x.val k m)) i).coeff v =
      if HasNativeTile σ ℓ
          ((nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (Quot.mk (roofRelation σ ℓ)
              (x,t))) i b ∧
          b ∈ Ico (β^n * nativeVertex σ ℓ (x,t) k) (β^n * nativeVertex σ ℓ (x,t) (k+m))
      then 1 else 0 := by
  dsimp only
  have hh := iterate_wordChain_coeff_ne_zero_iff_nativeTile σ β ℓ hprim hP hlen x t k m n u v i
  split_ifs with h
  · have hn := hh.mpr h
    rw [iterate_edgeSubstitution_wordChain, wordChain_coeff_indicator] at hn ⊢
    split <;> simp_all
  · exact not_ne_iff.mp (fun hn => h (hh.mp hn))


end Papers.pisot.Pisot.Native
