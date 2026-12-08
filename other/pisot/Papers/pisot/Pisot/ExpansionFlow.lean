/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ExpansionWords
public import Papers.pisot.Pisot.AlgebraNativeWindowCut

public section

/-! # Inflation of the native positive-length suspension

Each substituted parent word has physical length exactly β times the
original length. This identifies the two images of a roof seam.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry Set

theorem physicalHeight_imageLetter (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hlen : IsPerronLength σ β ℓ) (a : Letter) :
    physicalHeight ℓ (population (σ a)) = β * ℓ a := by
  simpa using physicalHeight_pushPopulation σ β ℓ hlen (step a)

/-- Reanchor a native representative after a finite block of tiles. -/
theorem suspension_rebase_block (σ : Substitution) (ℓ : Letter → ℝ) (x : Subshift σ)
    (s : ℝ) (n : ℕ) : Quot.mk (roofRelation σ ℓ) (x, s) =
      Quot.mk (roofRelation σ ℓ) (shiftBy σ (n : ℤ) x,
        s - physicalHeight ℓ (population (block x.val 0 n))) := by
  induction n with
  | zero => simp [block, population]
  | succ n ih =>
    apply ih.trans
    apply Quot.sound
    constructor
    · change shiftBy σ (n.succ : ℤ) x = shiftBy σ 1 (shiftBy σ (n : ℤ) x)
      rw [← shiftBy_add, Nat.cast_succ, add_comm]
    · change s - physicalHeight ℓ (population (block x.val 0 (n+1))) =
        s - physicalHeight ℓ (population (block x.val 0 n)) - roof ℓ (shiftBy σ n x)
      rw [block_split, population_append, map_add]
      simp [block, population, roof, shiftBy, sub_sub]

/-- One parent seam becomes precisely the successive child seams for its
image word. This is the compatibility needed for the native quotient. -/
theorem inflation_respects_roof (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) {v w : Subshift σ × ℝ}
    (h : roofRelation σ ℓ v w) :
    Quot.mk (roofRelation σ ℓ) (inflatedRow σ hσ v.1, β * v.2) =
      Quot.mk (roofRelation σ ℓ) (inflatedRow σ hσ w.1, β * w.2) := by
  rcases v with ⟨x,s⟩
  rcases w with ⟨y,t⟩
  obtain ⟨rfl, rfl⟩ : y = shift σ x ∧ t = s - roof ℓ x := h
  let L := (σ (x.val 0)).length
  have hcut : imageCut σ x.val 1 = (L : ℤ) := by
    simpa [L] using imageCut_succ σ x.val 0
  have hw : block (inflatedRow σ hσ x).val 0 L = σ (x.val 0) := by
    simpa [inflatedRow, L] using block_inflateLetters_one σ hσ x.val 0
  change Quot.mk (roofRelation σ ℓ) (inflatedRow σ hσ x, β*s) =
    Quot.mk _ (inflatedRow σ hσ (shiftBy σ 1 x), β * (s-roof ℓ x))
  rw [inflatedRow_shiftBy, hcut]
  have he := suspension_rebase_block σ ℓ (inflatedRow σ hσ x) (β*s) L
  rwa [hw, physicalHeight_imageLetter σ β ℓ hlen, ← mul_sub] at he

/-- On a representative, substitute the complete doubly infinite legal row
and multiply its physical offset by β. -/
@[expose] def nativeInflation (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hσ : Nonerasing σ)
    (hlen : IsPerronLength σ β ℓ) : C(Suspension σ ℓ, Suspension σ ℓ) where
  toFun := Quot.lift (fun v : Subshift σ × ℝ =>
    Quot.mk (roofRelation σ ℓ) (inflatedRow σ hσ v.1, β * v.2))
    (fun _ _ h => inflation_respects_roof σ β ℓ hσ hlen h)
  continuous_toFun := by
    apply (isOpenQuotientMap_nativeSuspension σ ℓ).isQuotientMap.continuous_iff.mpr
    exact (continuous_quot_mk (r := roofRelation σ ℓ)).comp
      (((continuous_inflatedRow σ hσ).comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd))

@[simp] theorem nativeInflation_mk (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (x : Subshift σ) (s : ℝ) :
    nativeInflation σ β ℓ hσ hlen (Quot.mk (roofRelation σ ℓ) (x,s)) =
      Quot.mk (roofRelation σ ℓ) (inflatedRow σ hσ x, β*s) := rfl

theorem nativeInflation_translate (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (t : ℝ) (T : Suspension σ ℓ) :
    nativeInflation σ β ℓ hσ hlen (translate σ ℓ t T) =
      translate σ ℓ (β*t) (nativeInflation σ β ℓ hσ hlen T) := by
  obtain ⟨⟨x,s⟩, rfl⟩ := Quot.exists_rep T
  change Quot.mk _ (inflatedRow σ hσ x, β*(s+t)) =
    Quot.mk _ (inflatedRow σ hσ x, β*s+β*t)
  rw [mul_add]

theorem iterate_nativeInflation_mk (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (n : ℕ) (x : Subshift σ) (s : ℝ) :
    (nativeInflation σ β ℓ hσ hlen)^[n] (Quot.mk (roofRelation σ ℓ) (x,s)) =
      Quot.mk (roofRelation σ ℓ) ((inflatedRow σ hσ)^[n] x, β^n*s) := by
  induction n with
  | zero => simp [id]; rfl
  | succ n ih =>
    calc
      _ = nativeInflation σ β ℓ hσ hlen
          ((nativeInflation σ β ℓ hσ hlen)^[n] (Quot.mk (roofRelation σ ℓ) (x,s))) :=
        Function.iterate_succ_apply' _ _ _
      _ = nativeInflation σ β ℓ hσ hlen
          (Quot.mk (roofRelation σ ℓ) ((inflatedRow σ hσ)^[n] x, β^n*s)) :=
        congrArg (nativeInflation σ β ℓ hσ hlen) ih
      _ = _ := by rw [nativeInflation_mk, Function.iterate_succ_apply', pow_succ', mul_assoc]

theorem iterate_nativeInflation_translate (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (n : ℕ) (t : ℝ) (T : Suspension σ ℓ) :
    (nativeInflation σ β ℓ hσ hlen)^[n] (translate σ ℓ t T) =
      translate σ ℓ (β^n*t) ((nativeInflation σ β ℓ hσ hlen)^[n] T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, nativeInflation_translate, Function.iterate_succ_apply',
      pow_succ', mul_assoc]

/-- Every native tiling has a substitution preimage. The compact image
contains all shifts of a substituted row at every offset, and those rows
are dense by primitivity. -/
theorem nativeInflation_surjective (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hβ : β ≠ 0) (hlen : IsPerronLength σ β ℓ) :
    Function.Surjective (nativeInflation σ β ℓ hprim.nonerasing hlen) := by
  let : CompactSpace (Suspension σ ℓ) := compactSpace_nativeSuspension σ ℓ hlen.1
  let : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := metrizableSpace_nativeSuspension σ
      ℓ hlen.1
  let Φ := nativeInflation σ β ℓ hprim.nonerasing hlen
  have hclosed : IsClosed (range Φ) := (isCompact_range Φ.continuous).isClosed
  intro T
  obtain ⟨⟨x,s⟩, rfl⟩ := Quot.exists_rep T
  let z := inflatedRow σ hprim.nonerasing x
  change Quot.mk (roofRelation σ ℓ) (x,s) ∈ range Φ
  apply (shift_denseRange_of_primitive σ hprim z).induction_on
    (p := fun y => Quot.mk (roofRelation σ ℓ) (y,s) ∈ range Φ) x
  · exact hclosed.preimage ((continuous_quot_mk (r := roofRelation σ ℓ)).comp
      (continuous_id.prodMk continuous_const))
  · intro n
    rw [shift_iterate_eq_shiftBy_nat]
    let d := physicalHeight ℓ (population (block z.val 0 n))
    refine ⟨Quot.mk (roofRelation σ ℓ) (x, (s+d)/β), ?_⟩
    change Quot.mk (roofRelation σ ℓ) (z, β*((s+d)/β)) = _
    rw [show β*((s+d)/β) = s+d by field_simp]
    simpa [d] using suspension_rebase_block σ ℓ z (s+d) n

/-- Continuity, surjectivity and exact time scaling under the hypotheses of
the finite-alphabet target, for the explicit substitution map above. -/
theorem nativeInflation_of_original (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ) :
    let Φ := nativeInflation σ β ℓ hprim.nonerasing hlen
    Continuous Φ ∧ Function.Surjective Φ ∧
      ∀ t T, Φ (translate σ ℓ t T) = translate σ ℓ (β*t) (Φ T) := by
  exact ⟨(nativeInflation σ β ℓ hprim.nonerasing hlen).continuous,
    nativeInflation_surjective σ β ℓ hprim (by linarith [hP.2.1]) hlen,
    nativeInflation_translate σ β ℓ hprim.nonerasing hlen⟩


end Papers.pisot.Pisot.Native
