/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeNonempty
public import Papers.pisot.Pisot.NativePerronExistence

public section

/-! Nonperiodicity of the original native shift follows from exact population
identities of repeated period blocks, without an ergodic frequency input. -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped BigOperators

theorem legalWord_substitute (σ : Substitution) (w : Word) (hw : LegalWord σ w) :
    LegalWord σ (substitute σ w) := by
  obtain ⟨n, a, p, q, he⟩ := hw
  refine ⟨n+1, a, substitute σ p, substitute σ q, ?_⟩
  simp [iterWord, he, substitute]

theorem legal_word_occurs_in_native_row (σ : Substitution) (hσ : IsPrimitive σ)
    (x : Subshift σ) (w : Word) (hw : LegalWord σ w) :
    ∃ k : ℕ, block x.val (k : ℤ) w.length = w := by
  obtain ⟨R, hR⟩ := primitive_uniform_recurrence σ hσ hw
  have hlen : (block x.val 0 R).length = R := by simp [block]
  have hin := hR (block x.val 0 R) (x.property 0 R) hlen.ge
  obtain ⟨k, hk, hmatch⟩ := List.infix_iff_getElem?.mp hin
  refine ⟨k, ?_⟩
  apply List.ext_getElem
  · simp [block]
  · intro j _ hj
    have h := hmatch j hj
    rw [List.getElem?_eq_getElem (by omega)] at h
    have h' := Option.some.inj h
    simpa [block, ← List.map_eq_flatMap, add_comm] using h'

/-- Any period-length block has the same population, even when its starting
phase is changed by one letter. -/
theorem periodic_population_shift_one (x : ℤ → Letter) (p : ℕ)
    (hper : ∀ i : ℤ, x (i + (p : ℤ)) = x i) (k : ℤ) :
    population (block x (k+1) p) = population (block x k p) := by
  have hone (j : ℤ) : block x j 1 = [x j] := by simp [block]
  have hl := block_split x k 1 p
  have hr := block_split x k p 1
  rw [Nat.add_comm 1 p] at hl
  have h := congrArg population (hl.symm.trans hr)
  simp only [population_append, hone, population, add_zero, Nat.cast_one, hper] at h
  exact add_left_cancel (h.trans (add_comm _ _))

/-- Absolute population of a multiple of a period, from any integer phase. -/
theorem periodic_population_multiple (x : ℤ → Letter) (p : ℕ)
    (hper : ∀ i : ℤ, x (i + (p : ℤ)) = x i) (k : ℤ) (L : ℕ) :
    population (block x k (p*L)) = L • population (block x 0 p) := by
  have hphase (j : ℤ) : population (block x j p) = population (block x 0 p) := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (periodic_population_shift_one x p hper _).trans ih
    | pred n ih =>
      have he := periodic_population_shift_one x p hper (-(n : ℤ) - 1)
      simp only [sub_add_cancel] at he
      exact he.symm.trans ih
  induction L with
  | zero => simp [block, population]
  | succ n ih =>
    rw [Nat.mul_succ, block_split, population_append, ih, hphase (k + ↑(p*n)), succ_nsmul]

theorem population_total (w : Word) : (∑ i, population w i) = (w.length : ℤ) := by
  induction w with
  | nil => simp [population]
  | cons a w ih =>
    simp [population, step, Pi.single_apply, Finset.sum_add_distrib, ih, add_comm]

theorem physicalHeight_population_positive (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (w : Word) (hw : w ≠ []) : 0 < physicalHeight ℓ (population w) := by
  have hn (v : Word) : 0 ≤ physicalHeight ℓ (population v) := by
    induction v with
    | nil => simp [population]
    | cons a v ih => simpa [population] using add_nonneg (hℓ a).le ih
  cases w with
  | nil => exact (hw rfl).elim
  | cons a v => simpa [population] using add_pos_of_pos_of_nonneg (hℓ a) (hn v)

/-- No native row can have a positive combinatorial period. Substituting
p consecutive copies of a p-period gives a legal word; its population must
agree exactly with the count from any occurrence in the original row. -/
theorem native_shift_no_positive_period [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ)
    (hσ : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (x : Subshift σ) (p : ℕ) (hp : 0 < p) :
    shiftBy σ (p : ℤ) x ≠ x := by
  intro hfix
  have hper (k : ℤ) : x.val (k + (p : ℤ)) = x.val k := by
    have he := congrArg (fun y : Subshift σ ↦ y.val k) hfix
    change x.val ((p : ℤ) + k) = x.val k at he
    simpa [add_comm] using he
  let w := block x.val 0 p
  let W := substitute σ (block x.val 0 (p*p))
  let L := (substitute σ w).length
  have hw : w ≠ [] := by
    intro he
    have hi := congrArg List.length he
    simp [w, block, hp.ne'] at hi
  have hm : population W = p • population (substitute σ w) := by
    rw [show W = substitute σ (block x.val 0 (p*p)) from rfl, population_substitute,
      periodic_population_multiple x.val p hper 0 p, map_nsmul, population_substitute]
  have hL : W.length = p*L := by
    have he := congrArg (fun u : Population ↦ ∑ i, u i) hm
    change (∑ i, population W i) = ∑ i, (p • population (substitute σ w)) i at he
    simp only [Pi.smul_apply, nsmul_eq_mul, ← Finset.mul_sum, population_total] at he
    exact_mod_cast he
  obtain ⟨k, hk⟩ := legal_word_occurs_in_native_row σ hσ x W
    (legalWord_substitute σ _ (x.property 0 (p*p)))
  rw [hL] at hk
  have hres := periodic_population_multiple x.val p hper (k : ℤ) L
  rw [hk] at hres
  have hv : p • pushPopulation σ (population w) = L • population w := by
    rw [← population_substitute, ← hm]
    exact hres
  obtain ⟨ℓ, hℓ⟩ := exists_native_perron_length σ β hσ hP
  have hab := congrArg (physicalHeight ℓ) hv
  change physicalHeight ℓ (p • pushPopulation σ (population w)) =
    physicalHeight ℓ (L • population w) at hab
  rw [map_nsmul, map_nsmul, physicalHeight_pushPopulation σ β ℓ hℓ] at hab
  simp only [nsmul_eq_mul] at hab
  have hlen := physicalHeight_population_positive ℓ hℓ.1 w hw
  have hcancel : (p : ℝ) * β = (L : ℝ) := by
    apply mul_right_cancel₀ hlen.ne'
    simpa [mul_assoc] using hab
  let q : ℚ := (L : ℚ) / p
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hrat : β = (q : ℝ) := by
    dsimp [q]
    push_cast
    apply (eq_div_iff hpR).mpr
    simpa only [mul_comm] using hcancel
  exact native_pisot_root_ne_rat σ β hP q hrat

end Papers.pisot.Pisot.Native
