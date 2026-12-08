/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralMinimal
import Mathlib.Tactic

public section

/-! Nonemptiness of the native two-sided legal subshift is obtained from
unbounded primitive superwords and a nested family of closed central cylinders. -/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set

theorem long_primitive_superword [Nat.AtLeastTwo AlphabetSize.card] (σ : Substitution)
    (hσ : IsPrimitive σ) (L : ℕ) :
    ∃ n a, L ≤ (iterWord σ n [a]).length := by
  obtain ⟨p, _, hp⟩ := primitive_superword_letters σ hσ
  have htwo (a : Letter) : 2 ≤ (iterWord σ p [a]).length := by
    have h0 := hp 0 a
    have h1 := hp 1 a
    cases he : iterWord σ p [a] with
    | nil => simp [he] at h0
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [he, List.mem_singleton] at h0 h1
        exact False.elim (letter_zero_ne_one (h0.trans h1.symm))
      | cons c more => simp
  have hdouble (w : Word) : 2 * w.length ≤ (iterWord σ p w).length := by
    rw [iterWord_eq_flatMap]
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.flatMap_cons, List.length_cons, List.length_append]
      have := htwo a
      omega
  have hgrowth (n : ℕ) : n+1 ≤ (iterWord σ (p*n) [0]).length := by
    induction n with
    | zero => simp [iterWord]
    | succ n ih =>
      rw [Nat.mul_succ, iterWord_add]
      have := hdouble (iterWord σ (p*n) [0])
      omega
  exact ⟨p*L, 0, (Nat.le_succ L).trans (hgrowth L)⟩

private theorem block_snoc (x : ℤ → Letter) (i : ℤ) (n : ℕ) :
    block x i (n + 1) = block x i n ++ [x (i + n)] := by simp [block, List.range_succ]

theorem block_split (x : ℤ → Letter) (i : ℤ) (n m : ℕ) :
    block x i (n+m) = block x i n ++ block x (i+n) m := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [Nat.add_succ, block_snoc, ih, block_snoc, List.append_assoc]
    simp [add_assoc]

theorem legal_subblock (σ : Substitution) (x : ℤ → Letter) (i : ℤ)
    {N a n : ℕ} (hw : LegalWord σ (block x i N)) (hfit : a + n ≤ N) :
    LegalWord σ (block x (i+a) n) := by
  obtain ⟨k, b, p, q, h⟩ := hw
  have he : N = a + (n + (N - (a+n))) := by omega
  rw [he, block_split, block_split] at h
  refine ⟨k, b, p ++ block x i a, block x (i+a+n) (N-(a+n)) ++ q, ?_⟩
  simpa only [List.append_assoc] using h

private theorem centered_block_witness (w : Word) (k : ℤ) (l : ℕ) (h : l ≤ w.length) :
    ∃ x : ℤ → Letter, block x k l = w.take l := by
  let x : ℤ → Letter := fun t ↦ w.getD (t-k).toNat 0
  refine ⟨x, ?_⟩
  induction l with
  | zero => simp [block]
  | succ l ih =>
    have hl : l < w.length := h
    rw [block_snoc, ih hl.le, List.take_succ_eq_append_getElem hl]
    simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

private theorem legal_block_closed (σ : Substitution) (k : ℤ) (n : ℕ) :
    IsClosed {x : ℤ → Letter | LegalWord σ (block x k n)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬ LegalWord σ (block x k n) at hx
  let U : Set (ℤ → Letter) := {y | ∀ j : Fin n, y (k + (j.val : ℤ)) = x (k + (j.val : ℤ))}
  refine ⟨U, ?_, ?_, fun _ ↦ rfl⟩
  · intro y hy hlegal
    exact hx (by rw [← block_congr y x k n hy]; exact hlegal)
  · change IsOpen {y : ℤ → Letter | ∀ j : Fin n, y (k + (j.val : ℤ)) = x (k + (j.val : ℤ))}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    let ev : (ℤ → Letter) → Letter := fun y ↦ y (k + (j.val : ℤ))
    have hev : Continuous ev := continuous_apply _
    exact (isOpen_discrete ({x (k + (j.val : ℤ))} : Set Letter)).preimage hev

theorem nativeSubshift_nonempty_of_primitive [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (hσ : IsPrimitive σ) :
    Nonempty (Subshift σ) := by
  classical
  let C (n : ℕ) : Set (ℤ → Letter) := {x | LegalWord σ (block x (-(n : ℤ)) (2*n+1))}
  have hclosed (n : ℕ) : IsClosed (C n) := legal_block_closed σ _ _
  have hne (n : ℕ) : (C n).Nonempty := by
    obtain ⟨k, a, hk⟩ := long_primitive_superword σ hσ (2*n+1)
    obtain ⟨x, hx⟩ := centered_block_witness (iterWord σ k [a]) (-(n : ℤ)) (2*n+1) hk
    refine ⟨x, ?_⟩
    change LegalWord σ (block x (-(n : ℤ)) (2*n+1))
    rw [hx]
    exact ⟨k, a, [], (iterWord σ k [a]).drop (2*n+1), by simp⟩
  have hnest (n : ℕ) : C (n+1) ⊆ C n := by
    intro x hx
    have hs := legal_subblock σ x (-((n+1 : ℕ) : ℤ)) (a := 1) (n := 2*n+1)
      (show LegalWord σ (block x (-((n+1 : ℕ) : ℤ)) (2*(n+1)+1)) from hx) (by omega)
    have hi : -((n+1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = -(n : ℤ) := by omega
    rw [hi] at hs
    exact hs
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hnest hne (hclosed 0).isCompact hclosed
  refine ⟨x, fun k l ↦ ?_⟩
  let n := k.natAbs + l
  let a := (k+n).toNat
  have hkn : 0 ≤ k+(n : ℤ) := by dsimp [n]; omega
  have ha : (a : ℤ) = k+(n : ℤ) := Int.toNat_of_nonneg hkn
  have hfit : a + l ≤ 2*n+1 := by dsimp [a, n] at *; omega
  have hs := legal_subblock σ x (-(n : ℤ)) (show LegalWord σ (block x (-(n : ℤ)) (2*n+1)) from
    Set.mem_iInter.mp hx n) hfit
  have hi : -(n : ℤ) + (a : ℤ) = k := by omega
  rwa [hi] at hs

end Papers.pisot.Pisot.Native
