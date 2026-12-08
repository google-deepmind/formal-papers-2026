/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeAperiodic
public import Mathlib.Order.Int.LeastGreatest

public section

/-! # Substitution of an anchored bi-infinite legal word

The child with index zero begins the image of parent zero. Signed cumulative
image lengths partition the entire integer line, including the negative tail.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Filter Topology
open scoped BigOperators

/-- Every parent contributes at least one child. -/
def Nonerasing (σ : Substitution) : Prop := ∀ a, 0 < (σ a).length

theorem IsPrimitive.nonerasing {σ : Substitution} (hσ : IsPrimitive σ) : Nonerasing σ := by
  obtain ⟨n, hn, hall⟩ := primitive_superword_letters σ hσ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro a
  by_contra! hempty
  have he : σ a = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hempty)
  have h := hall a a
  rw [show m.succ = 1 + m by omega, iterWord_add] at h
  have hone : iterWord σ 1 [a] = [] := by simp [iterWord, substitute, he]
  rw [hone, iterWord_eq_flatMap] at h
  simp at h

/-- The integer index of the first child of parent `k`. -/
def imageCut (σ : Substitution) (x : ℤ → Letter) : ℤ → ℤ
  | .ofNat n => ∑ j ∈ Finset.range n, ((σ (x (j : ℤ))).length : ℤ)
  | .negSucc n => -(∑ j ∈ Finset.range (n + 1), ((σ (x (Int.negSucc j))).length : ℤ))

@[simp] theorem imageCut_zero (σ : Substitution) (x : ℤ → Letter) : imageCut σ x 0 = 0 := by
  simp [imageCut]

theorem imageCut_succ (σ : Substitution) (x : ℤ → Letter) (k : ℤ) :
    imageCut σ x (k + 1) = imageCut σ x k + (σ (x k)).length := by
  cases k with
  | ofNat n =>
    change (∑ j ∈ Finset.range (n+1), _) = (∑ j ∈ Finset.range n, _) + _
    rw [Finset.sum_range_succ]
    rfl
  | negSucc n =>
    cases n with
    | zero => simp [imageCut]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      simp only [imageCut, Finset.sum_range_succ (n := n+1)]
      abel

theorem strictMono_imageCut (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter) :
    StrictMono (imageCut σ x) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [imageCut_succ]
  exact lt_add_of_pos_right _ (by exact_mod_cast hσ (x k))

/-- The first and last boundaries of a finite parent block enclose exactly
the word obtained by applying the substitution to that block. -/
theorem imageCut_add_length (σ : Substitution) (x : ℤ → Letter) (j : ℤ) (n : ℕ) :
    imageCut σ x (j + (n : ℤ)) = imageCut σ x j + (substitute σ (block x j n)).length := by
  induction n with
  | zero => simp [block, substitute]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, imageCut_succ, ih, block_split]
    simp [block, substitute, add_assoc]

theorem imageCut_growth (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter) (j : ℤ)
    (n : ℕ) : imageCut σ x j + n ≤ imageCut σ x (j + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc j, imageCut_succ]
    have := hσ (x (j + n))
    omega

/-- Each child index lies in exactly one half-open parent interval. -/
theorem existsUnique_imageParent (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    (c : ℤ) : ∃! j : ℤ, imageCut σ x j ≤ c ∧ c < imageCut σ x (j + 1) := by
  let N := c.natAbs + 1
  have hlo := imageCut_growth σ hσ x (-(N : ℤ)) N
  have hhi := imageCut_growth σ hσ x 0 N
  simp only [neg_add_cancel, imageCut_zero, zero_add] at hlo hhi
  have hs := strictMono_imageCut σ hσ x
  have hl : imageCut σ x (-(N : ℤ)) ≤ c := by dsimp [N] at *; omega
  have hr : c < imageCut σ x N := by dsimp [N] at *; omega
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k => imageCut σ x k ≤ c)
    ⟨(N : ℤ), fun k hk => (hs.lt_iff_lt.mp (hk.trans_lt hr)).le⟩ ⟨_, hl⟩
  refine ⟨j, ⟨hj, ?_⟩, ?_⟩
  · by_contra! h
    have := hmax (j + 1) h
    omega
  · rintro k ⟨hk, hk'⟩
    have := hmax k hk
    have := hs.lt_iff_lt.mp (hj.trans_lt hk')
    omega

/-- Index of the parent letter whose substituted word contains output position `c`. -/
noncomputable def imageParent (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    (c : ℤ) : ℤ := (existsUnique_imageParent σ hσ x c).choose

theorem imageParent_bounds (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    (c : ℤ) : imageCut σ x (imageParent σ hσ x c) ≤ c ∧
      c < imageCut σ x (imageParent σ hσ x c + 1) :=
  (existsUnique_imageParent σ hσ x c).choose_spec.1

/-- Read the actual child in its parent's substitution word. -/
noncomputable def inflateLetters (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    (c : ℤ) : Letter :=
  let j := imageParent σ hσ x c
  (σ (x j)).getD (c - imageCut σ x j).toNat 0

theorem inflateLetters_of_bounds (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    {c j : ℤ} (hl : imageCut σ x j ≤ c) (hr : c < imageCut σ x (j + 1)) :
    inflateLetters σ hσ x c = (σ (x j)).getD (c - imageCut σ x j).toNat 0 := by
  have h : j = imageParent σ hσ x c := (existsUnique_imageParent σ hσ x c).choose_spec.2 j ⟨hl, hr⟩
  simp [inflateLetters, ← h]

theorem inflateLetters_at (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    (j : ℤ) (r : ℕ) (hr : r < (σ (x j)).length) :
    inflateLetters σ hσ x (imageCut σ x j + r) = (σ (x j))[r] := by
  rw [inflateLetters_of_bounds σ hσ x (j := j) (by omega)
    (by rw [imageCut_succ]; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

theorem block_inflateLetters_one (σ : Substitution) (hσ : Nonerasing σ)
    (x : ℤ → Letter) (j : ℤ) :
    block (inflateLetters σ hσ x) (imageCut σ x j) (σ (x j)).length = σ (x j) := by
  apply List.ext_getElem
  · simp [block]
  · intro r _ hr
    simpa [block, ← List.map_eq_flatMap] using inflateLetters_at σ hσ x j r hr

theorem block_inflateLetters (σ : Substitution) (hσ : Nonerasing σ) (x : ℤ → Letter)
    (j : ℤ) (n : ℕ) :
    block (inflateLetters σ hσ x) (imageCut σ x j) (substitute σ (block x j n)).length =
      substitute σ (block x j n) := by
  induction n with
  | zero => simp [block, substitute]
  | succ n ih =>
    have he : substitute σ (block x j (n+1)) = substitute σ (block x j n) ++ σ (x (j+n)) := by
      rw [block_split]
      simp [substitute, block]
    rw [he, List.length_append, block_split, ih, ← imageCut_add_length, block_inflateLetters_one]

/-- The substituted bi-infinite word belongs to the original native legal
subshift. Arbitrarily placed child windows lie inside images of legal blocks. -/
@[expose] noncomputable def inflatedRow (σ : Substitution) (hσ : Nonerasing σ) (x : Subshift σ) :
    Subshift σ := ⟨inflateLetters σ hσ x.val, by
  intro c n
  let j := imageParent σ hσ x.val c
  let d := (c - imageCut σ x.val j).toNat
  have hj : imageCut σ x.val j ≤ c := (imageParent_bounds σ hσ x.val c).1
  have hc : imageCut σ x.val j + (d : ℤ) = c := by dsimp [d]; omega
  let w := substitute σ (block x.val j (d+n))
  have hw : LegalWord σ (block (inflateLetters σ hσ x.val) (imageCut σ x.val j) w.length) := by
    rw [block_inflateLetters]
    exact legalWord_substitute σ _ (x.property j _)
  have hlen := imageCut_growth σ hσ x.val j (d+n)
  rw [imageCut_add_length] at hlen
  rw [← hc]
  exact legal_subblock σ _ _ hw (by dsimp [w]; omega)⟩

theorem imageCut_rebase (σ : Substitution) (x : ℤ → Letter) (a k : ℤ) :
    imageCut σ (fun i => x (a+i)) k = imageCut σ x (a+k) - imageCut σ x a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [imageCut_succ, ← add_assoc, imageCut_succ, ih]; ring
  | pred n ih =>
    have h := imageCut_succ σ (fun i => x (a+i)) (-(n : ℤ)-1)
    have g := imageCut_succ σ x (a+(-(n : ℤ)-1))
    simp only [sub_add_cancel] at h
    rw [show a + (-(n : ℤ)-1) + 1 = a + -(n : ℤ) by ring] at g
    omega

/-- Changing the parent anchor reindexes the child row by the signed
cumulative image length of that anchor. -/
theorem inflatedRow_shiftBy (σ : Substitution) (hσ : Nonerasing σ) (x : Subshift σ) (a : ℤ) :
    inflatedRow σ hσ (shiftBy σ a x) = shiftBy σ (imageCut σ x.val a) (inflatedRow σ hσ x) := by
  apply Subtype.ext
  funext c
  let y := fun i => x.val (a+i)
  let j := imageParent σ hσ y c
  obtain ⟨hl, hr⟩ := imageParent_bounds σ hσ y c
  change imageCut σ y j ≤ c at hl
  change c < imageCut σ y (j + 1) at hr
  change inflateLetters σ hσ y c = inflateLetters σ hσ x.val (imageCut σ x.val a + c)
  rw [inflateLetters_of_bounds σ hσ y hl hr]
  simp only [y, imageCut_rebase, ← add_assoc a j] at hl hr ⊢
  rw [inflateLetters_of_bounds σ hσ x.val (j := a+j) (by omega) (by omega)]
  congr 2
  omega

theorem continuous_imageCut (σ : Substitution) (k : ℤ) :
    Continuous (fun x : ℤ → Letter => imageCut σ x k) := by
  cases k with
  | ofNat n =>
    apply continuous_finsetSum
    intro j _
    exact (continuous_of_discreteTopology (f := fun a : Letter => ((σ a).length : ℤ))).comp
      (continuous_apply _)
  | negSucc n =>
    apply Continuous.neg
    apply continuous_finsetSum
    intro j _
    exact (continuous_of_discreteTopology (f := fun a : Letter => ((σ a).length : ℤ))).comp
      (continuous_apply _)

theorem continuous_inflatedRow (σ : Substitution) (hσ : Nonerasing σ) :
    Continuous (inflatedRow σ hσ) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro c
  apply continuous_iff_continuousAt.mpr
  intro x
  let j := imageParent σ hσ x.val c
  have hcut (k : ℤ) : ∀ᶠ y : Subshift σ in 𝓝 x, imageCut σ y.val k = imageCut σ x.val k := by
    have h : Tendsto (fun y : Subshift σ => imageCut σ y.val k) (𝓝 x) (𝓝 (imageCut σ x.val k)) :=
      ((continuous_imageCut σ k).comp continuous_subtype_val).continuousAt
    rwa [nhds_discrete ℤ, tendsto_pure] at h
  have hletter : ∀ᶠ y : Subshift σ in 𝓝 x, y.val j = x.val j := by
    have h : Tendsto (fun y : Subshift σ => y.val j) (𝓝 x) (𝓝 (x.val j)) :=
      ((continuous_apply j).comp continuous_subtype_val).continuousAt
    rwa [nhds_discrete Letter, tendsto_pure] at h
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hcut j, hcut (j + 1), hletter] with y hl hr ha
  obtain ⟨h₁, h₂⟩ := imageParent_bounds σ hσ x.val c
  change imageCut σ x.val j ≤ c at h₁
  change c < imageCut σ x.val (j + 1) at h₂
  rw [inflateLetters_of_bounds σ hσ y.val (j := j) (hl ▸ h₁) (hr ▸ h₂),
    inflateLetters_of_bounds σ hσ x.val h₁ h₂, hl, ha]


end Papers.pisot.Pisot.Native
