/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.TargetDynamics
public import Papers.pisot.Pisot.NativeFast
public import Mathlib.Data.List.Infix
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

public section

/-! # Uniform recurrence and minimality of the native legal shift

A positive incidence power puts every letter in every superword at one fixed
level. Consequently each legal word occurs in every superword at a suitable
level and every sufficiently long legal word contains it.
-/

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Filter Topology
open scoped BigOperators

theorem legalWord_iff_infix (σ : Substitution) (w : Word) :
    LegalWord σ w ↔ ∃ n a, w <:+: iterWord σ n [a] := by
  unfold LegalWord List.IsInfix
  constructor <;> rintro ⟨n, a, p, q, h⟩ <;> exact ⟨n, a, p, q, h.symm⟩

theorem iterWord_add (σ : Substitution) (n m : ℕ) (w : Word) :
    iterWord σ (n + m) w = iterWord σ m (iterWord σ n w) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (substitute σ) ih

theorem iterWord_eq_flatMap (σ : Substitution) (n : ℕ) (w : Word) :
    iterWord σ n w = w.flatMap (fun a => iterWord σ n [a]) := by
  induction w with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [iterWord, substitute] using congrArg (substitute σ) ih
  | cons a w ih =>
    change iterWord σ n ([a] ++ w) = _; rw [iterWord_append, ih]; rfl

theorem primitive_superword_letters (σ : Substitution) (hσ : IsPrimitive σ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i j : Letter, i ∈ iterWord σ n [j] := by
  obtain ⟨n, hn, hp⟩ := hσ
  refine ⟨n, hn, fun i j => ?_⟩
  have hm (k : ℕ) (v : Population) :
      (pushPopulation σ)^[k] v = ((incidence σ)^k).mulVec v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec]; rfl
  have h := congrFun (population_iterWord σ n [j]) i
  rw [hm, show population [j] = Pi.single j 1 by simp [population, step],
    Matrix.mulVec_single_one, population_apply_count] at h
  apply List.count_pos_iff.mp
  exact_mod_cast (show (0 : ℤ) < ((iterWord σ n [j]).count i : ℤ) from h.symm ▸ hp i j)

theorem legalWord_in_every_superword (σ : Substitution) (hσ : IsPrimitive σ)
    {w : Word} (hw : LegalWord σ w) :
    ∃ n, ∀ a : Letter, w <:+: iterWord σ n [a] := by
  obtain ⟨m, b, hb⟩ := (legalWord_iff_infix σ w).mp hw
  obtain ⟨p, _, hp⟩ := primitive_superword_letters σ hσ
  refine ⟨p + m, fun a => ?_⟩
  have h := ((List.singleton_infix_iff _ _).mpr (hp b a)).flatMap (fun c => iterWord σ m [c])
  rw [iterWord_add, iterWord_eq_flatMap σ m (iterWord σ p [a])]
  exact hb.trans (by simpa using h)

/-- An interval longer than twice the maximum piece length in a concatenation
contains a whole piece. -/
private theorem exists_piece_in_long_factor (f : Letter → Word) (B : ℕ)
    (hb : ∀ a, (f a).length ≤ B) (t v : Word) (hv : v <:+: t.flatMap f)
    (hlen : 2 * B < v.length) : ∃ a, f a <:+: v := by
  induction t with
  | nil =>
    have h := hv.length_le
    change v.length ≤ 0 at h
    omega
  | cons a t ih =>
    rw [List.flatMap_cons, List.infix_append_iff] at hv
    rcases hv with h | h | ⟨u, z, rfl, hu, hz⟩
    · have := h.length_le; have := hb a; omega
    · exact ih h
    · have hu' := hu.length_le.trans (hb a)
      rw [List.length_append] at hlen
      cases t with
      | nil =>
        have h := hz.length_le
        change z.length ≤ 0 at h
        omega
      | cons b t =>
        have hpre : f b <+: z := List.prefix_of_prefix_length_le
          (List.prefix_append (f b) (t.flatMap f)) hz (by have := hb b; omega)
        exact ⟨b, hpre.isInfix.trans (List.suffix_append u z).isInfix⟩

/-- Uniform recurrence in the finite language, including legal words whose
witness initially has small substitution depth. -/
theorem primitive_uniform_recurrence (σ : Substitution) (hσ : IsPrimitive σ)
    {w : Word} (hw : LegalWord σ w) :
    ∃ R : ℕ, ∀ v : Word, LegalWord σ v → R ≤ v.length → w <:+: v := by
  obtain ⟨m, hm⟩ := legalWord_in_every_superword σ hσ hw
  let B (n : ℕ) := ∑ a : Letter, (iterWord σ n [a]).length
  have hb (n : ℕ) (a : Letter) : (iterWord σ n [a]).length ≤ B n :=
    Finset.single_le_sum (f := fun b : Letter => (iterWord σ n [b]).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  let small := ∑ i ∈ Finset.range m, B i
  refine ⟨small + 2 * B m + 1, ?_⟩
  intro v hv hlen
  obtain ⟨k, a, hav⟩ := (legalWord_iff_infix σ v).mp hv
  have hkm : m ≤ k := by
    by_contra! h
    have hsmall : B k ≤ small := Finset.single_le_sum
      (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    have := (hav.length_le.trans (hb k a)).trans hsmall
    omega
  have heq : k = (k-m) + m := by omega
  rw [heq, iterWord_add, iterWord_eq_flatMap σ m] at hav
  obtain ⟨b, hvb⟩ := exists_piece_in_long_factor _ (B m) (hb m) _ _ hav (by omega)
  exact (hm b).trans hvb

/-- Each primitive power contains both 0 and 1, hence at least doubles the
length of every word. In particular there are arbitrarily long superwords. -/
theorem primitive_long_superwords
    [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (hσ : IsPrimitive σ) (a : Letter) :
    ∀ N : ℕ, ∃ n, N ≤ (iterWord σ n [a]).length := by
  obtain ⟨p, _, hp⟩ := primitive_superword_letters σ hσ
  have htwo (b : Letter) : 2 ≤ (iterWord σ p [b]).length := by
    have h₀ := hp 0 b
    have h₁ := hp 1 b
    cases h : iterWord σ p [b] with
    | nil => simp [h] at h₀
    | cons c v =>
      cases v with
      | nil =>
        simp [h] at h₀ h₁
        exact False.elim (letter_zero_ne_one (h₀.trans h₁.symm))
      | cons d v => simp
  have grow (w : Word) : 2 * w.length ≤ (iterWord σ p w).length := by
    rw [iterWord_eq_flatMap]
    induction w with
    | nil => simp
    | cons b w ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := htwo b
      omega
  have lower (N : ℕ) : N + 1 ≤ (iterWord σ (N*p) [a]).length := by
    induction N with
    | zero => simp [iterWord]
    | succ N ih =>
      rw [Nat.succ_mul, iterWord_add]
      have := grow (iterWord σ (N*p) [a])
      omega
  exact fun N => ⟨N*p, (Nat.le_succ _).trans (lower N)⟩

private theorem block_length (x : ℤ → Letter) (k : ℤ) (n : ℕ) :
    (block x k n).length = n := by simp [block]

private theorem block_getElem (x : ℤ → Letter) (k : ℤ) (n j : ℕ)
    (hj : j < (block x k n).length) :
    (block x k n)[j] = x (k + (j : ℤ)) := by simp [block, ← List.map_eq_flatMap]

/-- Center large superwords on the integer line and pass to a subsequential
limit. Every fixed window of the limit coincides with a legal window. -/
theorem subshift_nonempty_of_primitive
    [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (hσ : IsPrimitive σ) :
    Nonempty (Subshift σ) := by
  classical
  choose depth hl using fun r : ℕ => primitive_long_superwords σ hσ 0 (2*r+1)
  let W (r : ℕ) := iterWord σ (depth r) [0]
  let X (r : ℕ) (i : ℤ) : Letter := ((W r)[(i + (r : ℤ)).toNat]?).getD 0
  obtain ⟨x, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq X
  refine ⟨⟨x, fun k n => ?_⟩⟩
  have hcoords : ∀ᶠ t in atTop, ∀ j : Fin n,
      X (φ t) (k + (j : ℕ)) = x (k + (j : ℕ)) := by
    apply eventually_all.mpr
    intro j
    have h := tendsto_pi_nhds.mp hlim (k + (j : ℕ))
    rwa [nhds_discrete Letter, tendsto_pure] at h
  obtain ⟨t, heq, hlarge⟩ := (hcoords.and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop (k.natAbs + n)))).exists
  rw [← block_congr _ _ k n heq, legalWord_iff_infix]
  refine ⟨depth (φ t), 0, List.infix_iff_getElem?.mpr ?_⟩
  let r := φ t
  change k.natAbs + n ≤ r at hlarge
  have hlen : 2*r+1 ≤ (W r).length := hl r
  have hleft : 0 ≤ k + (r : ℤ) := by omega
  refine ⟨(k + (r : ℤ)).toNat, ?_, ?_⟩
  · rw [block_length]
    change n + _ ≤ (W r).length
    omega
  · intro j hj
    have hj' := hj
    rw [block_length] at hj'
    rw [block_getElem]
    change (W r)[j + (k + (r : ℤ)).toNat]? = some (((W r)[(k + (j : ℤ) + (r : ℤ)).toNat]?).getD 0)
    have he : (k + (j : ℤ) + (r : ℤ)).toNat = j + (k + (r : ℤ)).toNat := by omega
    rw [he, List.getElem?_eq_getElem (by omega)]
    rfl

theorem shift_iterate_eq_shiftBy_nat (σ : Substitution) (n : ℕ) (x : Subshift σ) :
    (shift σ)^[n] x = shiftBy σ (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change shiftBy σ 1 (shiftBy σ (n : ℤ) x) = _
    rw [← shiftBy_add]
    congr 1
    omega

/-- A longer and longer centered window of any specified point can be
matched by a nonnegative shift of the starting point. -/
theorem shift_denseRange_of_primitive (σ : Substitution) (hσ : IsPrimitive σ)
    (x : Subshift σ) : DenseRange (fun n : ℕ => (shift σ)^[n] x) := by
  classical
  intro y
  have window (r : ℕ) : ∃ d : ℕ, ∀ i : ℤ, i.natAbs ≤ r →
      (shiftBy σ (d : ℤ) x).val i = y.val i := by
    let k : ℤ := -(r : ℤ)
    let n := 2*r+1
    obtain ⟨R, hR⟩ := primitive_uniform_recurrence σ hσ (y.property k n)
    have hin := hR (block x.val 0 R) (x.property 0 R) (by rw [block_length])
    obtain ⟨s, hs, hmatch⟩ := List.infix_iff_getElem?.mp hin
    rw [block_length, block_length] at hs
    refine ⟨s+r, fun i hi => ?_⟩
    let j := (i + (r : ℤ)).toNat
    have hj : j < n := by dsimp [j,n]; omega
    have he := hmatch j (by rw [block_length]; exact hj)
    rw [List.getElem?_eq_getElem (by rw [block_length]; omega), block_getElem, block_getElem] at he
    have he' := Option.some.inj he
    change x.val (((s+r : ℕ) : ℤ) + i) = y.val i
    convert he' using 2 <;> dsimp [j,k] <;> omega
  choose d hd using window
  apply mem_closure_of_tendsto (f := fun r => (shift σ)^[d r] x) (b := atTop) _ _
  · apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    rw [nhds_discrete Letter, tendsto_pure]
    filter_upwards [eventually_ge_atTop i.natAbs] with r hr
    simpa [shift_iterate_eq_shiftBy_nat] using hd r i hr
  · exact Eventually.of_forall fun r => Set.mem_range_self (d r)

theorem shiftBy_denseRange_of_primitive (σ : Substitution) (hσ : IsPrimitive σ)
    (x : Subshift σ) : DenseRange (fun k : ℤ => shiftBy σ k x) := by
  apply (shift_denseRange_of_primitive σ hσ x).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨n, (shift_iterate_eq_shiftBy_nat σ n x).symm⟩

end Papers.pisot.Pisot.Native
