/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.MefHistory
public import Papers.pisot.Pisot.AlgebraPatchPacking
public import Papers.pisot.Pisot.AlgebraPatchSeparation
public import Papers.pisot.Pisot.AlgebraPatchGrowth
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Finite

public section

/-! # Uniform finite fibres of all ancestor phases

Finite packing in a collared parent window forces one pair to recur at
unbounded ancestor depths. Exact substitution then identifies every
coloured start at every level of that pair. -/

noncomputable section
open Set Function Filter
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

theorem NativeHistory.eq_of_frequently_agreeOnStarts (hβ : 1 < β)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) {x y : NativeHistory hp hl}
    (h : ∃ᶠ n in atTop, agreeOnStarts σ ℓ (x.val n) (y.val n) (1 + H)) : x = y := by
  apply Subtype.ext
  funext k
  apply native_starts_ext σ ℓ hl.1
  intro i s
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ) |s|).exists
  obtain ⟨n, hkn, hn⟩ := frequently_atTop.mp h (k+m)
  let a := n-k
  have hna : k+a = n := by dsimp [a]; omega
  have hma : m ≤ a := by dsimp [a]; omega
  have hpatch := inflate_agreeOnStarts σ β ℓ (zero_lt_one.trans hβ) hp.nonerasing hl H hH 1 a _ _ hn
  rw [← hna, x.iterate_level, y.iterate_level, mul_one] at hpatch
  exact hpatch i s (hm.trans (pow_le_pow_right₀ hβ.le hma))

/-- For a finite collection of histories with the same entire phase history,
all collections larger than one fixed bound contain a repeated history. -/
theorem NativeTorusLift.uniform_history_pigeonhole (d : NativeTorusLift σ β ℓ)
    (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) (hβ : 1 < β) :
    ∃ B : ℕ, ∀ m (v : Fin m → NativeHistory hp hl), B < m →
      (∀ i j n, d.phase ((v i).val n) = d.phase ((v j).val n)) →
      ∃ i j, i ≠ j ∧ v i = v j := by
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (i : Letter) : ℓ i ≤ H := Finset.le_sup' _ (Finset.mem_univ i)
  obtain ⟨B,hB⟩ := d.uniform_patch_pigeonhole hl.1 (1 + H)
  refine ⟨B, fun m v hm he => ?_⟩
  have hf : ∃ᶠ n in atTop, ∃ i j : Fin m, i ≠ j ∧
      agreeOnStarts σ ℓ ((v i).val n) ((v j).val n) (1 + H) :=
    (Eventually.of_forall fun n => hB m (fun i => (v i).val n) hm (fun i j => he i j n)).frequently
  obtain ⟨i, hi⟩ := frequently_exists.mp hf
  obtain ⟨j, hj⟩ := frequently_exists.mp hi
  exact ⟨i, j, hj.exists.choose_spec.1, NativeHistory.eq_of_frequently_agreeOnStarts hβ H hH
    (hj.mono fun _ hn => hn.2)⟩

/-- The extended cardinal bound includes all phase histories, even exceptional
ones. An infinite fibre would have extended cardinality infinity. -/
theorem NativeTorusLift.uniform_finite_history_phases (d : NativeTorusLift σ β ℓ)
    (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) (hβ : 1 < β) :
    ∃ B : ℕ, ∀ v : ℕ → NativePhaseTorus,
      {x : NativeHistory hp hl | ∀ n, d.phase (x.val n) = v n}.encard ≤ B := by
  classical
  obtain ⟨B,hB⟩ := d.uniform_history_pigeonhole hp hl hβ
  refine ⟨B,fun v => ?_⟩
  by_contra! h
  have hle : ((B+1 : ℕ) : ℕ∞) ≤ {x : NativeHistory hp hl | ∀ n, d.phase (x.val n) =
      v n}.encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr h
  obtain ⟨F,hF,hcard⟩ := exists_subset_encard_eq hle
  let : Fintype F := (finite_of_encard_eq_coe hcard).fintype
  have hc : Fintype.card F = B+1 := by exact_mod_cast F.coe_fintypeCard.trans hcard
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := fun i : Fin (B+1) => (e i).val
  have hphase (i j : Fin (B+1)) (n : ℕ) : d.phase ((f i).val n) = d.phase ((f j).val n) :=
    (hF (e i).property n).trans (hF (e j).property n).symm
  obtain ⟨i,j,hn,he⟩ := hB (B+1) f (Nat.lt_succ_self _) hphase
  exact hn (e.injective (Subtype.ext he))

end Papers.pisot.Pisot.Native
