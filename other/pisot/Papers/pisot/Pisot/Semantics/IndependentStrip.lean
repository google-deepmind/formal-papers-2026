/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Semantics.IndependentInputs
public import Papers.pisot.Pisot.AlgebraPatchGrowth

public section

noncomputable section

open MeasureTheory Function Set

namespace Papers.pisot.Pisot.Independent.Bridge

open Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry
variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Pairs of a legal row and a real height in the half-open interval under its roof. -/
abbrev NativeStrip (s : Substitution) (ell : Letter → ℝ) :=
  {p : Subshift s × ℝ // 0 ≤ p.2 ∧ p.2 < ell (p.1.val 0)}

/-- Map a point of the half-open strip to its class in the native suspension. -/
@[expose] def stripClass (s : Substitution) (ell : Letter → ℝ) (p : NativeStrip s ell) :
    Suspension s ell :=
  Quot.mk (roofRelation s ell) p.val

theorem strip_bijective (s : Substitution) (ell : Letter → ℝ) (hp : ∀ i, 0 < ell i) :
    Bijective (stripClass s ell) := by
  constructor
  · have hf (p q : NativeStrip s ell) (n : ℕ)
        (hn : (roofReturn s ell ^ n) p.val = q.val) : p = q := by
      cases n with
      | zero =>
        apply Subtype.ext
        simpa using hn
      | succ n =>
        rw [pow_succ, Homeomorph.mul_apply] at hn
        have hb := return_height_bound s ell (m := 0) (fun i => (hp i).le) n
            (roofReturn s ell p.val)
        rw [hn] at hb
        change q.val.2 ≤ p.val.2 - ell (p.val.1.val 0) - (n : ℝ) * 0 at hb
        exact False.elim (by linarith [p.property.2, q.property.1])
    intro p q h
    obtain ⟨n, hn | hn⟩ := (suspension_eq_iff_return s ell p.val q.val).mp h
    · exact hf p q n hn
    · exact (hf q p n hn).symm
  · intro z
    obtain ⟨a, i, ⟨p, hz, ha, hi⟩, hneg, hpos⟩ := native_tile_covers s ell hp z 0
    refine ⟨⟨p, ?_, ?_⟩, hz⟩
    · linarith
    · rw [hi]
      linarith

/-- Measurable equivalence between the half-open strip and the suspension quotient. -/
@[expose] def stripEquiv (s : Substitution) (ell : Letter → ℝ) (hp : ∀ i, 0 < ell i) :
    NativeStrip s ell ≃ᵐ Suspension s ell := by
  letI : StandardBorelSpace (Subshift s) := (nativeSubshift_isClosed s).measurableSet.standardBorel
  have hs : MeasurableSet {p : Subshift s × ℝ | 0 ≤ p.2 ∧ p.2 < ell (p.1.val 0)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((continuous_roof (σ := s) ell).measurable.comp
          measurable_fst))
  letI : StandardBorelSpace (NativeStrip s ell) := hs.standardBorel
  letI : CompactSpace (Suspension s ell) := compactSpace_nativeSuspension s ell hp
  letI : TopologicalSpace.MetrizableSpace (Suspension s ell) :=
    Papers.pisot.Pisot.Geometry.metrizableSpace_nativeSuspension s ell hp
  have hcq : Continuous (Quot.mk (roofRelation s ell) : Subshift s × ℝ → Suspension s ell) :=
    continuous_quot_mk
  have hmq := @Continuous.measurable (Subshift s × ℝ) (Suspension s ell)
    inferInstance inferInstance inferInstance
    (suspensionTopology s ell) (suspensionMeasurableSpace s ell) (suspensionBorelSpace s ell)
    (Quot.mk (roofRelation s ell)) hcq
  have hm : Measurable (stripClass s ell) := hmq.comp measurable_subtype_coe
  let hb := strip_bijective s ell hp
  let e := Equiv.ofBijective (stripClass s ell) hb
  have hme := hm.measurableEmbedding hb.1
  refine ⟨e, hm, hme.measurable_comp_iff.mp ?_⟩
  have hc : (stripClass s ell) ∘ e.symm = id := funext (fun y => e.apply_symm_apply y)
  rw [hc]
  exact measurable_id

theorem stripEquiv_apply (s : Substitution) (ell : Letter → ℝ) (hp : ∀ i, 0 < ell i)
    (p : NativeStrip s ell) : stripEquiv s ell hp p = Quot.mk (roofRelation s ell) p.val := rfl

theorem return_orbit (s : Substitution) (ell : Letter → ℝ) (p q : Subshift s × ℝ)
    (he : Quot.mk (roofRelation s ell) p = Quot.mk (roofRelation s ell) q) :
    ∃ j : ℤ, (roofReturn s ell ^ j) p = q := by
  obtain ⟨n, hn | hn⟩ := (suspension_eq_iff_return s ell p q).mp he
  · exact ⟨(n : ℤ), by simpa only [zpow_natCast] using hn⟩
  · refine ⟨-(n : ℤ), ?_⟩
    rw [← hn, zpow_neg, zpow_natCast, Homeomorph.inv_apply]
    exact (roofReturn s ell ^ n).symm_apply_apply q

theorem return_row (s : Substitution) (ell : Letter → ℝ) (p : Subshift s × ℝ) (j : ℤ) :
    ((roofReturn s ell ^ j) p).1 = shiftBy s j p.1 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
    change shiftBy s 1 (((roofReturn s ell ^ (n : ℤ)) p).1) = _
    rw [ih, ← shiftBy_add]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    change shiftBy s (-1) (((roofReturn s ell ^ (-(n : ℤ))) p).1) = _
    rw [ih, ← shiftBy_add]

theorem boundary_succ (ell : Letter → ℝ) (x : ℤ → Letter) (j : ℤ) :
    Papers.pisot.Pisot.Independent.boundary ell x (j+1) =
      Papers.pisot.Pisot.Independent.boundary ell x j + ell (x j) := by
  cases j with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by
      change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ)
      rw [Nat.cast_add, Nat.cast_one]]
    exact Finset.sum_range_succ _ n
  | negSucc n =>
    cases n with
    | zero => simp [Papers.pisot.Pisot.Independent.boundary]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      let f (k : ℕ) := ell (x (-((k : ℤ) + 1)))
      change -((Finset.range (n+1)).sum f) =
        -((Finset.range (n+1+1)).sum f) + ell (x (Int.negSucc (n+1)))
      have hn : f (n+1) = ell (x (Int.negSucc (n+1))) := by
        dsimp [f]
        congr 2
      rw [Finset.sum_range_succ f (n+1), hn]
      ring

theorem vertex_boundary (s : Substitution) (ell : Letter → ℝ) (p : Subshift s × ℝ) (j : ℤ) :
    nativeVertex s ell p j = Papers.pisot.Pisot.Independent.boundary ell p.1.val j - p.2 := by
  induction j using Int.induction_on with
  | zero => simp [nativeVertex, Papers.pisot.Pisot.Independent.boundary]
  | succ n ih =>
    rw [nativeVertex_succ, nativeVertexLabel_eq_symbol, boundary_succ, ih]
    ring
  | pred n ih =>
    have ha := nativeVertex_succ s ell p (-(n : ℤ)-1)
    have hb := boundary_succ ell p.1.val (-(n : ℤ)-1)
    simp only [sub_add_cancel, nativeVertexLabel_eq_symbol] at ha hb
    linarith

theorem strip_motion (s : Substitution) (ell : Letter → ℝ) (hp : ∀ i, 0 < ell i)
    (t : ℝ) (y : NativeStrip s ell) :
    let e := stripEquiv s ell hp
    let r := e.symm (translate s ell t (e y))
    ∃ j : ℤ,
      Papers.pisot.Pisot.Independent.boundary ell y.val.1.val j ≤ y.val.2 + t ∧
      y.val.2 + t < Papers.pisot.Pisot.Independent.boundary ell y.val.1.val (j + 1) ∧
      (∀ i : ℤ, r.val.1.val i = y.val.1.val (i+j)) ∧
      r.val.2 = y.val.2 + t - Papers.pisot.Pisot.Independent.boundary ell y.val.1.val j := by
  let e := stripEquiv s ell hp
  let r := e.symm (translate s ell t (e y))
  let p : Subshift s × ℝ := (y.val.1, y.val.2 + t)
  have hclass : Quot.mk (roofRelation s ell) p = Quot.mk (roofRelation s ell) r.val :=
    (e.apply_symm_apply (translate s ell t (e y))).symm
  obtain ⟨j, hj⟩ := return_orbit s ell p r.val hclass
  have hrow : r.val.1 = shiftBy s j p.1 := by rw [← hj, return_row]
  have hlen : ell (r.val.1.val 0) = ell (y.val.1.val j) := by simp [hrow, p, shiftBy]
  have hv := vertex_boundary s ell p j
  change -(((roofReturn s ell ^ j) p).2) = Papers.pisot.Pisot.Independent.boundary ell p.1.val j -
      p.2 at hv
  rw [hj] at hv
  have hh : r.val.2 = y.val.2 + t - Papers.pisot.Pisot.Independent.boundary ell y.val.1.val j := by
    change -r.val.2 = Papers.pisot.Pisot.Independent.boundary ell y.val.1.val j - (y.val.2+t) at hv
    linarith
  refine ⟨j, ?_, ?_, ?_, hh⟩
  · linarith [r.property.1]
  · have hhi := r.property.2
    rw [hlen] at hhi
    rw [boundary_succ]
    linarith
  · intro i
    change r.val.1.val i = y.val.1.val (i+j)
    rw [hrow]
    change y.val.1.val (j+i) = y.val.1.val (i+j)
    rw [add_comm]

end Papers.pisot.Pisot.Independent.Bridge
