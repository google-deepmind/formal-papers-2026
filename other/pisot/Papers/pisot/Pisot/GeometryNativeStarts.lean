/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.GeometryMismatch
public import Papers.pisot.Pisot.GeometryNativeMetric

public section

/-!
# Positioned labeled starts on the native suspension

Changing the representative of a suspension point reindexes all its tile
starts. The finite counts on a bounded window therefore descend to the
quotient. Tests supported in that window are continuous even at a seam.
-/

open MeasureTheory Set Function Filter
open scoped Topology BigOperators
open Papers.pisot.Pisot.Native

namespace Papers.pisot.Pisot.Geometry

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

noncomputable section

/-- Put the left endpoint of the current tile at minus the suspension offset. -/
@[expose] def nativeVertex (σ : Substitution) (ℓ : Letter → ℝ) (v : Subshift σ × ℝ) (k : ℤ) : ℝ :=
  -((roofReturn σ ℓ ^ k) v).2

/-- Tile label at the vertex obtained after `k` roof returns. -/
@[expose] def nativeVertexLabel (σ : Substitution) (ℓ : Letter → ℝ)
    (v : Subshift σ × ℝ) (k : ℤ) : Letter :=
  ((roofReturn σ ℓ ^ k) v).1.val 0

theorem nativeVertexLabel_eq_symbol (σ : Substitution) (ℓ : Letter → ℝ) (v : Subshift σ × ℝ)
    (k : ℤ) : nativeVertexLabel σ ℓ v k = v.1.val k := by
  let e := roofReturn σ ℓ
  have row (n : ℤ) : ((e ^ n) v).1 = shiftBy σ n v.1 := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
      change shiftBy σ 1 (((e ^ (n : ℤ)) v).1) = _
      rw [ih, ← shiftBy_add]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
      change shiftBy σ (-1) (((e ^ (-(n : ℤ))) v).1) = _
      rw [ih, ← shiftBy_add]
  change (((e ^ k) v).1).val 0 = _
  rw [row]
  simp [shiftBy]

theorem nativeVertex_succ (σ : Substitution) (ℓ : Letter → ℝ) (v : Subshift σ × ℝ) (k : ℤ) :
    nativeVertex σ ℓ v (k + 1) = nativeVertex σ ℓ v k + ℓ (nativeVertexLabel σ ℓ v k) := by
  rw [nativeVertex, add_comm k 1, zpow_add, zpow_one, Homeomorph.mul_apply]
  change -(((roofReturn σ ℓ ^ k) v).2 - ℓ (nativeVertexLabel σ ℓ v k)) = _
  simp [nativeVertex, sub_eq_add_neg, add_comm]

theorem strictMono_nativeVertex (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (v : Subshift σ × ℝ) : StrictMono (nativeVertex σ ℓ v) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [nativeVertex_succ]
  exact lt_add_of_pos_right _ (hℓ _)

/-- Advancing the observation time by `t` moves all positioned starts left
by `t`. The tile index and native letter are preserved. -/
theorem nativeVertex_shift_offset (σ : Substitution) (ℓ : Letter → ℝ) (v : Subshift σ × ℝ)
    (k : ℤ) (t : ℝ) : nativeVertex σ ℓ (v.1, v.2 + t) k = nativeVertex σ ℓ v k - t := by
  let e := roofReturn σ ℓ
  let f := (Homeomorph.refl (Subshift σ)).prodCongr (Homeomorph.addRight t)
  have hc : Commute e f := by
    apply Homeomorph.ext
    intro w
    refine Prod.ext rfl ?_
    change w.2 + t - roof ℓ w.1 = w.2 - roof ℓ w.1 + t
    ring
  have hk : (e ^ k) (f v) = f ((e ^ k) v) :=
    congrArg (fun g : (Subshift σ × ℝ) ≃ₜ (Subshift σ × ℝ) ↦ g v) (hc.zpow_left k).eq
  change -((e ^ k) (f v)).2 = -((e ^ k) v).2 - t
  rw [hk]
  change -(((e ^ k) v).2 + t) = _
  ring

/-- Periodize any additive tile contribution. An elementary roof move
reindexes the integer sum by one. -/
def suspensionRowSum {M : Type*} [AddCommMonoid M] (σ : Substitution) (ℓ : Letter → ℝ)
    (F : Subshift σ × ℝ → M) : Suspension σ ℓ → M :=
  Quot.lift (fun v ↦ ∑ᶠ k : ℤ, F ((roofReturn σ ℓ ^ k) v)) (by
    intro v w hw
    let e := roofReturn σ ℓ
    have hstep : e v = w := Prod.ext hw.1.symm hw.2.symm
    change (∑ᶠ k : ℤ, F ((e ^ k) v)) = ∑ᶠ k : ℤ, F ((e ^ k) w)
    rw [← hstep]
    have hshift (k : ℤ) : (e ^ k) (e v) = (e ^ (k + 1)) v := by
      rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    simp_rw [hshift]
    exact (finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k ↦ F ((e ^ k) v))).symm)

/-- Only locally finitely many integer returns have offsets in a fixed
bounded window. Both positive and negative return indices are controlled. -/
theorem locallyFinite_return_window (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (R : ℝ) :
    LocallyFinite (fun k : ℤ ↦ {v : Subshift σ × ℝ | |((roofReturn σ ℓ ^ k) v).2| ≤ R}) := by
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hℓ i)
  have hlo (i) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  let e := roofReturn σ ℓ
  intro v
  let T := |v.2| + 1
  let U : Set (Subshift σ × ℝ) := {w | |w.2| < T}
  have hU : IsOpen U := isOpen_lt continuous_snd.abs continuous_const
  obtain ⟨N, hN⟩ := exists_lt_nsmul hm (R + T)
  rw [nsmul_eq_mul] at hN
  refine ⟨U, hU.mem_nhds (by simp [U, T]), (finite_Icc (-(N : ℤ)) N).subset ?_⟩
  rintro k ⟨w, hR, hT⟩
  change |((e ^ k) w).2| ≤ R at hR
  change |w.2| < T at hT
  obtain ⟨hwlo, hwhi⟩ := abs_lt.mp hT
  obtain ⟨hRlo, hRhi⟩ := abs_le.mp hR
  cases k with
  | ofNat n =>
    have hbound := return_height_bound σ ℓ hlo n w
    change ((e ^ n) w).2 ≤ _ at hbound
    change -R ≤ ((e ^ (n : ℤ)) w).2 at hRlo
    rw [zpow_natCast] at hRlo
    have hn : (n : ℝ) * m < N * m := by linarith
    have hnat : n < N := by exact_mod_cast (lt_of_mul_lt_mul_right hn hm.le)
    change -(N : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ N
    constructor <;> omega
  | negSucc n =>
    have hbound := return_height_bound σ ℓ hlo (n + 1) ((e ^ (Int.negSucc n)) w)
    change ((e ^ (n + 1)) ((e ^ (Int.negSucc n)) w)).2 ≤ _ at hbound
    rw [zpow_negSucc, Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at hbound
    rw [zpow_negSucc, Homeomorph.inv_apply] at hRhi
    have hn : ((n + 1 : ℕ) : ℝ) * m < N * m := by linarith
    have hnat : n + 1 < N := by exact_mod_cast (lt_of_mul_lt_mul_right hn hm.le)
    constructor <;> omega

private theorem locallyFinite_return_support {M : Type*} [Zero M] (σ : Substitution)
    (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i) {F : Subshift σ × ℝ → M} {R : ℝ}
    (hbound : ∀ v, F v ≠ 0 → |v.2| ≤ R) :
    LocallyFinite (fun k : ℤ ↦ support (fun v ↦ F ((roofReturn σ ℓ ^ k) v))) :=
  (locallyFinite_return_window σ ℓ hℓ R).subset (fun _ _ hw ↦ hbound _ hw)

private def windowAtom (σ : Substitution) (R : ℝ) (i : Letter) (v : Subshift σ × ℝ) : ℝ →₀ ℤ :=
  if v.1.val 0 = i ∧ |v.2| ≤ R then Finsupp.single (-v.2) 1 else 0

private theorem windowAtom_bounded (σ : Substitution) (R : ℝ) (i : Letter) (v : Subshift σ × ℝ)
    (h : windowAtom σ R i v ≠ 0) : |v.2| ≤ R := by
  by_contra hn
  exact h (by simp [windowAtom, hn])

/-- Actual native starts of label `i` in the closed window `[-R,R]`. -/
def nativeWindowAtoms (σ : Substitution) (ℓ : Letter → ℝ) (R : ℝ) (x : Suspension σ ℓ)
    (i : Letter) : ℝ →₀ ℤ := suspensionRowSum σ ℓ (windowAtom σ R i) x

private theorem map_nativeWindowAtoms_mk {M : Type*} [AddCommMonoid M] (σ : Substitution)
    (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) (v : Subshift σ × ℝ) (i : Letter)
    (f : (ℝ →₀ ℤ) →+ M) :
    f (nativeWindowAtoms σ ℓ R (Quot.mk (roofRelation σ ℓ) v) i) =
      ∑ᶠ k : ℤ, f (windowAtom σ R i ((roofReturn σ ℓ ^ k) v)) :=
  f.map_finsum ((locallyFinite_return_support σ ℓ hℓ (windowAtom_bounded σ R i)).point_finite v)

/-- The count is exactly one at any represented native tile of the specified
label whose start lies in the window. -/
theorem nativeWindowAtoms_at_vertex (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {R : ℝ} (v : Subshift σ × ℝ) (j : ℤ) (hj : |nativeVertex σ ℓ v j| ≤ R) :
    nativeWindowAtoms σ ℓ R (Quot.mk (roofRelation σ ℓ) v) (nativeVertexLabel σ ℓ v j)
      (nativeVertex σ ℓ v j) = 1 := by
  classical
  let a := nativeVertex σ ℓ v j
  let i := nativeVertexLabel σ ℓ v j
  change Finsupp.applyAddHom a (nativeWindowAtoms σ ℓ R _ i) = _
  rw [map_nativeWindowAtoms_mk σ ℓ hℓ, finsum_eq_single _ j]
  · have hR : |((roofReturn σ ℓ ^ j) v).2| ≤ R := by simpa [nativeVertex] using hj
    simp [windowAtom, a, i, nativeVertexLabel, nativeVertex, hR]
  · intro k hk
    have hne : nativeVertex σ ℓ v k ≠ a := (strictMono_nativeVertex σ ℓ hℓ v).injective.ne hk
    change (windowAtom σ R i _) a = 0
    simp only [windowAtom]
    split_ifs <;> simp_all [nativeVertex]

/-- Every nonzero coefficient comes from a positioned native tile in the
window with the specified label. -/
theorem nativeWindowAtoms_ne_zero_iff (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (R : ℝ) (v : Subshift σ × ℝ) (i : Letter) (a : ℝ) :
    nativeWindowAtoms σ ℓ R (Quot.mk (roofRelation σ ℓ) v) i a ≠ 0 ↔
      |a| ≤ R ∧ ∃ j : ℤ, nativeVertex σ ℓ v j = a ∧ nativeVertexLabel σ ℓ v j = i := by
  classical
  constructor
  · contrapose!
    intro h
    change Finsupp.applyAddHom a (nativeWindowAtoms σ ℓ R _ i) = _
    rw [map_nativeWindowAtoms_mk σ ℓ hℓ]
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    change (windowAtom σ R i _) a = 0
    dsimp only [windowAtom]
    split_ifs with hj
    · apply Finsupp.single_eq_of_ne
      intro heq
      have hv : nativeVertex σ ℓ v j = a := heq.symm
      have hR : |a| ≤ R := by simpa [← hv, nativeVertex] using hj.2
      exact h hR j hv hj.1
    · rfl
  · rintro ⟨ha, j, rfl, rfl⟩
    rw [nativeWindowAtoms_at_vertex σ ℓ hℓ _ _ ha]
    exact one_ne_zero

/-- A native triangular tile-start test is continuous for every center whose
support stays within the counting window. The cutoff counts themselves may
change at its endpoints. -/
theorem continuous_nativeWindowAtoms_probe (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {R r b : ℝ} (hcap : |b| + r ≤ R) (i : Letter) :
    Continuous (fun x : Suspension σ ℓ ↦ startProbe r b (nativeWindowAtoms σ ℓ R x i)) := by
  classical
  let color (j : Letter) : ℝ := if j = i then 1 else 0
  let F (v : Subshift σ × ℝ) := color (v.1.val 0) * max 0 (r - dist (-v.2) b)
  have hcolor : Continuous color := continuous_of_discreteTopology
  have hcont : Continuous F := (hcolor.comp ((continuous_apply (0 : ℤ)).comp
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_const.max (continuous_const.sub (continuous_snd.neg.dist continuous_const)))
  have hcut (v : Subshift σ × ℝ) (h : ¬ |v.2| ≤ R) : r - dist (-v.2) b ≤ 0 := by
    have htri : |v.2| ≤ dist (-v.2) b + |b| := by
      simpa only [Real.dist_eq, sub_zero, abs_neg] using dist_triangle (-v.2) b 0
    linarith
  have hbound (v) (h : F v ≠ 0) : |v.2| ≤ R := by
    by_contra hn
    exact h (by simp [F, max_eq_left (hcut v hn)])
  have hone (u : ℝ) : startProbe r b (Finsupp.single u 1) = max 0 (r - dist u b) := by
    simp [startProbe]
  have htest (v) : startProbe r b (windowAtom σ R i v) = F v := by
    by_cases hi : v.1.val 0 = i
    · by_cases hR : |v.2| ≤ R
      · simp [windowAtom, hi, hR, hone, F, color]
      · simp [windowAtom, hi, hR, F, color, max_eq_left (hcut v hR)]
    · simp [windowAtom, hi, F, color]
  have hsum := continuous_finsum (fun k : ℤ ↦ hcont.comp (roofReturn σ ℓ ^ k).continuous)
    (locallyFinite_return_support σ ℓ hℓ hbound)
  apply (isOpenQuotientMap_nativeSuspension σ ℓ).isQuotientMap.continuous_iff.mpr
  change Continuous (fun v : Subshift σ × ℝ ↦ startProbe r b
    (nativeWindowAtoms σ ℓ R (Quot.mk (roofRelation σ ℓ) v) i))
  convert hsum using 1
  funext v
  rw [map_nativeWindowAtoms_mk σ ℓ hℓ]
  exact finsum_congr (fun k ↦ htest _)

/-- In the window from minus the maximum length to zero there is at least
one positioned native start in every suspension point. -/
theorem exists_nativeWindowAtoms_visible (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {M R : ℝ} (hM : ∀ i, ℓ i ≤ M) (hR : M ≤ R)
    (x : Suspension σ ℓ) :
    ∃ i a, a ∈ Icc (-M) 0 ∧ nativeWindowAtoms σ ℓ R x i a ≠ 0 := by
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hℓ i)
  have hlo (i) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨z, t, ht, rfl⟩ := exists_bounded_suspension_representative σ ℓ hm hlo hM x
  have hzero : nativeVertex σ ℓ (z, t) 0 = -t := by simp [nativeVertex]
  refine ⟨nativeVertexLabel σ ℓ (z, t) 0, nativeVertex σ ℓ (z, t) 0, ?_, ?_⟩
  · rw [hzero]
    exact ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
  · have hcap : |nativeVertex σ ℓ (z, t) 0| ≤ R := by
      rw [hzero, abs_neg, abs_of_nonneg ht.1]
      exact ht.2.trans hR
    rw [nativeWindowAtoms_at_vertex σ ℓ hℓ (z, t) 0 hcap]
    exact one_ne_zero

/-- There is a native tile of this label with this exact left endpoint. -/
@[expose] def HasNativeTile (σ : Substitution) (ℓ : Letter → ℝ) (x : Suspension σ ℓ) (i : Letter)
    (a : ℝ) : Prop :=
  ∃ v : Subshift σ × ℝ, Quot.mk (roofRelation σ ℓ) v = x ∧
    ∃ j : ℤ, nativeVertex σ ℓ v j = a ∧ nativeVertexLabel σ ℓ v j = i

theorem nativeWindowAtoms_ne_zero_iff_hasNativeTile (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) (x : Suspension σ ℓ) (i : Letter) (a : ℝ) :
    nativeWindowAtoms σ ℓ R x i a ≠ 0 ↔ |a| ≤ R ∧ HasNativeTile σ ℓ x i a := by
  constructor
  · obtain ⟨v, rfl⟩ := Quot.exists_rep x
    intro h
    obtain ⟨hR, j, hj⟩ := (nativeWindowAtoms_ne_zero_iff σ ℓ hℓ R v i a).mp h
    exact ⟨hR, v, rfl, j, hj⟩
  · rintro ⟨hR, v, rfl, hj⟩
    exact (nativeWindowAtoms_ne_zero_iff σ ℓ hℓ R v i a).mpr ⟨hR, hj⟩

theorem hasNativeTile_mk_iff (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (v : Subshift σ × ℝ) (i : Letter) (a : ℝ) :
    HasNativeTile σ ℓ (Quot.mk (roofRelation σ ℓ) v) i a ↔
      ∃ j : ℤ, nativeVertex σ ℓ v j = a ∧ v.1.val j = i := by
  simpa [nativeVertexLabel_eq_symbol] using
    (nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hℓ |a| _ i a).symm.trans
      (nativeWindowAtoms_ne_zero_iff σ ℓ hℓ |a| v i a)

theorem hasNativeTile_translate_iff (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (t : ℝ) (x : Suspension σ ℓ) (i : Letter) (a : ℝ) :
    HasNativeTile σ ℓ (translate σ ℓ t x) i a ↔ HasNativeTile σ ℓ x i (a + t) := by
  obtain ⟨v, rfl⟩ := Quot.exists_rep x
  change HasNativeTile σ ℓ (Quot.mk (roofRelation σ ℓ) (v.1, v.2 + t)) i a ↔ _
  rw [hasNativeTile_mk_iff σ ℓ hℓ, hasNativeTile_mk_iff σ ℓ hℓ]
  simp only [nativeVertex_shift_offset, sub_eq_iff_eq_add]

/-- The closed mismatch envelope on the native complete-packet pair space.
The remaining dynamical hypotheses describe the phase factor, regular fiber
sizes, disjoint regular rows, and finite near offsets for native tiles. -/
theorem native_completePacket_mismatch {H : Type*} [AddGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [CompactSpace H] [TopologicalSpace.MetrizableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i) {M : ℝ} (hM : ∀ i, ℓ i ≤ M)
    (p : C(Suspension σ ℓ, H)) (c : ℕ) (ψ : Flow ℝ H)
    (hp : ∀ t, Semiconj p (translate σ ℓ t) (ψ t))
    {ρ : ℝ → H} (hd : DenseRange ρ) (hrot : ∀ t x, ψ t x = ρ t + x)
    (m : ProbabilityMeasure H) [Measure.IsAddHaarMeasure (m : Measure H)]
    (hcard : ∀ᵐ g ∂(m : Measure H), (p ⁻¹' {g}).encard = c)
    (hdisjoint : ∀ v ∈ regularEnumerations p c, ∀ j k : Fin c, j ≠ k → ∀ i a,
      HasNativeTile σ ℓ (v.2 j) i a → ¬HasNativeTile σ ℓ (v.2 k) i a)
    {η : ℝ} (hη : 0 < η) {offsets : Set ℝ} (hf : offsets.Finite)
    (hlocal : ∀ x y, p x = p y → ∀ i a u, HasNativeTile σ ℓ x i a →
      HasNativeTile σ ℓ y i u → dist u a < η → u - a ∈ offsets) :
    ∃ B : Set (samePhasePairs (packetPhase p c)), IsClosed B ∧
      {w | ∃ i a, a ∈ Icc (-M) 0 ∧
        packetDiscrepancy (nativeWindowAtoms σ ℓ (M + η)) w i a ≠ 0} ⊆ B ∧
      ∀ ε > (0 : ℝ), ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ w : samePhasePairs (packetPhase p c),
        L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ))
          (samePhaseFlow (packetPhase p c) (completePacketFlow p c (nativeSuspensionFlow σ ℓ) ψ hp)
            ψ (packetPhase_semiconj p c (nativeSuspensionFlow σ ℓ) ψ hp) t w)) ≤ ε := by
  let : CompactSpace (Suspension σ ℓ) := compactSpace_nativeSuspension σ ℓ hℓ
  let : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := metrizableSpace_nativeSuspension σ ℓ hℓ
  refine exists_closed_uniform_packet_mismatch_of_finite_offsets p c (nativeSuspensionFlow σ ℓ) ψ hp
    hd hrot m hcard (nativeWindowAtoms σ ℓ (M + η)) isCompact_Icc hη ?_ ?_ ?_ hf ?_
  · intro r _ hr i b hb
    apply continuous_nativeWindowAtoms_probe σ ℓ hℓ _ i
    rw [abs_of_nonpos hb.2]
    linarith [hb.1]
  · exact exists_nativeWindowAtoms_visible σ ℓ hℓ hM (le_add_of_nonneg_right hη.le)
  · intro v hv j k hjk i a _ ha
    by_contra hk
    exact hdisjoint v hv j k hjk i a
      ((nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hℓ _ _ _ _).mp ha).2
      ((nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hℓ _ _ _ _).mp hk).2
  · intro x y hxy i a u _ hx hy
    exact hlocal x y hxy i a u
      ((nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hℓ _ _ _ _).mp hx).2
      ((nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hℓ _ _ _ _).mp hy).2


end

end Papers.pisot.Pisot.Geometry
