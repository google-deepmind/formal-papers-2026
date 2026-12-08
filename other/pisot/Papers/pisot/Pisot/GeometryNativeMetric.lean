/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.GeometryNativeFlow
public import Papers.pisot.Pisot.Geometry
public import Mathlib.Topology.Metrizable.Urysohn

public section

/-!
# Metrizability of the native positive-roof suspension

The quotient projection is open. Its equivalence relation is the union of
the graphs of the forward roof returns and their reversals. A positive lower
bound on tile lengths makes these closed graphs locally finite.
-/

open Set Filter MeasureTheory Topology
open scoped Topology
open Papers.pisot.Pisot.Native

namespace Papers.pisot.Pisot.Geometry

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

/-- Moving across the right endpoint of the currently indexed tile. -/
@[expose] def roofReturn (σ : Substitution) (ℓ : Letter → ℝ) :
    (Subshift σ × ℝ) ≃ₜ (Subshift σ × ℝ) where
  toFun v := (shift σ v.1, v.2 - roof ℓ v.1)
  invFun v := (shiftBy σ (-1) v.1, v.2 + roof ℓ (shiftBy σ (-1) v.1))
  left_inv := by
    rintro ⟨x, t⟩
    simp [shift, ← shiftBy_add]
  right_inv := by
    rintro ⟨x, t⟩
    simp [shift, ← shiftBy_add]
  continuous_toFun := ((continuous_shiftBy σ 1).comp continuous_fst).prodMk
    (continuous_snd.sub ((continuous_roof ℓ).comp continuous_fst))
  continuous_invFun := ((continuous_shiftBy σ (-1)).comp continuous_fst).prodMk
    (continuous_snd.add ((continuous_roof ℓ).comp
      ((continuous_shiftBy σ (-1)).comp continuous_fst)))

theorem suspension_eq_iff_return (σ : Substitution) (ℓ : Letter → ℝ) (x y : Subshift σ × ℝ) :
    Quot.mk (roofRelation σ ℓ) x = Quot.mk (roofRelation σ ℓ) y ↔
      ∃ n : ℕ, (roofReturn σ ℓ ^ n) x = y ∨ (roofReturn σ ℓ ^ n) y = x := by
  let e := roofReturn σ ℓ
  let q := Quot.mk (roofRelation σ ℓ)
  have step (z : Subshift σ × ℝ) : q (e z) = q z := (Quot.sound ⟨rfl, rfl⟩).symm
  have forward (n : ℕ) (z : Subshift σ × ℝ) : q ((e ^ n) z) = q z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Homeomorph.mul_apply, step, ih]
  constructor
  · intro heq
    have hz : ∃ k : ℤ, (e ^ k) x = y := by
      have hr := Quot.eqvGen_exact heq
      clear heq
      induction hr with
      | rel a b h =>
        exact ⟨1, by simpa only [zpow_one] using (Prod.ext h.1 h.2).symm⟩
      | refl a => exact ⟨0, by simp⟩
      | symm a b _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨-k, by rw [← hk, zpow_neg, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]⟩
      | trans a b d _ _ hab hbd =>
        obtain ⟨k, hk⟩ := hab
        obtain ⟨j, hj⟩ := hbd
        exact ⟨j + k, by rw [zpow_add, Homeomorph.mul_apply, hk, hj]⟩
    obtain ⟨k, hk⟩ := hz
    cases k with
    | ofNat n => exact ⟨n, Or.inl (by simpa [e] using hk)⟩
    | negSucc n =>
      refine ⟨n + 1, Or.inr ?_⟩
      rw [← hk, zpow_negSucc, Homeomorph.inv_apply]
      exact (e ^ (n + 1)).apply_symm_apply _
  · rintro ⟨n, h | h⟩
    · exact (forward n x).symm.trans (congrArg q h)
    · exact (congrArg q h).symm.trans (forward n y)

theorem isOpenQuotientMap_nativeSuspension (σ : Substitution) (ℓ : Letter → ℝ) :
    IsOpenQuotientMap (Quot.mk (roofRelation σ ℓ) : Subshift σ × ℝ → Suspension σ ℓ) := by
  let q : Subshift σ × ℝ → Suspension σ ℓ := Quot.mk (roofRelation σ ℓ)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  refine ⟨hq.surjective, hq.continuous, ?_⟩
  intro U hU
  apply hq.isOpen_preimage.mp
  let e := roofReturn σ ℓ
  have hset : q ⁻¹' (q '' U) = (⋃ n : ℕ, (e ^ n) '' U) ∪ ⋃ n : ℕ, (e ^ n) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨n, h | h⟩ := (suspension_eq_iff_return σ ℓ x y).mp heq
      · exact Or.inl (mem_iUnion_of_mem n ⟨x, hx, h⟩)
      · exact Or.inr (mem_iUnion_of_mem n (show (e ^ n) y ∈ U by rwa [h]))
    · rintro (h | h)
      · obtain ⟨n, x, hx, heq⟩ := mem_iUnion.mp h
        exact ⟨x, hx, (suspension_eq_iff_return σ ℓ x y).mpr ⟨n, Or.inl heq⟩⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp h
        exact ⟨(e ^ n) y, hn,
          (suspension_eq_iff_return σ ℓ _ _).mpr ⟨n, Or.inr rfl⟩⟩
  change IsOpen (q ⁻¹' (q '' U))
  rw [hset]
  exact (isOpen_iUnion fun n ↦ (e ^ n).isOpenMap U hU).union
    (isOpen_iUnion fun n ↦ hU.preimage (e ^ n).continuous)

/-- Each forward roof return decreases the offset by at least the shortest tile length. -/
theorem return_height_bound (σ : Substitution) (ℓ : Letter → ℝ) {m : ℝ}
    (hm : ∀ i, m ≤ ℓ i) (n : ℕ) (v : Subshift σ × ℝ) :
    (((roofReturn σ ℓ) ^ n) v).2 ≤ v.2 - n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply]
    change (((roofReturn σ ℓ) ^ n) v).2 - roof ℓ (((roofReturn σ ℓ) ^ n) v).1 ≤ _
    have hlo : m ≤ roof ℓ (((roofReturn σ ℓ) ^ n) v).1 := hm _
    push_cast
    linarith

/-- The quotient is Hausdorff and second countable for a positive roof, hence
metrizable by compactness and Urysohn metrization. -/
theorem metrizableSpace_nativeSuspension (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := by
  let V := Subshift σ × ℝ
  let q : V → Suspension σ ℓ := Quot.mk (roofRelation σ ℓ)
  let e := roofReturn σ ℓ
  let C (n : ℕ) : Set (V × V) := {v | (e ^ n) v.1 = v.2}
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hℓ i)
  have hlo (i) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hlf : LocallyFinite C := by
    intro v
    obtain ⟨N, hN⟩ := exists_lt_nsmul hm (v.1.2 - v.2.2)
    let U : Set (V × V) := {w | w.1.2 - w.2.2 < N * m}
    have hU : IsOpen U := isOpen_lt (continuous_fst.snd.sub continuous_snd.snd) continuous_const
    refine ⟨U, hU.mem_nhds (by simpa [U, nsmul_eq_mul] using hN), (finite_Iio N).subset ?_⟩
    rintro n ⟨w, hw, hwin⟩
    change (e ^ n) w.1 = w.2 at hw
    change w.1.2 - w.2.2 < N * m at hwin
    have hbound := return_height_bound σ ℓ hlo n w.1
    change ((e ^ n) w.1).2 ≤ _ at hbound
    rw [hw] at hbound
    have hmul : (n : ℝ) * m < N * m := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hmul hm.le)
  have hclosed : IsClosed (⋃ n, C n) := hlf.isClosed_iUnion
    (fun n ↦ isClosed_eq ((e ^ n).continuous.comp continuous_fst) continuous_snd)
  have hrel : {v : V × V | q v.1 = q v.2} = (⋃ n, C n) ∪ Prod.swap ⁻¹' (⋃ n, C n) := by
    ext v
    change (q v.1 = q v.2) ↔ _ ∨ _
    rw [show q v.1 = q v.2 ↔ _ from suspension_eq_iff_return σ ℓ v.1 v.2, exists_or]
    simp [C, e]
  have hq := isOpenQuotientMap_nativeSuspension σ ℓ
  let : T2Space (Suspension σ ℓ) := (t2Space_iff_of_isOpenQuotientMap hq).mpr
    (hrel ▸ hclosed.union (hclosed.preimage continuous_swap))
  let : SecondCountableTopology (Subshift σ) :=
    TopologicalSpace.secondCountableTopology_induced _ (ℤ → Letter) Subtype.val
  let : SecondCountableTopology (Suspension σ ℓ) :=
    hq.secondCountableTopology
  let : CompactSpace (Suspension σ ℓ) := compactSpace_nativeSuspension σ ℓ hℓ
  infer_instance

/-- The occupation theorem for the project's native translation map, with
the exact native invariant-probability predicate and no topological premises. -/
theorem uniform_nativeSuspension_occupation (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {B : Set (Suspension σ ℓ)} (hB : IsClosed B)
    (hnull : ∀ μ, FlowInvariantProbability σ ℓ μ → μ B = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ y : Suspension σ ℓ,
      L⁻¹ * (∫ t in 0..L, B.indicator (fun _ ↦ (1 : ℝ)) (translate σ ℓ t y)) ≤ ε := by
  let : CompactSpace (Suspension σ ℓ) := compactSpace_nativeSuspension σ ℓ hℓ
  let : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := metrizableSpace_nativeSuspension σ ℓ hℓ
  apply uniform_orbit_occupation (nativeSuspensionFlow σ ℓ) hB _ hε
  intro μ hμ
  apply hnull μ.toMeasure
  exact ⟨μ.property, fun t ↦ by simpa only [nativeSuspensionFlow] using hμ t⟩


end Papers.pisot.Pisot.Geometry
