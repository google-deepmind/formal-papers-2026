/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ExpansionFlow

public section

/-! # The natural extension of native substitution

Histories are coherent sequences of actual suspension tilings. The inverse
of inflation on these sequences forgets the first coordinate. -/

noncomputable section
open Set Function Papers.pisot.Pisot.Geometry

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}

/-- All real substitution ancestors, with the subspace topology of the product. -/
abbrev NativeHistory (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) :=
  {x : ℕ → Suspension σ ℓ // ∀ n, nativeInflation σ β ℓ hp.nonerasing hl (x (n+1)) = x n}

namespace NativeHistory

variable {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}

theorem continuous_level (n : ℕ) : Continuous (fun x : NativeHistory hp hl => x.val n) :=
  (continuous_apply n).comp continuous_subtype_val

instance instMetrizableSpace (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) :
    TopologicalSpace.MetrizableSpace (NativeHistory hp hl) := by
  let : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := metrizableSpace_nativeSuspension
      σ ℓ hl.1
  let : CompactSpace (Suspension σ ℓ) := compactSpace_nativeSuspension σ ℓ hl.1
  let : SecondCountableTopology (Suspension σ ℓ) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

instance instCompactSpace (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) :
    CompactSpace (NativeHistory hp hl) := by
  let : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := metrizableSpace_nativeSuspension
      σ ℓ hl.1
  let : CompactSpace (Suspension σ ℓ) := compactSpace_nativeSuspension σ ℓ hl.1
  apply (isCompact_iff_compactSpace (s := {x : ℕ → Suspension σ ℓ |
    ∀ n, nativeInflation σ β ℓ hp.nonerasing hl (x (n + 1)) = x n})).mp
  apply IsClosed.isCompact
  rw [show {x : ℕ → Suspension σ ℓ | ∀ n, nativeInflation σ β ℓ hp.nonerasing hl (x (n+1)) = x n} =
    ⋂ n, {x | nativeInflation σ β ℓ hp.nonerasing hl (x (n+1)) = x n} by ext; simp]
  exact isClosed_iInter fun n => isClosed_eq
    ((nativeInflation σ β ℓ hp.nonerasing hl).continuous.comp (continuous_apply (n+1)))
    (continuous_apply n)

theorem iterate_level (x : NativeHistory hp hl) (k n : ℕ) :
    (nativeInflation σ β ℓ hp.nonerasing hl)^[n] (x.val (k+n)) = x.val k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, ← Nat.add_assoc, x.property, ih]

/-- Inflation inserts the forward image. Its inverse drops the head. -/
@[expose] def inflation (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) :
    NativeHistory hp hl ≃ₜ NativeHistory hp hl where
  toFun x := ⟨fun n => Nat.casesOn n (nativeInflation σ β ℓ hp.nonerasing hl (x.val 0)) x.val,
    by intro n; cases n with | zero => rfl | succ n => exact x.property n⟩
  invFun x := ⟨fun n => x.val (n+1), fun n => x.property (n+1)⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun n => by cases n with
    | zero => exact x.property 0
    | succ n => rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    cases n with
    | zero => exact (nativeInflation σ β ℓ hp.nonerasing hl).continuous.comp (continuous_level 0)
    | succ n => exact continuous_level n
  continuous_invFun := (continuous_pi fun n => continuous_level (n+1)).subtype_mk _

@[simp] theorem inflation_zero (x : NativeHistory hp hl) :
    ((inflation hp hl) x).val 0 = nativeInflation σ β ℓ hp.nonerasing hl (x.val 0) := rfl

@[simp] theorem inflation_succ (x : NativeHistory hp hl) (n : ℕ) :
    ((inflation hp hl) x).val (n+1) = x.val n := rfl

@[simp] theorem inflation_symm_level (x : NativeHistory hp hl) (n : ℕ) :
    ((inflation hp hl).symm x).val n = x.val (n+1) := rfl

theorem level_surjective (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ)
    (hβ : β ≠ 0) (n : ℕ) : Surjective (fun x : NativeHistory hp hl => x.val n) := by
  induction n with
  | zero =>
    intro z
    let hs := nativeInflation_surjective σ β ℓ hp hβ hl
    refine ⟨⟨fun k => (surjInv hs)^[k] z, fun k => ?_⟩, rfl⟩
    exact (congrArg _ (iterate_succ_apply' (surjInv hs) k z)).trans (surjInv_eq hs _)
  | succ n ih =>
    intro z
    obtain ⟨x, hx⟩ := ih z
    exact ⟨inflation hp hl x, hx⟩

theorem nonempty [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card] (hp : IsPrimitive σ)
    (hl : IsPerronLength σ β ℓ)
    (hβ : β ≠ 0) : Nonempty (NativeHistory hp hl) := by
  obtain ⟨x⟩ := subshift_nonempty_of_primitive σ hp
  obtain ⟨y, _⟩ := level_surjective hp hl hβ 0 (Quot.mk _ (x,0))
  exact ⟨y⟩

/-- Physical time at ancestor level n is divided by β^n. -/
@[expose] def flow (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ) (hβ : β ≠ 0) :
    Flow ℝ (NativeHistory hp hl) where
  toFun t x := ⟨fun n => translate σ ℓ (t / β^n) (x.val n), by
    intro n
    rw [nativeInflation_translate, x.property]
    congr 1
    rw [pow_succ]
    field_simp⟩
  cont' := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => (nativeSuspensionFlow σ ℓ).continuous
      (continuous_fst.div_const (β^n)) ((continuous_level n).comp continuous_snd)
  map_add' s t x := Subtype.ext (funext fun n => by
    dsimp only
    rw [add_div, translate_add])
  map_zero' x := Subtype.ext (funext fun n => by simp [translate_zero])

@[simp] theorem flow_level (hβ : β ≠ 0) (t : ℝ) (x : NativeHistory hp hl) (n : ℕ) :
    ((flow hp hl hβ) t x).val n = translate σ ℓ (t / β^n) (x.val n) := rfl

theorem inflation_flow (hβ : β ≠ 0) (t : ℝ) (x : NativeHistory hp hl) :
    inflation hp hl (flow hp hl hβ t x) = flow hp hl hβ (β*t) (inflation hp hl x) := by
  apply Subtype.ext
  funext n
  cases n with
  | zero => simp [nativeInflation_translate]
  | succ n =>
    simp only [inflation_succ, flow_level]
    congr 1
    rw [pow_succ]
    field_simp

end NativeHistory

/-- The orbit of each native tiling is dense in the entire suspension. -/
theorem denseRange_native_translate (hp : IsPrimitive σ) (ℓ : Letter → ℝ)
    (z : Suspension σ ℓ) : DenseRange (fun t => translate σ ℓ t z) := by
  obtain ⟨⟨x,s⟩, rfl⟩ := Quot.exists_rep z
  intro w
  obtain ⟨⟨y,u⟩, rfl⟩ := Quot.exists_rep w
  let K := closure (range fun t => translate σ ℓ t (Quot.mk (roofRelation σ ℓ) (x,s)))
  change Quot.mk (roofRelation σ ℓ) (y,u) ∈ K
  apply (shift_denseRange_of_primitive σ hp x).induction_on
    (p := fun v => Quot.mk (roofRelation σ ℓ) (v,u) ∈ K) y
  · exact isClosed_closure.preimage ((continuous_quot_mk (r := roofRelation σ ℓ)).comp
      (continuous_id.prodMk continuous_const))
  · intro n
    rw [shift_iterate_eq_shiftBy_nat]
    apply subset_closure
    let a := physicalHeight ℓ (population (block x.val 0 n))
    refine ⟨(u+a)-s, ?_⟩
    change Quot.mk _ (x, s+((u+a)-s)) = _
    rw [show s+((u+a)-s) = u+a by ring]
    simpa [a] using suspension_rebase_block σ ℓ x (u+a) n

namespace NativeHistory

/-- A compact orbit closure projects onto every level. Its closed subsets
matching a fixed target level are nested by the bonding equation. -/
theorem denseRange_flow (hp : IsPrimitive σ) (hl : IsPerronLength σ β ℓ)
    (hβ : β ≠ 0) (x : NativeHistory hp hl) : DenseRange (fun t => flow hp hl hβ t x) := by
  let : TopologicalSpace.MetrizableSpace (Suspension σ ℓ) := metrizableSpace_nativeSuspension
      σ ℓ hl.1
  let K := closure (range fun t => flow hp hl hβ t x)
  have hK : IsClosed K := isClosed_closure
  intro y
  let C (n : ℕ) := K ∩ {w : NativeHistory hp hl | w.val n = y.val n}
  have hc (n : ℕ) : IsClosed (C n) :=
    hK.inter (isClosed_eq (continuous_level n) continuous_const)
  have hn (n : ℕ) : (C n).Nonempty := by
    let ev := fun w : NativeHistory hp hl => w.val n
    have hi : IsClosed (ev '' K) := (hK.isCompact.image (continuous_level n)).isClosed
    have hmem : y.val n ∈ ev '' K := by
      apply (denseRange_native_translate hp ℓ (x.val n)).induction_on
        (p := fun w => w ∈ ev '' K) (y.val n) hi
      intro t
      refine ⟨flow hp hl hβ (t*β^n) x, subset_closure (mem_range_self _), ?_⟩
      change translate σ ℓ ((t*β^n)/β^n) (x.val n) = _
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hβ)]
    obtain ⟨w, hw, he⟩ := hmem
    exact ⟨w, hw, he⟩
  have hsub (n : ℕ) : C (n+1) ⊆ C n := by
    intro w hw
    exact ⟨hw.1, (w.property n).symm.trans ((congrArg _ hw.2).trans (y.property n))⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hsub hn (hc 0).isCompact hc
  have hw' := mem_iInter.mp hw
  have he : w = y := Subtype.ext (funext fun n => (hw' n).2)
  exact he ▸ (hw' 0).1

end NativeHistory

end Papers.pisot.Pisot.Native
