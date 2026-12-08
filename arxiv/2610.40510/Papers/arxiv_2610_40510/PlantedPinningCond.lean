module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2610_40510.PlantedPinningCore

/-!
# Conditional Concentration on a Fixed Profile (Appendix E.1, Eq. 46)

Formalization of the conditional concentration step of **Lemma E.1 (`lem:profile-concentration`)**
in Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2):

- `profileCondMean` and `integral_uniformOn_prod_pi_eq_profileCondMean`: conditional expectation
  `m_n(p) = 𝔼[H(G, τ, ξ) | profile = p]` under uniform `(G, τ)` on `profileFiber d n p` and
  independent marks `ξ ~ Measure.pi ν`.
- `ProfileParam`, `profileParamMap`, `profileParam_const_fiber`: constant-fiber group
  parameterization of `profileFiber d n p` by vertex permutations and spin-preserving half-edge
  permutations.
- `cond_profile_concentration` (Eq. 46): sub-Gaussian conditional tail with variance proxy
  `(2d + 2)² n L²` for `L`-edit-Lipschitz observables.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Conditional concentration on a fixed profile (Eq. 46) -/

section ConditionalConcentration

/-- Conditional expectation `m_n(p) = 𝔼[H(G, τ, ξ) | profile = p]` under uniform `(G, τ)` on
`profileFiber d n p` and independent marks `ξ ~ Measure.pi ν`. -/
@[expose] noncomputable def profileCondMean {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : IntProfile Ω) (ν : Fin n → Measure Bool)
    (H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ) : ℝ :=
  (#(profileFiber d n p) : ℝ)⁻¹ *
    ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * H (y.1, y.2, ξ)

theorem pi_bool_real_singleton {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ v, IsProbabilityMeasure (ν v)] (ξ : Fin n → Bool) :
    (Measure.pi ν).real {ξ} = ∏ v, (ν v).real {ξ v} := by
  have hs : ({ξ} : Set (Fin n → Bool)) = Set.univ.pi fun v => {ξ v} := by
    ext f; simp [funext_iff]
  rw [Measure.real, hs, Measure.pi_pi, ENNReal.toReal_prod]; rfl

theorem prod_pi_real_singleton {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ v, IsProbabilityMeasure (ν v)] (y : α) (ξ : Fin n → Bool) :
    (μ.prod (Measure.pi ν)).real {(y, ξ)} = μ.real {y} * ∏ v, (ν v).real {ξ v} := by
  have hs : ({(y, ξ)} : Set (α × (Fin n → Bool))) = ({y} : Set α) ×ˢ ({ξ} : Set (Fin n → Bool)) :=
    by ext ⟨a, b⟩; simp
  rw [Measure.real, hs, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    pi_bool_real_singleton]

theorem uniformOn_finset_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (s : Finset α) (y : α) :
    (uniformOn (s : Set α)).real {y} = if y ∈ s then (#s : ℝ)⁻¹ else 0 := by
  rw [Measure.real, uniformOn, cond_apply s.finite_toSet.measurableSet]
  by_cases hy : y ∈ s
  · have hi : (s : Set α) ∩ {y} = {y} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hy)
    rw [hi, Measure.count_singleton, mul_one, Measure.count_apply_finset, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]; simp [hy]
  · have hi : (s : Set α) ∩ {y} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hy)
    rw [hi, measure_empty, mul_zero, ENNReal.toReal_zero]; simp [hy]

theorem measureReal_setOf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (Q : α → Prop) [DecidablePred Q] :
    μ.real {x | Q x} = ∑ x ∈ Finset.univ.filter Q, μ.real {x} := by
  have hset : {x | Q x} = ⋃ x ∈ Finset.univ.filter Q, ({x} : Set α) := by ext x; simp
  rw [hset, measureReal_biUnion_finset (fun _ _ _ _ h => Set.disjoint_singleton.mpr h)
    (fun _ _ => MeasurableSet.singleton _)]

theorem integral_prod_pi_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ}
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)] (f : α × (Fin n → Bool) → ℝ) :
    ∫ x, f x ∂(μ.prod (Measure.pi ν)) =
      ∑ y : α, μ.real {y} * ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * f (y, ξ) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [smul_eq_mul, prod_pi_real_singleton, mul_assoc]

theorem integral_uniformOn_prod_pi_eq_profileCondMean {d n : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : IntProfile Ω) (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    (H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ) :
    ∫ x, H (x.1.1, x.1.2, x.2) ∂
      ((uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))).prod (Measure.pi ν)) =
      profileCondMean p ν H := by
  rw [integral_prod_pi_eq_sum, profileCondMean, Finset.mul_sum]
  have hrhs : ∑ y ∈ profileFiber d n p,
      (#(profileFiber d n p) : ℝ)⁻¹ *
        ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * H (y.1, y.2, ξ) =
      ∑ y : RegPairing d n × (Fin n → Ω),
        if y ∈ profileFiber d n p then
          (#(profileFiber d n p) : ℝ)⁻¹ *
            ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * H (y.1, y.2, ξ)
        else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext y; simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [uniformOn_finset_real_singleton, ite_mul, zero_mul]

/-- Parameter group of vertex permutations and spin-preserving half-edge permutations for `τ₀`. -/
abbrev ProfileParam (d n : ℕ) {Ω : Type*} (τ₀ : Fin n → Ω) :=
  Equiv.Perm (Fin n) × (∀ a : Ω, Equiv.Perm {x : RegHalfEdge d n // τ₀ x.1 = a})

/-- Action of `ProfileParam d n τ₀` on a base realization `(g₀, τ₀)`. -/
@[expose] def profileParamMap {d n : ℕ} {Ω : Type*} (g₀ : RegPairing d n) (τ₀ : Fin n → Ω)
    (z : ProfileParam d n τ₀) : RegPairing d n × (Fin n → Ω) :=
  ((liftVertexPerm z.1 * glueTypePerms τ₀ z.2).permCongr g₀, τ₀ ∘ z.1.symm)

/-- Constant-fiber parameterization of `profileFiber d n p` by vertex permutations and
spin-preserving half-edge permutations from any base realization `(g₀, τ₀)`. -/
theorem profileParam_const_fiber {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : IntProfile Ω} {g₀ : RegPairing d n} {τ₀ : Fin n → Ω}
    (h0 : (g₀, τ₀) ∈ profileFiber d n p) :
    (∀ z : ProfileParam d n τ₀, profileParamMap g₀ τ₀ z ∈ profileFiber d n p) ∧
    (0 < #(Finset.univ.filter fun z : ProfileParam d n τ₀ => profileParamMap g₀ τ₀ z = (g₀, τ₀))) ∧
    (∀ y ∈ profileFiber d n p,
      #(Finset.univ.filter fun z : ProfileParam d n τ₀ => profileParamMap g₀ τ₀ z = y) =
        #(Finset.univ.filter fun z : ProfileParam d n τ₀ =>
          profileParamMap g₀ τ₀ z = (g₀, τ₀))) := by
  classical
  let T (a : Ω) := {x : RegHalfEdge d n // τ₀ x.1 = a}
  let act (z : ProfileParam d n τ₀) : RegPairing d n := liftVertexPerm z.1 * glueTypePerms τ₀ z.2
  obtain ⟨hg₀, hp₀⟩ := mem_profileFiber.mp h0
  have hlift_mul : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      liftVertexPerm (d := d) (σ₁ * σ₂) =
        liftVertexPerm (d := d) σ₁ * liftVertexPerm (d := d) σ₂ := fun _ _ =>
    Equiv.ext fun _ => rfl
  have hΦ_maps : ∀ z : ProfileParam d n τ₀, profileParamMap g₀ τ₀ z ∈ profileFiber d n p :=
    fun ⟨πV, ψ⟩ => by
      rw [mem_profileFiber]
      refine ⟨(isPartialPairing_permCongr_iff _ _).mpr hg₀, ?_⟩
      rw [← hp₀]
      exact intProfileOf_permCongr (act (πV, ψ)) πV fun x => by
        simp [act, liftVertexPerm, glueTypePerms_preserves]
  have hfib_pos : 0 < #(Finset.univ.filter fun z : ProfileParam d n τ₀ =>
      profileParamMap g₀ τ₀ z = (g₀, τ₀)) :=
    Finset.card_pos.mpr ⟨(1, fun _ => 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Prod.ext (by
        have h1 : act (1, fun _ => 1) = 1 := Equiv.ext fun x => by
          simp [act, liftVertexPerm, glueTypePerms_apply]
        change (act (1, fun _ => 1)).permCongr g₀ = g₀
        rw [h1]; rfl) rfl⟩⟩
  refine ⟨hΦ_maps, hfib_pos, ?_⟩
  rintro ⟨g₁, τ₁⟩ hy
  obtain ⟨hg₁, hp₁⟩ := mem_profileFiber.mp hy
  have hv_eq : ∀ a : Ω,
      Fintype.card {v : Fin n // τ₀ v = a} = Fintype.card {v : Fin n // τ₁ v = a} := fun a => by
    have h := congrArg (fun q => q.vCount a) (hp₀.trans hp₁.symm)
    simpa [intProfileOf, Fintype.card_subtype] using h
  let αV : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv τ₀).symm.trans
      ((Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (hv_eq a)).trans
        (Equiv.sigmaFiberEquiv τ₁))
  have hαV : ∀ v, τ₁ (αV v) = τ₀ v := fun v =>
    (Fintype.equivOfCardEq (hv_eq (τ₀ v)) ⟨v, rfl⟩).2
  have hτ₁ : τ₀ ∘ αV.symm = τ₁ :=
    funext fun v => by simpa [Function.comp_def] using (hαV (αV.symm v)).symm
  let g' : RegPairing d n := (liftVertexPerm αV.symm).permCongr g₁
  have hg' : IsPartialPairing g' := (isPartialPairing_permCongr_iff _ _).mpr hg₁
  have hp' : intProfileOf g' τ₀ = intProfileOf g₀ τ₀ := by
    have hτ₀ : τ₁ ∘ αV = τ₀ := funext hαV
    have h1 := intProfileOf_permCongr (g := g₁) (τ := τ₁) (liftVertexPerm αV.symm) αV.symm
      (fun x => by simp [liftVertexPerm])
    have h2 : τ₁ ∘ αV.symm.symm = τ₀ := by simpa using hτ₀
    rw [h2] at h1
    exact h1.trans (hp₁.trans hp₀.symm)
  obtain ⟨α₀, hα₀_sp, hα₀_g⟩ := exists_typePreserving_conj hg₀ hg' τ₀ hp'
  let αψ (a : Ω) : Equiv.Perm (T a) :=
    { toFun := fun x => ⟨α₀ x.1, by rw [hα₀_sp, x.2]⟩
      invFun := fun x => ⟨α₀.symm x.1, by rw [← hα₀_sp (α₀.symm x.1), α₀.apply_symm_apply, x.2]⟩
      left_inv := fun x => Subtype.ext (α₀.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (α₀.apply_symm_apply x.1) }
  have hα₀_eq : glueTypePerms τ₀ αψ = α₀ := Equiv.ext fun _ => rfl
  have hperm_comp : ∀ (e₁ e₂ g : RegPairing d n),
      (e₁ * e₂).permCongr g = e₁.permCongr (e₂.permCongr g) := fun e₁ e₂ g =>
    Equiv.ext fun x => by simp
  have hact_α : (act (αV, αψ)).permCongr g₀ = g₁ := by
    rw [show act (αV, αψ) = liftVertexPerm αV * α₀ from by simp [act, hα₀_eq],
      hperm_comp, hα₀_g]
    exact Equiv.ext fun x => by simp [g', liftVertexPerm]
  let liftT (σ : Equiv.Perm (Fin n)) (hσ : ∀ v, τ₀ (σ v) = τ₀ v) (a : Ω) : Equiv.Perm (T a) :=
    { toFun := fun x => ⟨liftVertexPerm σ x.1, by simpa [liftVertexPerm, hσ] using x.2⟩
      invFun := fun x => ⟨liftVertexPerm σ.symm x.1, by
        have := hσ (σ.symm x.1.1); simp only [Equiv.apply_symm_apply] at this
        simpa [liftVertexPerm, this] using x.2⟩
      left_inv := fun x => Subtype.ext (by simp [liftVertexPerm])
      right_inv := fun x => Subtype.ext (by simp [liftVertexPerm]) }
  have hglue_liftT : ∀ σ hσ, glueTypePerms τ₀ (liftT σ hσ) = liftVertexPerm σ := fun _ _ =>
    Equiv.ext fun _ => rfl
  have hinv_glue : ∀ (ψ : ∀ a : Ω, Equiv.Perm (T a)),
      glueTypePerms τ₀ (fun a => (ψ a)⁻¹) = (glueTypePerms τ₀ ψ)⁻¹ := fun ψ => by
    apply mul_right_cancel (b := glueTypePerms τ₀ ψ)
    rw [← glueTypePerms_mul, inv_mul_cancel]
    exact Equiv.ext fun x => by simp [glueTypePerms_apply]
  refine (Finset.card_bij
    (fun (z : ProfileParam d n τ₀)
        (hz : z ∈ Finset.univ.filter fun w : ProfileParam d n τ₀ =>
          profileParamMap g₀ τ₀ w = (g₀, τ₀)) =>
      have hσ : ∀ v, τ₀ (z.1 v) = τ₀ v := fun v => by
        have h := congrFun (Prod.mk.inj (Finset.mem_filter.mp hz).2).2 (z.1 v)
        simpa [profileParamMap, Function.comp_def] using h.symm
      (αV * z.1, fun a => (liftT z.1 hσ a)⁻¹ * αψ a * liftT z.1 hσ a * z.2 a))
    ?_ ?_ ?_).symm
  · intro z hz
    have hΦz := (Finset.mem_filter.mp hz).2
    have hσ : ∀ v, τ₀ (z.1 v) = τ₀ v := fun v => by
      have h := congrFun (Prod.mk.inj hΦz).2 (z.1 v)
      simpa [profileParamMap, Function.comp_def] using h.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · have hact_eq : act (αV * z.1, fun a => (liftT z.1 hσ a)⁻¹ * αψ a * liftT z.1 hσ a * z.2 a) =
          act (αV, αψ) * act z := by
        simp only [act, hlift_mul, glueTypePerms_mul, hinv_glue, hglue_liftT]; group
      change (act _).permCongr g₀ = g₁
      rw [hact_eq, hperm_comp, (Prod.mk.inj hΦz).1, hact_α]
    · funext v; have h := congrFun (Prod.mk.inj hΦz).2 (αV.symm v)
      change τ₀ (z.1.symm (αV.symm v)) = τ₁ v
      rw [← hτ₁]; exact h
  · intro z₁ hz₁ z₂ hz₂ heq
    rcases Prod.mk.inj heq with ⟨hV, hψ⟩
    have h1 : z₁.1 = z₂.1 := mul_left_cancel hV
    refine Prod.ext h1 (funext fun a => ?_)
    have ha := congrFun hψ a
    have hσ₁ : ∀ v, τ₀ (z₁.1 v) = τ₀ v := fun v => by
      have h := congrFun (Prod.mk.inj (Finset.mem_filter.mp hz₁).2).2 (z₁.1 v)
      simpa [profileParamMap, Function.comp_def] using h.symm
    have hσ₂ : ∀ v, τ₀ (z₂.1 v) = τ₀ v := fun v => by
      have h := congrFun (Prod.mk.inj (Finset.mem_filter.mp hz₂).2).2 (z₂.1 v)
      simpa [profileParamMap, Function.comp_def] using h.symm
    have hLT : liftT z₁.1 hσ₁ a = liftT z₂.1 hσ₂ a :=
      Equiv.ext fun x => Subtype.ext (by simp [liftT, liftVertexPerm, h1])
    rw [hLT] at ha; exact mul_left_cancel ha
  · intro w hw
    have hΦw := (Finset.mem_filter.mp hw).2
    let σ : Equiv.Perm (Fin n) := αV⁻¹ * w.1
    have hσ : ∀ v, τ₀ (σ v) = τ₀ v := fun v => by
      have h := congrFun (Prod.mk.inj hΦw).2 (w.1 v)
      have h2 := hαV (σ v)
      simp only [Function.comp_def, Equiv.symm_apply_apply] at h
      have h3 : αV (σ v) = w.1 v := by simp [σ]
      rw [h3] at h2; exact h2.symm.trans h.symm
    let φ : ∀ a : Ω, Equiv.Perm (T a) := fun a =>
      (liftT σ hσ a)⁻¹ * (αψ a)⁻¹ * liftT σ hσ a * w.2 a
    have hact_w : act (αV, αψ) * act (σ, φ) = act w := by
      have hαw : liftVertexPerm (d := d) αV * liftVertexPerm (d := d) σ =
          liftVertexPerm (d := d) w.1 := by
        rw [← hlift_mul]; simp [σ]
      simp only [act, φ, glueTypePerms_mul, hinv_glue, hglue_liftT]
      calc liftVertexPerm αV * glueTypePerms τ₀ αψ *
            (liftVertexPerm σ * ((liftVertexPerm σ)⁻¹ * (glueTypePerms τ₀ αψ)⁻¹ *
              liftVertexPerm σ * glueTypePerms τ₀ w.2))
          = liftVertexPerm αV * liftVertexPerm σ * glueTypePerms τ₀ w.2 := by group
        _ = liftVertexPerm w.1 * glueTypePerms τ₀ w.2 := by rw [hαw]
    have hmem0 : (σ, φ) ∈ Finset.univ.filter fun z : ProfileParam d n τ₀ =>
        profileParamMap g₀ τ₀ z = (g₀, τ₀) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · apply (act (αV, αψ)).permCongr.injective
        change (act (αV, αψ)).permCongr ((act (σ, φ)).permCongr g₀) = (act (αV, αψ)).permCongr g₀
        rw [← hperm_comp, hact_w, (Prod.mk.inj hΦw).1, hact_α]
      · funext v; simpa [profileParamMap, Function.comp_def] using (hσ (σ.symm v)).symm
    refine ⟨(σ, φ), hmem0, Prod.ext (by simp [σ]) (funext fun a => by dsimp only [φ]; group)⟩

/-- Three-level sub-Gaussian MGF bound on `ProfileParam d n τ₀ × (Fin n → Bool)`. -/
private lemma cond_profile_mgf {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : IntProfile Ω} {g₀ : RegPairing d n} {τ₀ : Fin n → Ω}
    (h0 : (g₀, τ₀) ∈ profileFiber d n p)
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : IsEditLipschitz {x | (x.1, x.2.1) ∈ profileFiber d n p ∧
      ∀ v, 0 < (ν v).real {x.2.2 v}} L H) (t : ℝ) :
    ∑ x : ProfileParam d n τ₀ × (Fin n → Bool),
        ((Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * ∏ v, (ν v).real {x.2 v}) *
          Real.exp (t * (H ((profileParamMap g₀ τ₀ x.1).1, (profileParamMap g₀ τ₀ x.1).2, x.2) -
            (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ *
              ∑ z : ProfileParam d n τ₀, ∑ ξ : Fin n → Bool,
                (∏ v, (ν v).real {ξ v}) *
                  H ((profileParamMap g₀ τ₀ z).1, (profileParamMap g₀ τ₀ z).2, ξ))) ≤
      Real.exp (((2 * (d : ℝ) + 2) ^ 2 * (n : ℝ) * L ^ 2) * t ^ 2 / 2) := by
  classical
  let T (a : Ω) := {x : RegHalfEdge d n // τ₀ x.1 = a}
  let Φ := profileParamMap g₀ τ₀
  let act (z : ProfileParam d n τ₀) : RegPairing d n := liftVertexPerm z.1 * glueTypePerms τ₀ z.2
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v, (ν v).real {ξ v}
  let F (z : ProfileParam d n τ₀) (ξ : Fin n → Bool) : ℝ := H ((Φ z).1, (Φ z).2, ξ)
  let mP : ℝ := (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ *
    ∑ z : ProfileParam d n τ₀, ∑ ξ : Fin n → Bool, wξ ξ * F z ξ
  change ∑ x : ProfileParam d n τ₀ × (Fin n → Bool),
      ((Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ x.2) * Real.exp (t * (F x.1 x.2 - mP)) ≤ _
  have hΦ_maps : ∀ z : ProfileParam d n τ₀, Φ z ∈ profileFiber d n p :=
    (profileParam_const_fiber h0).1
  have hwξ_nn : ∀ ξ, 0 ≤ wξ ξ := fun ξ => Finset.prod_nonneg fun v _ => measureReal_nonneg
  have hperm_comp : ∀ (e₁ e₂ g : RegPairing d n),
      (e₁ * e₂).permCongr g = e₁.permCongr (e₂.permCongr g) := fun e₁ e₂ g =>
    Equiv.ext fun x => by simp
  let pV : Equiv.Perm (Fin n) → ℝ := fun _ => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  let pψ : (∀ a : Ω, Equiv.Perm (T a)) → ℝ :=
    fun _ => (Fintype.card (∀ a : Ω, Equiv.Perm (T a)) : ℝ)⁻¹
  have hcardP : (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        (Fintype.card (∀ a : Ω, Equiv.Perm (T a)) : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv]
  have hF_ξ : ∀ z : ProfileParam d n τ₀,
      ∑ ξ : Fin n → Bool, wξ ξ * Real.exp (t * (F z ξ - ∑ ξ', wξ ξ' * F z ξ')) ≤
        Real.exp ((n : ℝ) * (L / 2) ^ 2 * t ^ 2 / 2) := fun z =>
    mgf_pi_bool_le ν (fun ξ => F z ξ) hL.le (fun ξ v b hξ hb => by
      have h1 : ((Φ z).1, (Φ z).2, ξ) ∈ {x | (x.1, x.2.1) ∈ profileFiber d n p ∧
          ∀ u, 0 < (ν u).real {x.2.2 u}} := ⟨hΦ_maps z, hξ⟩
      have h2 : ((Φ z).1, (Φ z).2, Function.update ξ v b) ∈ {x | (x.1, x.2.1) ∈ profileFiber d n p ∧
          ∀ u, 0 < (ν u).real {x.2.2 u}} :=
        ⟨hΦ_maps z, fun u => by by_cases hu : u = v <;> [subst hu; skip] <;> simp_all⟩
      have hhd : hammingDist ξ (Function.update ξ v b) ≤ 1 := by
        refine (Finset.card_le_card (t := {v}) fun u hu => ?_).trans (by simp)
        by_contra huv
        exact (Finset.mem_filter.mp hu).2
          (by simp [Function.update_of_ne (Finset.mem_singleton.not.mp huv)])
      have hed : editDist ((Φ z).1, (Φ z).2, ξ) ((Φ z).1, (Φ z).2, Function.update ξ v b) ≤ 1 := by
        simp only [editDist, edgeSymDiff, sub_self, Int.natAbs_zero, Finset.sum_const_zero,
          hammingDist, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, zero_add]
        exact hhd
      exact (hLip _ h1 _ h2).trans (by exact_mod_cast (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hed) hL.le).trans_eq (by simp))) t
  have hF_ψ : ∀ πV : Equiv.Perm (Fin n),
      ∑ ψ, pψ ψ * Real.exp (t * ((∑ ξ, wξ ξ * F (πV, ψ) ξ) -
          ∑ ψ', pψ ψ' * ∑ ξ, wξ ξ * F (πV, ψ') ξ)) ≤
        Real.exp ((d : ℝ) * (n : ℝ) * (2 * L) ^ 2 * t ^ 2 / 2) := fun πV => by
    have hsumT : (∑ a : Ω, (Fintype.card (T a) : ℝ)) = (d : ℝ) * (n : ℝ) := by
      have h := Fintype.card_congr (Equiv.sigmaFiberEquiv fun x : RegHalfEdge d n => τ₀ x.1)
      rw [Fintype.card_sigma] at h
      have hdn : Fintype.card (RegHalfEdge d n) = d * n := by simp [RegHalfEdge, mul_comm]
      rw [hdn] at h; exact_mod_cast h
    have hlip_ψ : ∀ ψ a u v, |(∑ ξ, wξ ξ * F (πV, ψ) ξ) -
        ∑ ξ, wξ ξ * F (πV, Function.update ψ a (Equiv.swap u v * ψ a)) ξ| ≤ 4 * L := fun ψ a u v =>
      abs_weighted_sum_sub_le hwξ_nn (sum_pi_bool_prob ν) fun ξ hξ => by
        have hξ' : ∀ w, 0 < (ν w).real {ξ w} := fun w =>
          lt_of_le_of_ne measureReal_nonneg fun h0 =>
            hξ.ne' (Finset.prod_eq_zero (Finset.mem_univ w) h0.symm)
        let ψ' := Function.update ψ a (Equiv.swap u v * ψ a)
        have hact' : act (πV, ψ') = Equiv.swap (liftVertexPerm πV u.1) (liftVertexPerm πV v.1) *
            act (πV, ψ) := by
          dsimp only [act, ψ']
          rw [glueTypePerms_update_swap, ← mul_assoc, swap_mul_swap_comm, mul_assoc]
        have hg_eq : (Φ (πV, ψ')).1 =
            (Equiv.swap (liftVertexPerm πV u.1) (liftVertexPerm πV v.1)).permCongr
              (Φ (πV, ψ)).1 := by
          change (act (πV, ψ')).permCongr g₀ = _
          rw [hact', hperm_comp]; rfl
        have hesd : edgeSymDiff (Φ (πV, ψ)).1 (Φ (πV, ψ')).1 ≤ 4 := by
          rw [hg_eq]
          refine (edgeSymDiff_permCongr_invol_le (mem_profileFiber.mp (hΦ_maps _)).1
            (fun x => Equiv.swap_apply_self _ _ x) {liftVertexPerm πV u.1, liftVertexPerm πV v.1}
            fun x hx => ?_).trans ?_
          · by_contra hmem; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            exact hx (Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2)
          · have := Finset.card_le_two (a := liftVertexPerm πV u.1) (b := liftVertexPerm πV v.1)
            omega
        have hed : editDist ((Φ (πV, ψ)).1, (Φ (πV, ψ)).2, ξ)
            ((Φ (πV, ψ')).1, (Φ (πV, ψ')).2, ξ) ≤ 4 := by
          simpa [editDist, Φ, profileParamMap, hammingDist] using hesd
        change |F (πV, ψ) ξ - F (πV, ψ') ξ| ≤ 4 * L
        exact (hLip _ ⟨hΦ_maps _, hξ'⟩ _ ⟨hΦ_maps _, hξ'⟩).trans (by
          have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hed) hL.le
          push_cast at this; linarith)
    dsimp only [T] at hsumT
    simpa only [pψ, ← Finset.mul_sum, hsumT, show (4 * L / 2 : ℝ) = 2 * L by ring] using
      mgf_pi_perm_uniform_le (fun ψ => ∑ ξ, wξ ξ * F (πV, ψ) ξ) (by positivity) hlip_ψ t
  have hF_V : ∑ πV, pV πV * Real.exp (t * ((∑ ψ, pψ ψ * ∑ ξ, wξ ξ * F (πV, ψ) ξ) - mP)) ≤
      Real.exp ((n : ℝ) * ((2 * (d : ℝ) + 1) * L) ^ 2 * t ^ 2 / 2) := by
    have hmV : mP = ∑ πV, pV πV * ∑ ψ, pψ ψ * ∑ ξ, wξ ξ * F (πV, ψ) ξ := by
      dsimp only [mP]; rw [Fintype.sum_prod_type, hcardP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun πV _ => ?_
      rw [mul_assoc, Finset.mul_sum]
    rw [hmV]
    have hlip_V : ∀ πV u v, |(∑ ψ, pψ ψ * ∑ ξ, wξ ξ * F (πV, ψ) ξ) -
        ∑ ψ, pψ ψ * ∑ ξ, wξ ξ * F (Equiv.swap u v * πV, ψ) ξ| ≤ (4 * (d : ℝ) + 2) * L :=
      fun πV u v => abs_weighted_sum_sub_le (fun _ => by positivity)
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]) fun ψ _ =>
        abs_weighted_sum_sub_le hwξ_nn (sum_pi_bool_prob ν) fun ξ hξ => by
          have hξ' : ∀ w, 0 < (ν w).real {ξ w} := fun w =>
            lt_of_le_of_ne measureReal_nonneg fun h0 =>
              hξ.ne' (Finset.prod_eq_zero (Finset.mem_univ w) h0.symm)
          have hact' : act (Equiv.swap u v * πV, ψ) =
              liftVertexPerm (Equiv.swap u v) * act (πV, ψ) :=
            Equiv.ext fun x => by simp [act, liftVertexPerm]
          have hg_eq : (Φ (Equiv.swap u v * πV, ψ)).1 =
              (liftVertexPerm (Equiv.swap u v)).permCongr (Φ (πV, ψ)).1 := by
            change (act (Equiv.swap u v * πV, ψ)).permCongr g₀ = _
            rw [hact', hperm_comp]; rfl
          have hesd : edgeSymDiff (Φ (πV, ψ)).1 (Φ (Equiv.swap u v * πV, ψ)).1 ≤ 4 * d := by
            rw [hg_eq]
            let S : Finset (RegHalfEdge d n) := ({u, v} : Finset (Fin n)).sigma fun _ => Finset.univ
            have hScard : #S ≤ 2 * d := by
              rw [Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin]
              exact Nat.mul_le_mul_right d Finset.card_le_two
            refine (edgeSymDiff_permCongr_invol_le (mem_profileFiber.mp (hΦ_maps _)).1
              (fun x => by simp [liftVertexPerm]) S fun x hx => ?_).trans (by omega)
            refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩
            by_contra hmem; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            exact hx (Sigma.ext (Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2) (heq_of_eq rfl))
          have hhd : hammingDist (Φ (πV, ψ)).2 (Φ (Equiv.swap u v * πV, ψ)).2 ≤ 2 := by
            refine (Finset.card_le_card (t := {u, v}) fun w hw => ?_).trans Finset.card_le_two
            by_contra hmem; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            apply (Finset.mem_filter.mp hw).2
            change τ₀ (πV.symm w) = τ₀ ((Equiv.swap u v * πV).symm w)
            have hsw : (Equiv.swap u v * πV).symm w = πV.symm w := by
              change (πV.symm * (Equiv.swap u v).symm) w = πV.symm w
              simp [Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2]
            rw [hsw]
          have hed : editDist ((Φ (πV, ψ)).1, (Φ (πV, ψ)).2, ξ)
              ((Φ (Equiv.swap u v * πV, ψ)).1, (Φ (Equiv.swap u v * πV, ψ)).2, ξ) ≤ 4 * d + 2 := by
            simpa [editDist, hammingDist] using Nat.add_le_add hesd hhd
          exact (hLip _ ⟨hΦ_maps _, hξ'⟩ _ ⟨hΦ_maps _, hξ'⟩).trans (by
            have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hed) hL.le
            push_cast at this; linarith)
    simpa only [pV, ← Finset.mul_sum, Fintype.card_fin,
      show ((4 * (d : ℝ) + 2) * L / 2 : ℝ) = (2 * (d : ℝ) + 1) * L by ring] using
      mgf_perm_uniform_le (fun πV => ∑ ψ, pψ ψ * ∑ ξ, wξ ξ * F (πV, ψ) ξ) (by positivity) hlip_V t
  have hstep1 : ∑ z : ProfileParam d n τ₀, (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ *
      Real.exp (t * ((∑ ξ, wξ ξ * F z ξ) - mP)) ≤
      Real.exp (((d : ℝ) * (n : ℝ) * (2 * L) ^ 2 +
        (n : ℝ) * ((2 * (d : ℝ) + 1) * L) ^ 2) * t ^ 2 / 2) := by
    have hmP' : mP = ∑ ψ, ∑ πV, pψ ψ * pV πV * (∑ ξ, wξ ξ * F (πV, ψ) ξ) := by
      rw [Finset.sum_comm]; dsimp only [mP]; rw [Fintype.sum_prod_type, hcardP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun πV _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ => ?_
      simp only [pV, pψ]; ring
    have hLHS : ∑ z : ProfileParam d n τ₀, (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ *
        Real.exp (t * ((∑ ξ, wξ ξ * F z ξ) - mP)) =
        ∑ ψ, ∑ πV, pψ ψ * pV πV * Real.exp (t * ((∑ ξ, wξ ξ * F (πV, ψ) ξ) - mP)) := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun πV _ => Finset.sum_congr rfl fun ψ _ => ?_
      rw [hcardP]; simp only [pV, pψ]; ring
    rw [hLHS, hmP']
    exact mgf_weighted_prod_of_slice (fun _ => by positivity) (fun πV _ => hF_ψ πV)
      (by simpa only [hmP'] using hF_V)
  have hstep2 : ∑ x : ProfileParam d n τ₀ × (Fin n → Bool),
        ((Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ x.2) * Real.exp (t * (F x.1 x.2 - mP)) ≤
      Real.exp (((n : ℝ) * (L / 2) ^ 2 +
        ((d : ℝ) * (n : ℝ) * (2 * L) ^ 2 +
          (n : ℝ) * ((2 * (d : ℝ) + 1) * L) ^ 2)) * t ^ 2 / 2) := by
    have hmP'' : mP = ∑ ξ, ∑ z : ProfileParam d n τ₀,
        wξ ξ * (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * F z ξ := by
      rw [Finset.sum_comm]; simp only [mP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ξ _ => by ring
    have hLHS : ∑ x : ProfileParam d n τ₀ × (Fin n → Bool),
          ((Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ x.2) *
            Real.exp (t * (F x.1 x.2 - mP)) =
        ∑ ξ, ∑ z : ProfileParam d n τ₀,
          wξ ξ * (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * Real.exp (t * (F z ξ - mP)) := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ξ _ => by ring
    rw [hLHS, hmP'']
    exact mgf_weighted_prod_of_slice (fun _ => by positivity) (fun z _ => hF_ξ z)
      (by simpa only [hmP''] using hstep1)
  refine hstep2.trans (Real.exp_le_exp.mpr ?_)
  have hv_le : (n : ℝ) * (L / 2) ^ 2 +
      ((d : ℝ) * (n : ℝ) * (2 * L) ^ 2 + (n : ℝ) * ((2 * (d : ℝ) + 1) * L) ^ 2) ≤
      (2 * (d : ℝ) + 2) ^ 2 * (n : ℝ) * L ^ 2 := by nlinarith [sq_nonneg L]
  have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
  nlinarith

/-- **Conditional concentration on a fixed profile (Appendix E.1, Eq. 46)**: for any realizable
integer profile `p`, any independent mark laws `ν`, and any observable `H` that is
`L`-edit-Lipschitz on supported realizations of `profileFiber d n p`, the deviation `|H - m_n(p)|`
satisfies a sub-Gaussian tail with variance proxy `(2d + 2)² n L²`. -/
theorem cond_profile_concentration {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : IntProfile Ω) (hp : (profileFiber d n p).Nonempty)
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : IsEditLipschitz {x | (x.1, x.2.1) ∈ profileFiber d n p ∧
      ∀ v, 0 < (ν v).real {x.2.2 v}} L H)
    {r : ℝ} (hr : 0 ≤ r) :
    ((uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))).prod (Measure.pi ν)).real
        {x | r ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|} ≤
      2 * Real.exp (-r ^ 2 / (2 * ((2 * (d : ℝ) + 2) ^ 2 * (n : ℝ) * L ^ 2))) := by
  have : IsProbabilityMeasure
      (uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))) :=
    isProbabilityMeasure_uniformOn (profileFiber d n p).finite_toSet hp
  by_cases hn : n = 0
  · subst hn; simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨⟨g₀, τ₀⟩, h0⟩ := hp
  obtain ⟨hΦ_maps, hfib_pos, hfib_const⟩ := profileParam_const_fiber h0
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v, (ν v).real {ξ v}
  have hwξ_nn : ∀ ξ, 0 ≤ wξ ξ := fun ξ => Finset.prod_nonneg fun v _ => measureReal_nonneg
  let F (z : ProfileParam d n τ₀) (ξ : Fin n → Bool) : ℝ :=
    H ((profileParamMap g₀ τ₀ z).1, (profileParamMap g₀ τ₀ z).2, ξ)
  let mP : ℝ := (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ *
    ∑ z : ProfileParam d n τ₀, ∑ ξ : Fin n → Bool, wξ ξ * F z ξ
  have hm_eq : mP = profileCondMean p ν H := by
    have h := avg_comp_of_const_fiber hfib_pos (fun z _ => hΦ_maps z) hfib_const
      (fun y => ∑ ξ : Fin n → Bool, wξ ξ * H (y.1, y.2, ξ))
    simpa only [mP, profileCondMean, F, wξ, Finset.card_univ] using h
  have hprob_eq : ((uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))).prod
        (Measure.pi ν)).real {x | r ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|} =
      ∑ x ∈ Finset.univ.filter (fun x : ProfileParam d n τ₀ × (Fin n → Bool) =>
          r ≤ |F x.1 x.2 - mP|),
        (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ x.2 := by
    rw [measureReal_setOf_eq_sum]
    have hL1 : ∑ x ∈ Finset.univ.filter
        (fun x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) =>
          r ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|),
        ((uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))).prod
          (Measure.pi ν)).real {x} =
        (#(profileFiber d n p) : ℝ)⁻¹ * ∑ y ∈ profileFiber d n p,
          ∑ ξ : Fin n → Bool,
            if r ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      have hF : ∑ y ∈ profileFiber d n p, (#(profileFiber d n p) : ℝ)⁻¹ *
          ∑ ξ : Fin n → Bool,
            (if r ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0) =
          ∑ y : RegPairing d n × (Fin n → Ω), if y ∈ profileFiber d n p then
            (#(profileFiber d n p) : ℝ)⁻¹ * ∑ ξ : Fin n → Bool,
              (if r ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext y; simp
      rw [hF]; refine Finset.sum_congr rfl fun y _ => ?_
      simp only [prod_pi_real_singleton, uniformOn_finset_real_singleton, wξ]
      by_cases hy : y ∈ profileFiber d n p
      · simp [hy, Finset.mul_sum, mul_ite]
      · simp [hy]
    rw [hL1, ← avg_comp_of_const_fiber hfib_pos (fun z _ => hΦ_maps z) hfib_const
      (fun y => ∑ ξ : Fin n → Bool,
        if r ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0)]
    have hR : ∑ x ∈ Finset.univ.filter (fun x : ProfileParam d n τ₀ × (Fin n → Bool) =>
          r ≤ |F x.1 x.2 - mP|),
        (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ x.2 =
        ∑ z : ProfileParam d n τ₀, ∑ ξ : Fin n → Bool,
          if r ≤ |F z ξ - mP| then (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ ξ else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hR, Finset.card_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [hm_eq, F, mul_ite, mul_zero]
  rw [hprob_eq]
  exact chernoff_abs_le_of_mgf
    (w := fun x : ProfileParam d n τ₀ × (Fin n → Bool) =>
      (Fintype.card (ProfileParam d n τ₀) : ℝ)⁻¹ * wξ x.2)
    (X := fun x => F x.1 x.2) (μ := mP) (v := (2 * (d : ℝ) + 2) ^ 2 * (n : ℝ) * L ^ 2)
    (fun x => mul_nonneg (by positivity) (hwξ_nn x.2)) (by positivity) hr
    (cond_profile_mgf h0 ν hL hLip)

end ConditionalConcentration


end Papers.arxiv_2610_40510
