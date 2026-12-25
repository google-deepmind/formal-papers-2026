module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortShellEvents
public import Mathlib.Order.PiLex
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Basic.Countable.Basic

/-!
# Measurability and reflection of eligible exits

A vertex is an eligible exit if the component reached from it by taking all
subsequent steps outside the box is infinite. This depends on exterior bonds
only. A reflection acts on sites, on unoriented bonds and on configurations.
It reverses lexicographic order on the shell.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function MeasureTheory MeasurableSpace ProbabilityTheory
namespace Sandpile.Density.Shell

variable {d : ℕ} {w : Fin d → ℕ} {Ω : Type*}

noncomputable instance boundaryLexOrder : LinearOrder (Boundary w) :=
  LinearOrder.lift' (fun x : Boundary w => toLex x.val)
    (fun _ _ h => Subtype.ext (toLex.injective h))

theorem reflect_strictAnti : StrictAnti (reflect (w := w)) := by
  intro x y h
  change ∃ i, (∀ j, j < i → x.val j = y.val j) ∧ x.val i < y.val i at h
  obtain ⟨i, hprior, hi⟩ := h
  change ∃ k, (∀ j, j < k → (w j : ℤ) - y.val j = (w j : ℤ) - x.val j) ∧
    (w k : ℤ) - y.val k < (w k : ℤ) - x.val k
  exact ⟨i, fun j hj => by rw [hprior j hj], by omega⟩

private def steps (b : Bond d → Set Ω) (U : Set (Vertex d)) (x : Vertex d) :
    ℕ → Vertex d → Set Ω
  | 0, z => {_ω | x = z}
  | n+1, z => ⋃ m, steps b U x n m ∩ {ω | linked b ω U m z}

private theorem reachable_iff (b : Bond d → Set Ω) (U : Set (Vertex d))
    (x z : Vertex d) (ω : Ω) :
    Relation.ReflTransGen (linked b ω U) x z ↔ ∃ n, ω ∈ steps b U x n z := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, mem_iUnion.mpr ⟨_, hn, h⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero =>
      change x = z at hn
      subst z
      exact .refl
    | succ n ih =>
      obtain ⟨m, hm, hstep⟩ := mem_iUnion.mp hn
      exact (ih m hm).tail hstep

private theorem measurable_steps (b : Bond d → Set Ω) (U : Set (Vertex d))
    (E : Set (Bond d)) (x : Vertex d)
    (hext : ∀ (e : Bond d) u v, e.val = s(u, v) → (u = x ∨ u ∈ U) → v ∈ U → e ∈ E)
    (n : ℕ) (z : Vertex d) :
    MeasurableSet[bondField b E] (steps b U x n z) := by
  let _ : Countable (Bond d) := by unfold Bond; infer_instance
  induction n generalizing z with
  | zero =>
    by_cases h : x = z
    · simp [steps, h]
    · simp [steps, h]
  | succ n ih =>
    rw [steps]
    refine .iUnion fun m => ?_
    by_cases hm : m = x ∨ m ∈ U
    case neg =>
      have h : steps b U x n m = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro ω hω
        rcases ((reachable_iff b U x m ω).mpr ⟨n, hω⟩).cases_tail with h | ⟨_, _, h⟩
        · exact hm (Or.inl h)
        · exact hm (Or.inr h.1)
      simp [h]
    refine (ih m).inter ?_
    have heq : {ω | linked b ω U m z} =
        ⋃ e : Bond d, ⋃ _ : (z ∈ U ∧ e.val = s(m, z)), b e := by
      ext ω
      simp only [mem_ofPred_eq, linked, mem_iUnion]
      constructor
      · rintro ⟨hz, e, he, hω⟩
        exact ⟨e, ⟨hz, he⟩, hω⟩
      · rintro ⟨e, ⟨hz, he⟩, hω⟩
        exact ⟨hz, e, he, hω⟩
    rw [heq]
    refine .iUnion fun e => .iUnion fun h => ?_
    exact measurableSet_generateFrom
      ⟨e, hext e m z h.2 hm h.1, rfl⟩

/-- Countable tests suffice for an infinite component. Each test asks for
a finite path to a site outside a prescribed finite set. -/
theorem measurable_infiniteReach (b : Bond d → Set Ω) (U : Set (Vertex d))
    (E : Set (Bond d)) (x : Vertex d)
    (hext : ∀ (e : Bond d) u v, e.val = s(u, v) → (u = x ∨ u ∈ U) → v ∈ U → e ∈ E) :
    MeasurableSet[bondField b E] (infiniteReach b U x) := by
  have heq : infiniteReach b U x =
      ⋂ F : Finset (Vertex d), ⋃ z, ⋃ _ : z ∉ F, ⋃ n, steps b U x n z := by
    ext ω
    simp only [infiniteReach, mem_ofPred_eq, mem_iInter, mem_iUnion,
      ← reachable_iff]
    constructor
    · intro h F
      by_contra hn
      apply h
      refine F.finite_toSet.subset fun z hz => ?_
      by_contra he
      exact hn ⟨z, he, hz⟩
    · intro h hf
      obtain ⟨z, hz, hm⟩ := h hf.toFinset
      exact hz (hf.mem_toFinset.mpr hm)
  rw [heq]
  exact .iInter fun _ => .iUnion fun z => .iUnion fun _ =>
    .iUnion fun n => measurable_steps b U E x hext n z

/-- The state of bonds with both endpoints in the box cannot affect eligibility. -/
theorem measurable_eligible (b : Bond d → Set Ω) (x : Boundary w) :
    MeasurableSet[bondField b (exterior w)] (eligible w b x) :=
  measurable_infiniteReach b {v | ¬inside w v} (exterior w) x.val
    (fun _ _ z he _ h => ⟨z, by rw [he]; exact Sym2.mem_mk_right _ _, h⟩)

/-- Extend central reflection to the entire lattice. -/
def flipSite (w : Fin d → ℕ) (u : Vertex d) : Vertex d :=
  fun i => (w i : ℤ) - u i

theorem flipSite_involutive : Involutive (flipSite w) := by
  intro u
  funext k
  exact sub_sub_cancel _ _

private theorem inside_flip (z : Vertex d) : inside w (flipSite w z) ↔ inside w z := by
  unfold inside flipSite
  exact forall_congr' fun i => by omega

/-- The reflected bond is still a nearest-neighbor bond. -/
def flipBond (w : Fin d → ℕ) (e : Bond d) : Bond d :=
  ⟨e.val.map (flipSite w), by
    obtain ⟨u, v, huv, i, hi, he⟩ := e.property
    rw [huv, Sym2.map_mk]
    refine ⟨_, _, rfl, i, ?_, ?_⟩
    · unfold flipSite
      omega
    · intro j hj
      simp only [flipSite, he j hj]⟩

theorem flipBond_involutive : Involutive (flipBond w) := by
  intro e
  apply Subtype.ext
  change Sym2.map (flipSite w) (Sym2.map (flipSite w) e.val) = e.val
  obtain ⟨u, v, huv, _⟩ := e.property
  rw [huv, Sym2.map_mk, Sym2.map_mk, flipSite_involutive u, flipSite_involutive v]

private theorem linked_flip (b : Bond d → Set Ω) (T : Ω → Ω)
    (hT : ∀ i ω, T ω ∈ b i ↔ ω ∈ b (flipBond w i)) (ω : Ω) (u v : Vertex d) :
    linked b (T ω) {t | ¬inside w t} (flipSite w u) (flipSite w v) ↔
      linked b ω {t | ¬inside w t} u v := by
  simp only [linked, mem_ofPred_eq, inside_flip, hT]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e, he, hω⟩
    refine ⟨flipBond w e, ?_, hω⟩
    change Sym2.map (flipSite w) e.val = _
    rw [he, Sym2.map_mk, flipSite_involutive u, flipSite_involutive v]
  · rintro ⟨e, he, hω⟩
    refine ⟨flipBond w e, ?_, ?_⟩
    · change Sym2.map (flipSite w) e.val = _
      rw [he, Sym2.map_mk]
    · rwa [flipBond_involutive e]

/-- Reflection transports the entire exterior component, hence it preserves
eligibility after relabelling the shell. -/
theorem eligible_flip (b : Bond d → Set Ω) (T : Ω → Ω)
    (hT : ∀ i ω, T ω ∈ b i ↔ ω ∈ b (flipBond w i)) (x : Boundary w) (ω : Ω) :
    T ω ∈ eligible w b (reflect x) ↔ ω ∈ eligible w b x := by
  let U := {t | ¬inside w t}
  let C := fun ω z => {v | Relation.ReflTransGen (linked b ω U) z v}
  have eq : C (T ω) (flipSite w x.val) = flipSite w '' C ω x.val := by
    ext v
    constructor
    · intro hv
      have hrev : ∀ u v, linked b (T ω) U u v → linked b ω U (flipSite w u) (flipSite w v) := by
        intro u v huv
        apply (linked_flip b T hT ω _ _).mp
        rwa [flipSite_involutive u, flipSite_involutive v]
      have h : Relation.ReflTransGen (linked b ω U)
          (flipSite w (flipSite w x.val)) (flipSite w v) :=
        Relation.ReflTransGen.lift (flipSite w) hrev _ _ hv
      rw [flipSite_involutive x.val] at h
      exact ⟨flipSite w v, h, flipSite_involutive v⟩
    · rintro ⟨z, hz, rfl⟩
      exact Relation.ReflTransGen.lift (flipSite w) (fun u v =>
        (linked_flip b T hT ω u v).mpr) _ _ hz
  change (C (T ω) (flipSite w x.val)).Infinite ↔ (C ω x.val).Infinite
  rw [eq, Set.infinite_image_iff flipSite_involutive.injective.injOn]

/-- An injective relabelling of independent, equally likely bonds preserves
their joint law. Finite intersections of openings generate the whole field. -/
theorem bond_measure_preserving {Ω I : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : I → Set Ω} {p : ℝ} (hb : ∀ i, MeasurableSet (b i))
    (hi : iIndepSet b μ) (hp : ∀ i, μ.real (b i) = p)
    (hgen : mΩ = generateFrom (Set.range b)) (T : Ω → Ω) (r : I → I)
    (hr : Function.Injective r) (href : ∀ i ω, T ω ∈ b i ↔ ω ∈ b (r i)) :
    MeasurePreserving T μ μ := by
  classical
  have he (i : I) : T ⁻¹' b i = b (r i) := Set.ext (href i)
  have ht : Measurable T := by
    have h : @Measurable Ω Ω mΩ (generateFrom (Set.range b)) T := by
      apply measurable_generateFrom
      rintro s ⟨i, rfl⟩
      rw [he]
      exact hb _
    rwa [← hgen] at h
  have cylinder (s : Set Ω) (hs : s ∈ generatePiSystem (Set.range b)) :
      ∃ F : Finset I, s = ⋂ i ∈ F, b i := by
    induction hs using generatePiSystem_induction with
    | base _ hs =>
      obtain ⟨i, rfl⟩ := hs
      exact ⟨{i}, by simp⟩
    | inter _ _ _ _ _ h₁ h₂ =>
      obtain ⟨F, rfl⟩ := h₁
      obtain ⟨G, rfl⟩ := h₂
      refine ⟨F ∪ G, ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, or_imp, forall_and]
  refine ⟨ht, ext_of_generate_finite _ (hgen.trans generateFrom_generatePiSystem_eq.symm)
    (isPiSystem_generatePiSystem _) ?_ ?_⟩
  · intro s hs
    obtain ⟨F, rfl⟩ := cylinder s hs
    rw [Measure.map_apply ht (F.measurableSet_biInter fun i _ => hb i)]
    have hpre : T ⁻¹' (⋂ i ∈ F, b i) = ⋂ i ∈ F, (b ∘ r) i := by
      simp only [Set.preimage_iInter, he, Function.comp_apply]
    rw [hpre, (hi.precomp hr).meas_biInter, hi.meas_biInter]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (measureReal_eq_measureReal_iff).mp ((hp (r i)).trans (hp i).symm)
  · rw [Measure.map_apply ht MeasurableSet.univ, Set.preimage_univ]

/-- A bond is open when its coordinate is true. -/
def opens {I : Type*} (i : I) : Set (I → Bool) := {ω | ω i = true}

theorem measurable_opens {I : Type*} (i : I) : MeasurableSet (opens i) := by
  have he : Measurable (fun ω : I → Bool => ω i) := measurable_pi_apply i
  exact he (measurableSet_singleton true)

/-- Bernoulli bond percolation with opening probability p. The index set
can be infinite and the definition includes both endpoints. -/
noncomputable def iidBonds (I : Type*) (p : unitInterval) : Measure (I → Bool) :=
  Measure.infinitePi (fun _ : I => bernoulliMeasure true false p)

instance iidBonds_isProbabilityMeasure (I : Type*) (p : unitInterval) :
    IsProbabilityMeasure (iidBonds I p) := by
  unfold iidBonds
  infer_instance

private theorem iidBonds_single (I : Type*) (p : unitInterval) (i : I) :
    iidBonds I p (opens i) = bernoulliMeasure true false p {true} := by
  have h : opens i = (({i} : Finset I) : Set I).pi (fun _ => {true}) := by
    ext ω
    simp [opens]
  rw [h, iidBonds, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_singleton]

theorem iidBonds_prob (I : Type*) (p : unitInterval) (i : I) :
    (iidBonds I p).real (opens i) = (p : ℝ) := by
  rw [measureReal_def, iidBonds_single]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _)
    (by simp) (by simp)

theorem iidBonds_indep (I : Type*) (p : unitInterval) :
    iIndepSet (opens (I := I)) (iidBonds I p) := by
  refine (iIndepSet_iff_meas_biInter measurable_opens).mpr ?_
  intro F
  have h : (⋂ i ∈ F, opens i) = (F : Set I).pi (fun _ => {true}) := by
    ext ω
    simp [opens]
  simp_rw [h, iidBonds_single, iidBonds,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]

/-- Single-bond openings generate the product sigma algebra. -/
theorem opens_generate (I : Type*) :
    (inferInstance : MeasurableSpace (I → Bool)) = generateFrom (Set.range opens) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · let m : MeasurableSpace (I → Bool) := generateFrom (Set.range opens)
    have h : @Measurable (I → Bool) (I → Bool) m
        (MeasurableSpace.pi (X := fun _ : I => Bool)) id := by
      refine (measurable_pi_iff (X := fun _ : I => Bool) (g := @id (I → Bool))).mpr fun i => ?_
      have ht : MeasurableSet[m] (opens i) := measurableSet_generateFrom ⟨i, rfl⟩
      apply measurable_to_countable'
      intro v
      cases v with
      | true => exact ht
      | false =>
        have he : (fun ω : I → Bool => ω i) ⁻¹' {false} = (opens i)ᶜ := by
          ext ω
          simp [opens]
        rw [show (fun ω : I → Bool => id ω i) ⁻¹' {false} = (opens i)ᶜ from he]
        exact ht.compl
    exact fun _ hs => h hs
  · rintro _ ⟨i, rfl⟩
    exact measurable_opens i

/-- Reflect the state of every lattice bond. -/
def flipConfig (w : Fin d → ℕ) (ω : Bond d → Bool) : Bond d → Bool :=
  fun i => ω (flipBond w i)

theorem flipConfig_involutive : Involutive (flipConfig w) := by
  intro ω
  funext i
  exact congrArg ω (flipBond_involutive i)

theorem flipConfig_preserving (p : unitInterval) :
    MeasurePreserving (flipConfig w) (iidBonds (Bond d) p) (iidBonds (Bond d) p) :=
  bond_measure_preserving measurable_opens (iidBonds_indep _ p) (iidBonds_prob _ p)
    (opens_generate _) _ (flipBond w) flipBond_involutive.injective (fun _ _ => Iff.rfl)

end Sandpile.Density.Shell

end

end Papers.sandpile_density
