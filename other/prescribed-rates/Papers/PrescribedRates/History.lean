/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.Frame
public import Papers.PrescribedRates.Flow

/-! # Local invariance under a tangent vector field -/
public section
noncomputable section
open Set Filter
open scoped Topology

namespace Papers.PrescribedRates.Space.Sides.Direct

/-- Near an ordinary point the integral curve stays in a linear subspace
if the field maps the subspace to itself. Only local smoothness is used. -/
theorem tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Submodule ℝ E} {X : E → E} {z : ℝ → E} {t : ℝ}
    (inv : ∀ x ∈ S, X x ∈ S) (sm : ContDiffAt ℝ 1 X (z t))
    (sol : ∀ᶠ s in 𝓝 t, HasDerivAt z (X (z s)) s) (at_t : z t ∈ S) :
    ∀ᶠ s in 𝓝 t, z s ∈ S := by
  have := FiniteDimensional.completeSpace ℝ S
  obtain ⟨U, hu⟩ := S.exists_isCompl
  let r : E →L[ℝ] S := (S.projectionOnto U hu).toContinuousLinearMap
  let p : S := ⟨z t, at_t⟩
  let Y (x : S) := r (X x)
  have hY : ContDiffAt ℝ 1 Y p :=
    r.contDiff.contDiffAt.comp p (sm.comp p S.subtypeL.contDiff.contDiffAt)
  obtain ⟨y,hy,δ,hδ,dy⟩ := hY.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have near : ∀ᶠ s in 𝓝 t, HasDerivAt (fun u => (y u : E)) (X (y s)) s := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with s hs
    have h : (Y (y s) : E) = X (y s) :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hu (inv _ (y s).property))
    rw [← h]
    exact S.subtypeL.hasFDerivAt.comp_hasDerivAt s (dy s hs)
  have init : z t = (y t : E) := by rw [hy]
  obtain ⟨K, A, hA, hK⟩ := sm.exists_lipschitzOnWith
  have eq : z =ᶠ[𝓝 t] fun s => (y s : E) := by
    apply ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => A)
      (K := K) (Eventually.of_forall (fun _ => hK)) _ _ init
    · exact sol.and (sol.self_of_nhds.continuousAt.preimage_mem_nhds hA)
    · rw [init] at hA
      exact near.and (near.self_of_nhds.continuousAt.preimage_mem_nhds hA)
  exact eq.mono fun s hs => hs.symm ▸ (y s).property

end Papers.PrescribedRates.Space.Sides.Direct

end
end

/-! # The linear space traced by a pair of equilateral solutions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides.Direct
open Papers.PrescribedRates.Release
variable {M : Masses} {P V Q W R : Triple3} {r : ℝ}

/-- Take the three directed edges of a placement. -/
def edges : Triple3 →ₗ[ℝ] Triple3 where
  toFun p := (a p, b p, c p)
  map_add' p q := by
    simp only [a, b, c, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    exact ⟨by module, by module, by module⟩
  map_smul' s p := by
    simp only [a, b, c, Prod.smul_fst, Prod.smul_snd, smul_sub, RingHom.id_apply, Prod.smul_mk]

/-- A pair of placements, one for each motion under comparison. -/
abbrev Pair := Triple3 × Triple3

/-- Both triangles use the same two scalar coefficients. Each may translate
independently because the map to oriented edges kills translations. -/
def space (P V Q W : Triple3) : Submodule ℝ Pair :=
  (Submodule.span ℝ ({(edges P, edges Q), (edges V, edges W)} : Set Pair)).comap
    (edges.prodMap edges)

/-- Length of a linear combination of an edge and its velocity from the three Gram entries. -/
def length (i j : ℝ) (d : ℝ × ℝ × ℝ) :=
  Real.sqrt (i ^ 2 * d.1 + 2 * i * j * d.2.1 + j ^ 2 * d.2.2)

lemma edge_length (i j : ℝ) (u v : E) :
    ‖i • u + j • v‖ = length i j (data u v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  simp only [length, data, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v u]
  congr 1
  ring

lemma triangle_lengths {i j : ℝ} (h : i • edges P + j • edges V = edges R) :
    distances R = (length i j (rows P V).1, length i j (rows P V).2.1,
        length i j (rows P V).2.2) := by
  change (‖(edges R).1‖, ‖(edges R).2.1‖, ‖(edges R).2.2‖) = _
  rw [← h]
  exact Prod.ext (edge_length i j (a P) (a V)) (Prod.ext (edge_length i j (b P) (b V))
    (edge_length i j (c P) (c V)))

lemma common (hu : Uniform P V) (he : rows P V = rows Q W)
    {z : Pair} (hz : z ∈ space P V Q W) :
    ∃ r, distances z.1 = (r, r, r) ∧ distances z.2 = (r, r, r) := by
  obtain ⟨i, j, h⟩ := Submodule.mem_span_pair.mp (show (edges z.1, edges z.2) ∈
    Submodule.span ℝ ({(edges P, edges Q), (edges V, edges W)} : Set Pair) from hz)
  refine ⟨length i j (rows P V).1,?_,?_⟩
  · rw [triangle_lengths (P := P) (V := V) (i := i) (j := j) (congrArg Prod.fst h),
      ← hu.2, ← hu.1]
  · rw [triangle_lengths (P := Q) (V := W) (i := i) (j := j) (congrArg Prod.snd h),
      ← he, ← hu.2, ← hu.1]

lemma ordinary (hs : 0 < M.spread P) (h : distances P = (r, r, r)) :
    Sundman.ordinary P := by
  simp only [distances, Prod.mk.injEq] at h
  have hr : 0 < r := by
    refine lt_of_le_of_ne (h.1 ▸ norm_nonneg (P.2.1 - P.1)) ?_
    intro hz
    simp only [Masses.spread, Masses.relative, real_inner_self_eq_norm_sq,
      norm_sub_rev P.2.2 P.1, h.1, h.2.1, h.2.2, ← hz] at hs
    norm_num at hs
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  simpa only [leftGap, rightGap, norm_sub_rev P.2.2 P.1, h.1, h.2.1, h.2.2] using
    (show 0 < r ∧ 0 < r ∧ 0 < r from ⟨hr, hr, hr⟩)

lemma acceleration (M : Masses) (h : distances P = (r, r, r)) :
    edges (M.accel P) = (-total M * (r ^ 3)⁻¹) • edges P := by
  simp only [distances, Prod.mk.injEq] at h
  let k := -total M * (r ^ 3)⁻¹
  change (a (M.accel P), b (M.accel P), c (M.accel P)) = (k • a P, k • b P, k • c P)
  rw [accelA, accelB, accelC]
  simp only [a, b, c, pull, h.1, h.2.1, h.2.2, Prod.mk.injEq]
  unfold k
  exact ⟨by module, by module, by module⟩

lemma stable (M : Masses) (hu : Uniform P V) (he : rows P V = rows Q W)
    {z : Pair} (hz : z ∈ space P V Q W) :
    (M.accel z.1, M.accel z.2) ∈ space P V Q W := by
  obtain ⟨r, ha, hb⟩ := common hu he hz
  rw [space, Submodule.mem_comap, LinearMap.prodMap_apply]
  dsimp only
  rw [acceleration M ha, acceleration M hb]
  exact Submodule.smul_mem _ _ (show (edges z.1, edges z.2) ∈
    Submodule.span ℝ ({(edges P, edges Q), (edges V, edges W)} : Set Pair) from hz)

end Papers.PrescribedRates.Space.Sides.Direct

end
end

/-! # Propagation on the common time interval -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Papers.PrescribedRates.Space.Sides.Direct
open Papers.PrescribedRates.Release
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ}

/-- The joint Newton field of two independent triples with the same masses. -/
def field (M : Masses) (z : Pair × Pair) : Pair × Pair :=
  (z.2, M.accel z.1.1, M.accel z.1.2)

/-- The pair of motions and their velocities as one phase curve. -/
def path (f g : ℝ → Triple3) (s : ℝ) : Pair × Pair :=
  ((f s, g s), deriv f s, deriv g s)

/-- While both motions exist, membership is locally constant. At a possible
boundary point only the positions are known to be continuous. Membership of
the positions excludes a binary and restores continuity of the velocities. -/
lemma locally {L : Submodule ℝ Pair} {e k : ℝ} (H : Flight M e D f) (K : Flight M k F g)
    (safe : ∀ u ∈ D ∩ F, (f u, g u) ∈ L →
      Sundman.ordinary (f u) ∧ Sundman.ordinary (g u))
    (maps : ∀ {z : Pair}, z ∈ L → (M.accel z.1, M.accel z.2) ∈ L) (ht : t ∈ D ∩ F) :
    ∀ᶠ s in 𝓝 t, path f g t ∈ L.prod L ↔ path f g s ∈ L.prod L := by
  have A := H.laws _ ht.1
  have B := K.laws _ ht.2
  by_cases hp : (f t, g t) ∈ L
  · obtain ⟨oa, ob⟩ := safe t ht hp
    have sol : ∀ᶠ s in 𝓝 t, HasDerivAt (path f g) (field M (path f g s)) s := by
      filter_upwards [H.isOpen.mem_nhds ht.1, K.isOpen.mem_nhds ht.2,
        Sundman.ordinary_near A.cont oa, Sundman.ordinary_near B.cont ob] with s hs ht oa' ob'
      obtain ⟨_, df, ddf⟩ := (H.laws _ hs).regular oa'
      obtain ⟨_, dg, ddg⟩ := (K.laws _ ht).regular ob'
      exact (df.hasDerivAt.prodMk dg.hasDerivAt).prodMk (ddf.prodMk ddg)
    by_cases hv : path f g t ∈ L.prod L
    · have sm : ContDiffAt ℝ 1 (field M) (path f g t) :=
        contDiffAt_snd.prodMk
          (((accel_regular M oa).comp (f := fun z : Pair × Pair => z.1.1)
            (path f g t) contDiffAt_fst.fst).prodMk
            ((accel_regular M ob).comp (f := fun z : Pair × Pair => z.1.2)
              (path f g t) contDiffAt_fst.snd))
      have h := tangent (S := L.prod L) (fun z hz => ⟨hz.2, maps hz.1⟩) sm sol hv
      exact h.mono fun _ hs => iff_of_true hv hs
    · have h := sol.self_of_nhds.continuousAt.preimage_mem_nhds
        ((L.prod L).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hv)
      exact Filter.eventually_of_mem h fun _ hs => iff_of_false hv hs
  · have h : ∀ᶠ s in 𝓝 t, (f s, g s) ∉ L := A.cont.prodMk_nhds B.cont
      (L.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hp)
    exact h.mono fun _ hs =>
      iff_of_false (fun h' => hp h'.1) (fun h' => hs h'.1)

lemma preserve {L : Submodule ℝ Pair} {e k : ℝ} (H : Flight M e D f) (K : Flight M k F g)
    (safe : ∀ u ∈ D ∩ F, (f u, g u) ∈ L →
      Sundman.ordinary (f u) ∧ Sundman.ordinary (g u))
    (maps : ∀ {z : Pair}, z ∈ L → (M.accel z.1, M.accel z.2) ∈ L)
    (h0 : path f g 0 ∈ L.prod L) (ht : t ∈ D ∩ F) : path f g t ∈ L.prod L := by
  have hc := (H.interval.ordConnected.inter K.interval.ordConnected).isPreconnected
  let inL (u : ℝ) := path f g u ∈ L.prod L
  have hh := hc.induction₂ (fun s u => inL s ↔ inL u)
    (fun _ hs => (locally H K safe maps hs).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show 0 ∈ D ∩ F from ⟨H.origin, K.origin⟩) ht
  exact hh.mp h0

lemma initial (P V Q W : Triple3) :
    (P, Q) ∈ space P V Q W ∧ (V, W) ∈ space P V Q W := by
  unfold space
  rw [Submodule.mem_comap, Submodule.mem_comap]
  exact ⟨Submodule.subset_span (by left; rfl), Submodule.subset_span (by right; rfl)⟩

lemma span_path (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hu : Uniform P V) (he : rows P V = rows Q W) (ht : t ∈ D ∩ F) :
    path f g t ∈ (space P V Q W).prod (space P V Q W) := by
  refine preserve H.flight K.flight ?_ (stable M hu he) ?_ ht
  · intro s hs hp
    obtain ⟨r, ha, hb⟩ := common (z := (f s, g s)) hu he hp
    exact ⟨ordinary (H.flight.laws _ hs.1).apart ha, ordinary (K.flight.laws _ hs.2).apart hb⟩
  change (f 0, g 0) ∈ _ ∧ (deriv f 0, deriv g 0) ∈ _
  rw [H.position, K.position, H.velocity.deriv, K.velocity.deriv]
  exact initial P V Q W

lemma equilateral (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hu : Uniform P V) (he : rows P V = rows Q W) (ht : t ∈ D ∩ F) :
    ∃ r, distances (f t) = (r, r, r) ∧ distances (g t) = (r, r, r) := by
  exact common (z := (f t, g t)) hu he (span_path H K hu he ht).1

end Papers.PrescribedRates.Space.Sides.Direct

end
end

/-! # Identification by the three distance jets, without a global time change -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Papers.PrescribedRates.Space.Sides.Direct
open Papers.PrescribedRates.Release
open Congruence
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}

lemma rigid (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) {t : ℝ} (ht : t ∈ D) :
    distances (f t) = distances (g t) := by
  obtain ⟨_, R, x, y, _, _, eq⟩ := transport H K he
  change (‖a (f t)‖, ‖b (f t)‖, ‖c (f t)‖) = (‖a (g t)‖, ‖b (g t)‖, ‖c (g t)‖)
  simp only [← eq t ht, a_shift, b_shift, c_shift, LinearIsometryEquiv.norm_map]

lemma realize (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hm : Match P V Q W) : History D F f g := by
  have same {t} (ht : t ∈ D ∩ F) : distances (f t) = distances (g t) := by
    rcases hm with ⟨hr, hd|hu⟩
    · exact rigid H K (criterion.mpr ⟨hr, hd⟩) ht.1
    obtain ⟨_, ha, hb⟩ := equilateral H K hu hr ht
    exact ha.trans hb.symm
  have hd := Signal.same_interval H K (fun _ ht => size_from_lengths M (same ht))
  exact ⟨hd, fun _ ht => same ⟨ht, hd ▸ ht⟩⟩

lemma launch (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ Match P V Q W := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←show Three 5 (observed f) (observed g) ↔ Observations 5 f g from
    ⟨observe hf, convert_obs hf hg⟩, compare_all hf hg, rows_iff, triple_inputs H, triple_inputs K,
    skew_inputs H, skew_inputs K, uniform_inputs H, Match]

end Papers.PrescribedRates.Space.Sides.Direct

namespace Papers.PrescribedRates.Space.Sides
open Direct
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

theorem five (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ History D F f g :=
  ⟨fun h => realize H K ((launch H K ho hp).mp h), fun h => h.tests H 5⟩

theorem inputs (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Match P V Q W ↔ History D F f g :=
  ⟨realize H K, fun h => (launch H K ho hp).mp (h.tests H 5)⟩

theorem uniform_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Uniform P V ↔ ∀ t ∈ D, Equilateral (f t) := by
  constructor
  · intro hu t ht
    obtain ⟨r, hr, _⟩ := equilateral H H hu rfl (show t ∈ D ∩ D from ⟨ht, ht⟩)
    simp only [distances, Prod.mk.injEq] at hr
    simp only [Equilateral, hr.1, hr.2.1, hr.2.2, and_self]
  intro he
  have hf := dynamics H ho
  have h₁ : (observed f).a.s =ᶠ[𝓝 (0 : ℝ)] (observed f).b.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).1
  have h₂ : (observed f).b.s =ᶠ[𝓝 (0 : ℝ)] (observed f).c.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).2
  have h := (hf.regular 2).1.sizes
  exact (uniform_inputs H).mp ((second_inside hf).mp ⟨h.a.congr .rfl h₁, h.b.congr .rfl h₂⟩)

variable (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
  (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
include H K ho hp

theorem earlier (hne : ¬ EqualLengths n (observed f)) :
    Observations (n + 3) f g ↔ History D F f g := by
  refine ⟨?_, fun h => h.tests H (n + 3)⟩
  intro h
  have hf := dynamics H ho
  have hg := dynamics K hp
  obtain ⟨hr, hs⟩ := (compare_orders hf hg).mp (convert_obs hf hg h)
  rw [rows_iff, triple_inputs H, triple_inputs K] at hr
  rw [skew_inputs H, skew_inputs K] at hs
  exact realize H K ⟨hr, Or.inl (hs.resolve_right hne)⟩

theorem three (hne : ¬Equilateral P) : Observations 3 f g ↔ History D F f g := by
  apply earlier (n := 0) H K ho hp
  intro h
  apply hne
  rw [← H.position]
  exact ⟨h.ab.value, h.bc.value⟩

theorem four (hne : ¬EqualRates f) : Observations 4 f g ↔ History D F f g := by
  apply earlier (n := 1) H K ho hp
  intro h
  apply hne
  have ha := h.ab.jets 1 le_rfl
  have hb := h.bc.jets 1 le_rfl
  rw [iteratedDeriv_one, iteratedDeriv_one] at ha hb
  exact ⟨ha, hb⟩

end Papers.PrescribedRates.Space.Sides

end
end
