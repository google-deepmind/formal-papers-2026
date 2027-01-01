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

public import Papers.PrescribedRates.Motion

/-! # Energy conservation and local continuation away from collisions -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Papers.PrescribedRates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Masses
variable (M : Masses)

/-- Twice the kinetic energy before subtracting the drift of the centre. -/
def kinetic (V : Bodies E) := M.m₁ * ‖V.1‖ ^ 2 + M.m₂ * ‖V.2.1‖ ^ 2 + M.m₃ * ‖V.2.2‖ ^ 2

end Masses

namespace Sundman
variable {Q : Bodies E}

omit [InnerProductSpace ℝ E] in
lemma lengths (h : ordinary Q) :
    0 < ‖Q.2.1 - Q.1‖ ∧ 0 < ‖Q.2.2 - Q.2.1‖ ∧ 0 < ‖Q.2.2 - Q.1‖ := by
  have ht := h.2.2
  rw [gap_sum] at ht
  exact ⟨h.1, h.2.1, ht⟩

end Sundman

variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E}

namespace Masses
lemma edge_diff {x : ℝ → E} {y : E} (hx : HasDerivAt x y t) (hp : 0 < ‖x t‖) (k : ℝ) :
    HasDerivAt (fun s => k / ‖x s‖) (-k * ⟪y, pull (x t)⟫) t := by
  have hn : HasDerivAt (fun s => ‖x s‖) (2 * ⟪x t, y⟫ / (2 * ‖x t‖)) t := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hx.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  convert! (hasDerivAt_const t k).div hn hp.ne' using 1
  rw [pull, real_inner_smul_right, real_inner_comm y]
  field_simp
  ring

/-- Each pair contributes one derivative of a reciprocal distance.
The work done by the corresponding two forces cancels it. -/
lemma rest_work (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (M.accel (q t)) t)
    (ho : Sundman.ordinary (q t)) :
    HasDerivAt (fun s => M.kinetic (v s) - 2 * M.binding (q s)) 0 t := by
  obtain ⟨ha, hb, hc⟩ := Sundman.lengths ho
  have a := edge_diff (HasDerivAt.sub hq.snd.fst hq.fst) ha (M.G * M.m₁ * M.m₂)
  have b := edge_diff (HasDerivAt.sub hq.snd.snd hq.snd.fst) hb (M.G * M.m₂ * M.m₃)
  have c := edge_diff (HasDerivAt.sub hq.snd.snd hq.fst) hc (M.G * M.m₁ * M.m₃)
  have d := (show HasDerivAt (fun u => (v u).1) (M.accel (q t)).1 t from hv.fst)
  have e := (show HasDerivAt (fun u => (v u).2.1) (M.accel (q t)).2.1 t from hv.snd.fst)
  have f := (show HasDerivAt (fun u => (v u).2.2) (M.accel (q t)).2.2 t from hv.snd.snd)
  convert! (((d.norm_sq.const_mul M.m₁).add (e.norm_sq.const_mul M.m₂)).add
    (f.norm_sq.const_mul M.m₃)).sub (((a.add b).add c).const_mul 2) using 1
  simp only [accel, Pi.sub_apply, inner_sub_left, inner_sub_right, inner_add_right, inner_neg_right,
    real_inner_smul_right]
  ring

end Masses

end Papers.PrescribedRates

end
end

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Papers.PrescribedRates.Release

theorem unique_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {f g : ℝ → X} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F (g t)) t)
    (sf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (f t))
    (sg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (g t))
    (he : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hl : LocallyLipschitzOn S F := by
    intro p hp
    have hh : ContDiffAt ℝ 1 F p := by
      rcases hp with ⟨t, ht, rfl⟩|⟨t, ht, rfl⟩
      · exact sf t ht
      exact sg t ht
    obtain ⟨K, U, hu, hK⟩ := hh.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hu, hK⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hK) cf (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    cg (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) he

theorem flow_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t ∧
        ContinuousAt (fun u => z u t) y := by
  obtain ⟨ε, he, a, r, L, K, hr, h⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α, ha, hc⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hh := closedBall_mem_nhds x (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)
  have ht : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hb := prod_mem_nhds hh (Icc_mem_nhds ht.1 ht.2)
  have htend : Tendsto α (𝓝 (x, 0)) (𝓝 x) := by
    have hα : α (x, 0) = x := (ha x (mem_of_mem_nhds hh)).1
    simpa only [ContinuousAt, hα] using (hc (x, 0) (mem_of_mem_nhds hb)).continuousAt hb
  obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp (htend.eventually hp)
  obtain ⟨l, b, h₀, h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (isOpen_Ioo.mem_nhds ht))
  refine ⟨b / 2, half_pos h₀.2, fun y t => α (y, t),?_⟩
  have hb' := ball_mem_nhds x (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)
  filter_upwards [hU, hb'] with y hy hy'
  have hb'' := mem_of_superset (isOpen_ball.mem_nhds hy') ball_subset_closedBall
  have hy'' := mem_of_mem_nhds hb''
  refine ⟨(ha y hy'').1,?_⟩
  intro t ht'
  have hv := h₁ (show t ∈ Ioo l b from
    ⟨h₀.1.trans_le ht'.1, ht'.2.trans_lt (half_lt_self h₀.2)⟩)
  refine ⟨huv (show (y, t) ∈ U ×ˢ V from ⟨hy, hv.1⟩),
    ((ha y hy'').2 t (Ioo_subset_Icc_self hv.2)).hasDerivAt (Icc_mem_nhds hv.2.1 hv.2.2),?_⟩
  have hm := prod_mem_nhds hb'' (Icc_mem_nhds hv.2.1 hv.2.2)
  have hα := (hc (y, t) (mem_of_mem_nhds hm)).continuousAt hm
  exact ContinuousAt.comp (x := y) (f := fun u : E => (u, t)) hα
    (show ContinuousAt (fun u : E => (u, t)) y by fun_prop)

theorem flow_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ContinuousAt (fun y => z y T) x ∧
      ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t := by
  obtain ⟨T, hT, z, hz⟩ := flow_tube hf hp
  refine ⟨T, hT, z, (hz.self_of_nhds.2 T (right_mem_Icc.mpr hT.le)).2.2,?_⟩
  exact hz.mono fun y hy => ⟨hy.1, fun t ht => ⟨(hy.2 t ht).1, (hy.2 t ht).2.1⟩⟩

theorem flow_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∃ z : ℝ → E, z 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z t) ∧ HasDerivAt z (F (z t)) t := by
  obtain ⟨T, hT, f, _, h⟩ := flow_family hf hp
  exact ⟨T, hT, h.mono fun y hy => ⟨f y, hy⟩⟩

/-! ## Extension past an ordinary endpoint -/

section
theorem bounded_extension {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hk : IsCompact K) {P : ℝ → (ℝ → X) → Prop} {L : ℝ} {goal : Prop}
    (hi : ∃ r z, P r z)
    (hb : ∀ t z, P t z → t ≤ L ∧ z t ∈ K)
    (hl : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ t z, P t z → z t = y →
      goal ∨ ∃ w, P (t + d) w) : goal := by
  let S := {u : ℝ | ∃ z, P u z}
  have hs : S.Nonempty := hi
  have hh : BddAbove S := ⟨L, fun _ h => by obtain ⟨z, hz⟩ := h;exact (hb _ z hz).1⟩
  obtain ⟨t, _, ht, h⟩ := exists_seq_tendsto_sSup hs hh
  choose z hz using (show ∀ n, ∃ z, P (t n) z from h)
  obtain ⟨x, hx, φ, hφ, he⟩ := hk.tendsto_subseq (x := fun n => z n (t n))
    (fun n => (hb _ _ (hz n)).2)
  obtain ⟨d, hd, hl'⟩ := hl x hx
  have hm : sSup S - d < sSup S := by linarith
  obtain ⟨n, h₁, h₂⟩ := ((he.eventually hl').and
    ((ht.comp hφ.tendsto_atTop).eventually (lt_mem_nhds hm))).exists
  rcases h₁ (t (φ n)) (z (φ n)) (hz (φ n)) rfl with hg|⟨w, hw⟩
  · exact hg
  have hn := le_csSup hh (show t (φ n) + d ∈ S from ⟨w, hw⟩)
  change sSup S - d < t (φ n) at h₂
  linarith only [h₂, hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {T d t : ℝ} {z w : ℝ → E}

/-- Join an arc to a second arc whose time zero corresponds to time T. -/
def splice (z w : ℝ → E) (T s : ℝ) := if s ≤ T then z s else w (s - T)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma before (z w : ℝ → E) (ht : t ≤ T) : splice z w T t = z t :=
  ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma after (h : w 0 = z T) (ht : T ≤ t) : splice z w T t = w (t - T) := by
  rcases ht.eq_or_lt with e|e
  · subst t;rw [before z w le_rfl, sub_self, h]
  exact ite_eq_right e.not_ge

lemma splice_derivative (ht : t ∈ Icc 0 (T + d)) (h : w 0 = z T)
    (hz : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u)
    (hw : ∀ u ∈ Icc 0 d, HasDerivAt w (F (w u)) u) :
    HasDerivAt (splice z w T) (F (splice z w T t)) t := by
  have hr (u : ℝ) (hu : u ∈ Icc T (T + d)) :
      HasDerivAt (fun a => w (a - T)) (F (w (u - T))) u :=
    HasDerivAt.comp_sub_const u T (hw (u - T)
      ⟨sub_nonneg.mpr hu.1, by linarith only [hu.2]⟩)
  rcases lt_trichotomy t T with h₁|h₁|h₁
  · rw [before z w h₁.le]
    exact (hz t ⟨ht.1, h₁.le⟩).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds h₁) fun _ hu => before z w hu)
  · subst t
    have hl : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Iic T) T := by
      rw [before z w le_rfl]
      exact (hz T ⟨ht.1, le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => before z w hu) self_mem_Iic
    have hh : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Ici T) T := by
      rw [after h le_rfl]
      exact (hr T ⟨le_rfl, ht.2⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => after h hu) self_mem_Ici
    exact (hl.union hh).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  rw [after h h₁.le]
  exact (hr t ⟨h₁.le, ht.2⟩).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds h₁) fun _ hu => after h hu)

end

/-- A nonpositive value after a positive start gives a first zero. -/
lemma first_zero {p : ℝ → ℝ} {a b u : ℝ} (hc : ContinuousOn p (Icc a b))
    (hp : 0 < p a) (hu : u ∈ Icc a b) (hn : p u ≤ 0) :
    ∃ t ∈ Ioc a b, p t = 0 ∧ ∀ x ∈ Ico a t, 0 < p x := by
  have compact := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨t, ⟨ht, sign⟩, least⟩ := compact.exists_isMinOn (f := id) ⟨u, hu, hn⟩ continuousOn_id
  change p t ≤ 0 at sign
  have h : a < t := ht.1.lt_of_ne fun e => (e ▸ hp : 0 < p t).not_ge sign
  have before (x : ℝ) (hx : x ∈ Ico a t) : 0 < p x :=
    lt_of_not_ge fun he => hx.2.not_ge
      (least (show x ∈ Icc a b ∩ p ⁻¹' Iic 0 from ⟨⟨hx.1, hx.2.le.trans ht.2⟩, he⟩))
  have lim := (hc t ht).mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsLT h) (fun _ hw => ⟨hw.1, hw.2.le.trans ht.2⟩))
  exact ⟨t, ⟨h, ht.2⟩, le_antisymm sign (ge_of_tendsto lim
    (eventually_of_mem (Ico_mem_nhdsLT h) fun _ hw => (before _ hw).le)), before⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {T r t : ℝ} {q v : ℝ → Bodies E}

/-- Positions and velocities of the three masses. -/
abbrev State (E : Type*) := Bodies E × Bodies E

/-- First order form of the Newton equations. -/
def field (M : Masses) (z : State E) : State E := (z.2, M.accel z.1)

theorem field_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 (field M) (Q, V) :=
  contDiffAt_snd.prodMk ((accel_regular M h).comp (Q, V) contDiffAt_fst)

end Papers.PrescribedRates.Release

end
end

@[expose] public section
noncomputable section
namespace Papers.PrescribedRates.Space

/-- The centre of mass as a real linear map on the three positions. -/
def centre (M : Masses) : Triple3 →ₗ[ℝ] E where
  toFun := M.center
  map_add' X Y := by
    simp only [Masses.center, Prod.fst_add, Prod.snd_add]
    module
  map_smul' r X := by
    simp only [Masses.center, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    module

end Papers.PrescribedRates.Space
end
end
