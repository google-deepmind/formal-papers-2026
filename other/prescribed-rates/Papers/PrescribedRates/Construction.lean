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

public import Papers.PrescribedRates.Rates
public import Papers.PrescribedRates.Separation

/-! ## Moving along an affine line of velocities

If the direction leaves the three radial rates unchanged and has nonzero
relative velocities on every edge, the large parameters give complete
motions. For a collinear release one transverse vector suffices.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Papers.PrescribedRates.Space.Sides.Scatter
open Turn (rates Feasible Rates)

variable {M : Masses} {P V W R : Triple3} {X U Z : E} {d : ℝ} {r : Rates}

lemma far (U : E) (hz : Z ≠ 0) : Tendsto (fun s : ℝ => ‖U + s • Z‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hp := norm_pos_iff.mpr hz
  filter_upwards [eventually_ge_atTop ((B + ‖U‖) / ‖Z‖)] with s hs
  have ha := (div_le_iff₀ hp).mp hs
  have h := norm_sub_norm_le (s • Z) (-U)
  rw [norm_neg, sub_neg_eq_add, add_comm (s • Z), norm_smul, Real.norm_eq_abs] at h
  linarith only [ha, h, mul_le_mul_of_nonneg_right (le_abs_self s) hp.le]

lemma fast (M : Masses) (U : E) (hx : 2 * d < ‖X‖) (hz : Z ≠ 0) (ht : ⟪X, Z⟫ = 0) :
    ∀ᶠ s : ℝ in atTop, Fast M d X (U + s • Z) := by
  filter_upwards [(far U hz).eventually
    (eventually_ge_atTop (2 * (d + 2 * cost M d) ^ 2 + (⟪X, U⟫ / d) ^ 2 + 1))] with s hs
  refine ⟨hx,?_⟩
  rw [inner_add_right, real_inner_smul_right, ht, mul_zero, add_zero]
  nlinarith only [hs, sq_nonneg (‖U + s • Z‖ - 1 / 2)]

lemma edges (V R : Triple3) (s : ℝ) :
    a (V + s • R) = a V + s • a R ∧ b (V + s • R) = b V + s • b R ∧
    c (V + s • R) = c V + s • c R := by
  simp only [a, b, c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  exact ⟨by module, by module, by module⟩

lemma same_rates (V : Triple3) (h : rates P R = 0) (s : ℝ) :
    rates P (V + s • R) = rates P V := by
  obtain ⟨x, y, z⟩ := edges V R s
  simp only [rates, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  simp only [rates,x,y,z,inner_add_right,real_inner_smul_right,h.1,h.2.1,h.2.2,mul_zero,add_zero]

lemma growing (M : Masses) (V : Triple3) (hd : 0 < d) (hp : 2 * d < gap P)
    (hr : Sundman.ordinary R) (h : rates P R = 0) :
    ∀ᶠ s : ℝ in atTop, Swift M d P (V + s • R) := by
  simp only [gap, lt_min_iff] at hp
  rw [ordinary_edges] at hr
  simp only [rates, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  filter_upwards [fast M (a V) hp.1 hr.1 h.1, fast M (b V) hp.2.1 hr.2.1 h.2.1,
    fast M (c V) hp.2.2 hr.2.2 h.2.2] with s x y z
  obtain ⟨e, f, g⟩ := edges V R s
  exact ⟨hd, e.symm ▸ x, f.symm ▸ y, g.symm ▸ z⟩

lemma flat (M : Masses) (hd : 0 < d) (hp : 2 * d < gap P) (hc : Collinear P)
    (hr : Feasible P r) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V ≠ rows P W := by
  have ho := (positive P).mp (by linarith only [hd, hp])
  obtain ⟨V, _, hv, _⟩ := Turn.along_line ho hc hr
  obtain ⟨z, hz, k⟩ := Turn.off_axis ho
  have hn := real_inner_self_pos.mp k
  let R := Turn.pack z z
  have h : rates P R = 0 := by
    obtain ⟨t, ht⟩ := hc
    simp only [R, rates, Turn.first, Turn.second, Congruence.last, ht,
      inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left,
      hz, mul_zero, add_zero, neg_zero]
    rfl
  have r₀ : Sundman.ordinary R := by
    rw [ordinary_edges]
    change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
    simp only [R, Turn.first, Turn.second, Turn.third, neg_ne_zero, ← two_smul ℝ]
    exact ⟨hn, hn, smul_ne_zero (by norm_num) hn⟩
  have good := growing M V hd hp r₀ h
  obtain ⟨s, hs⟩ := good.exists
  obtain ⟨t, ht, lt⟩ := (good.and ((far (a V) hn).eventually
    (eventually_gt_atTop ‖a (V + s • R)‖))).exists
  refine ⟨_, _, hs, ht, (same_rates V h s).trans hv, (same_rates V h t).trans hv,?_⟩
  intro eq
  have he := congrArg (fun a => a.1.2.2) eq
  change ⟪a (V + s • R), a (V + s • R)⟫ = ⟪a (V + t • R), a (V + t • R)⟫ at he
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (edges V R t).1] at he
  exact (pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)).ne
    (by simpa only [R, Turn.first] using he)

end Papers.PrescribedRates.Space.Sides.Scatter
end
end

/-!
## Amplifying an ambiguity

Let V and W have the same radial products and squared speeds on all
three edges, but different alternating products. Move the two velocities
out from their midpoint by the same factor. Each squared speed acquires
the same increment on the two sides of the comparison. The increment
is s(1+s) times the squared difference of the original edge velocities.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Papers.PrescribedRates.Space.Sides.Scatter
open Turn (rates Rates)

variable {P V W R : Triple3} {d : ℝ}

lemma sub_edges (V W : Triple3) :
    a (V - W) = a V - a W ∧ b (V - W) = b V - b W ∧ c (V - W) = c V - c W := by
  simp only [a, b, c, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by module, by module, by module⟩

lemma zero_rates (h : rows P V = rows P W) : rates P (V - W) = 0 := by
  obtain ⟨x, y, z⟩ := sub_edges V W
  simp only [rows, data, Prod.mk.injEq] at h
  rw [rates, x, y, z, inner_sub_right, inner_sub_right, inner_sub_right,
    h.1.2.1, h.2.1.2.1, h.2.2.2.1, sub_self, sub_self, sub_self]
  rfl

lemma distinct (hz : rates P R = 0) (hj : skew P R ≠ 0) : Sundman.ordinary R := by
  simp only [rates, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hz
  obtain ⟨x, y, z⟩ := hz
  rw [Congruence.last P, Congruence.last R, inner_neg_left, inner_neg_right,
    neg_neg, inner_add_left, inner_add_right, inner_add_right, x, y] at z
  rw [skew, real_inner_comm (b P) (a R)] at hj
  rw [ordinary_edges]
  change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
  refine ⟨fun he => hj ?_, fun he => hj ?_, fun he => hj ?_⟩
  · rw [he, inner_zero_right] at z ⊢
    linarith
  · rw [he, inner_zero_right] at z ⊢
    linarith
  · rw [Congruence.last, neg_eq_zero] at he
    have e := congrArg (fun u => ⟪a P, u⟫) he
    simp only [inner_add_right, inner_zero_right, x] at e
    linarith

lemma skew_sub (P V W : Triple3) : skew P (V - W) = skew P V - skew P W := by
  simp only [skew, (sub_edges V W).1, (sub_edges V W).2.1, inner_sub_left, inner_sub_right]
  ring

lemma skew_add (P V R : Triple3) (s : ℝ) :
    skew P (V + s • R) = skew P V + s * skew P R := by
  simp only [skew, (edges V R s).1, (edges V R s).2.1, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- The velocity change adds a common increment to the squared speed of this edge. -/
def mark (s : ℝ) (R : E) (x : ℝ × ℝ × ℝ) :=
  (x.1, x.2.1, x.2.2 + s * (1 + s) * ⟪R, R⟫)

lemma update {X V W : E} (h : data X V = data X W) (s : ℝ) :
    data X (V + s • (V - W)) = mark s (V - W) (data X V) := by
  simp only [data, Prod.mk.injEq] at h
  simp only [data,mark,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_comm W V, h.2.1, h.2.2, Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

lemma marked (h : rows P V = rows P W) (s : ℝ) :
    rows P (V + s • (V - W)) =
      (mark s (a V - a W) (rows P V).1, mark s (b V - b W) (rows P V).2.1,
       mark s (c V - c W) (rows P V).2.2) := by
  obtain ⟨x, y, z⟩ := sub_edges V W
  obtain ⟨i, j, k⟩ := edges V (V - W) s
  simp only [rows, Prod.mk.injEq] at h
  simp only [rows, i, j, k, x, y, z, update h.1, update h.2.1, update h.2.2]

lemma both (h : rows P V = rows P W) (s : ℝ) :
    rows P (V + s • (V - W)) = rows P (W + s • (W - V)) := by
  rw [marked h, marked h.symm, h, ← neg_sub (a V) (a W), ← neg_sub (b V) (b W),
    ← neg_sub (c V) (c W)]
  simp only [mark, inner_neg_left, inner_neg_right, neg_neg]

lemma recover {x y : ℝ × ℝ × ℝ} {U Z : E} {s : ℝ} (hs : 0 ≤ s)
    (u : mark s U x = mark s Z y) (v : mark (s + 1) U x = mark (s + 1) Z y) : x = y := by
  simp only [mark, Prod.mk.injEq] at u v
  refine Prod.ext u.1 (Prod.ext u.2.1 (sub_eq_zero.mp ?_))
  apply (mul_eq_zero.mp (show (2 * s + 2) * (x.2.2 - y.2.2) = 0 from ?_)).resolve_left (by linarith)
  linear_combination (s + 1) * (s + 2) * u.2.2 - s * (s + 1) * v.2.2

lemma two_times (h : rows P V = rows P W) {s : ℝ} (hs : 0 ≤ s)
    (u : Uniform P (V + s • (V - W))) (v : Uniform P (V + (s + 1) • (V - W))) : Uniform P V := by
  rw [Uniform, marked h] at u v
  exact ⟨recover hs u.1 v.1, recover hs u.2 v.2⟩

theorem triangular (M : Masses) (hd : 0 < d) (hp : 2 * d < gap P) (hn : ¬Collinear P)
    (r : Rates) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V = rows P W ∧ skew P V ≠ skew P W ∧ ¬Uniform P V := by
  have ho := (positive P).mp (by linarith only [hd, hp])
  obtain ⟨V, W, hv, hw, eq, j, u⟩ := Turn.alternatives ho hn r
  have forward := growing M V hd hp
    (distinct (zero_rates eq) (by rw [skew_sub];exact sub_ne_zero.mpr j)) (zero_rates eq)
  have reverse := growing M W hd hp
    (distinct (zero_rates eq.symm) (by rw [skew_sub];exact sub_ne_zero.mpr j.symm))
    (zero_rates eq.symm)
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((forward.and reverse).and (eventually_ge_atTop 0))
  have pick : ∃ s : ℝ, B ≤ s ∧ ¬Uniform P (V + s • (V - W)) := by
    by_contra! all
    exact u (two_times eq (hB B le_rfl).2 (all B le_rfl) (all (B + 1) (by linarith)))
  obtain ⟨s, hs, hs'⟩ := pick
  obtain ⟨⟨hu, hv'⟩, hnn⟩ := hB s hs
  refine ⟨_, _, hu, hv', (same_rates V (zero_rates eq) s).trans hv,
    (same_rates W (zero_rates eq.symm) s).trans hw, both eq s,?_, hs'⟩
  rw [skew_add, skew_add, skew_sub, skew_sub]
  intro e
  have : (1 + 2 * s) * (skew P V - skew P W) = 0 := by linear_combination e
  exact (mul_ne_zero (by linarith only [hnn]) (sub_ne_zero.mpr j)) this

end Papers.PrescribedRates.Space.Sides.Scatter
end
end

/-! ## Sharpness among motions that stay separated for all time -/
@[expose] public section
noncomputable section
open Set
namespace Papers.PrescribedRates.Space.Sides.Scatter
open Turn (Rates Feasible)

variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- Fix the actual positions, the three feasible radial rates and any
d below half the original minimum distance. Even within motions whose
three distances exceed d(1+|t|) at every real t, one fewer derivative
does not suffice to recover the three distance functions. -/
theorem separated (hr : Feasible P r) {d : ℝ} (hd : 0 < d) (hi : 2 * d < gap P) :
    ∃ V W f g, MaximalFlight M P V univ f ∧ MaximalFlight M P W univ g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      (∀ t, d * (1+|t|) < gap (f t)) ∧ (∀ t, d * (1+|t|) < gap (g t)) ∧
      Observations (order P r - 1) f g ∧ ¬ History univ univ f g := by
  by_cases hc : Collinear P
  · obtain ⟨V, W, h, k, v, w, e⟩ := flat M hd hi hc hr
    obtain ⟨f, H, hf⟩ := h.motion
    obtain ⟨g, K, hg⟩ := k.motion
    refine ⟨V, W, f, g, H, K, v, w, hf, hg,?_, fun a => e ((inputs H K hp hp).mpr a).1⟩
    rw [order, ite_eq_left hc]
    exact same_first H K hp (v.trans w.symm)
  obtain ⟨V, W, h, k, v, w, e, j, u⟩ := triangular M hd hi hc r
  obtain ⟨f, H, hf⟩ := h.motion
  obtain ⟨g, K, hg⟩ := k.motion
  refine ⟨V, W, f, g, H, K, v, w, hf, hg,?_,?_⟩
  · rw [←v]
    exact until_last hc H K hp e
  exact fun a => ((inputs H K hp hp).mpr a).2.elim j u

end Papers.PrescribedRates.Space.Sides.Scatter
end
end

@[expose] public section
noncomputable section
open Set
namespace Papers.PrescribedRates.Space.Sides
open Turn (Rates Feasible)
variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- The two histories start at the prescribed triangle or collinear triple
and have the prescribed radial rates. -/
theorem rivals (hr : Feasible P r) :
    ∃ V W D F f g, MaximalFlight M P V D f ∧ MaximalFlight M P W F g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      Observations (order P r - 1) f g ∧ ¬ History D F f g := by
  have h := (Scatter.positive _).mpr hp
  obtain ⟨V, W, f, g, H, K, v, w, _, _, eq, ne⟩ :=
    Scatter.separated M hp hr (d := Scatter.gap P / 3) (by linarith) (by linarith)
  exact ⟨V, W, univ, univ, f, g, H, K, v, w, eq, ne⟩

theorem possible : (∃ V D f, MaximalFlight M P V D f ∧ Turn.rates P V = r) ↔ Feasible P r := by
  constructor
  · rintro ⟨V, _, _, _, rfl⟩
    exact Turn.necessary P V
  intro hr
  obtain ⟨V, _, D, _, f, _, H, _, v, _⟩ := rivals M hp hr
  exact ⟨V, D, f, H, v⟩

/-- The least order for the fixed positions and rates. -/
theorem minimum (hr : Feasible P r) :
    IsLeast {n | Determines M P r n} (order P r) := by
  constructor
  · intro V Q W D F f g H K hq h
    rw [←h]
    exact (enough H K hp hq).mp
  intro n (hn : Determines M P r n)
  obtain ⟨_, _, _, _, _, _, H, K, v, _, eq, miss⟩ := rivals M hp hr
  by_contra! e
  exact miss (hn H K hp v fun i hi => eq i (by omega))

end Papers.PrescribedRates.Space.Sides
end
end
