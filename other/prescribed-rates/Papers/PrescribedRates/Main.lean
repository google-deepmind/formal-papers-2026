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

public import Papers.PrescribedRates.Construction
public import Papers.PrescribedRates.Coefficient

/-!
# Three distances at prescribed rates

All rates in the statements below are derivatives of lengths in physical time.
The auxiliary scalar equations use the corresponding radial products.
-/

@[expose] public section
noncomputable section

open Set

namespace Papers.PrescribedRates

open Space Space.Sides
open Space.Sides.Turn (Rates)

/-- Order n of the three labelled lengths at time zero, in the order AB, BC, CA. -/
def sample (n : ℕ) (f : ℝ → Triple3) : Rates :=
  (iteratedDeriv n (fun t => ‖a (f t)‖) 0,
   iteratedDeriv n (fun t => ‖b (f t)‖) 0,
   iteratedDeriv n (fun t => ‖c (f t)‖) 0)

/-- The products of initial distances with their prescribed rates. -/
def radial (P : Triple3) (s : Rates) : Rates :=
  (‖a P‖ * s.1, ‖b P‖ * s.2.1, ‖c P‖ * s.2.2)

/-- The signed relation (3) is vacuous off the line. -/
def Compatible (P : Triple3) (s : Rates) : Prop :=
  Turn.Feasible P (radial P s)

open Classical in
/-- The table on page 1, expressed in actual length rates. -/
def requiredOrder (P : Triple3) (s : Rates) : ℕ :=
  if Collinear P then 2 else if Equilateral P then if Level s then 5 else 4 else 3

/-- The comparison motion may start at different positions with any velocity. -/
def Sufficient (M : Masses) (P : Triple3) (s : Rates) (n : ℕ) : Prop :=
  ∀ ⦃V Q W D F f g⦄, MaximalFlight M P V D f → MaximalFlight M Q W F g →
    Sundman.ordinary Q → sample 1 f = s → (∀ i ≤ n, sample i f = sample i g) → History D F f g

variable {M : Masses} {P Q V W : Triple3} {s : Rates} {n : ℕ}
    {f g : ℝ → Triple3} {D F : Set ℝ}

lemma samples_iff : (∀ i ≤ n, sample i f = sample i g) ↔ Observations n f g := by
  simp only [sample, Prod.mk.injEq]
  rfl

lemma radial_injective (hp : Sundman.ordinary P) : Function.Injective (radial P) := by
  have h := (Scatter.positive P).mpr hp
  simp only [Scatter.gap, lt_min_iff] at h
  intro s t e
  simp only [radial, Prod.mk.injEq] at e
  exact Prod.ext (mul_left_cancel₀ h.1.ne' e.1)
    (Prod.ext (mul_left_cancel₀ h.2.1.ne' e.2.1) (mul_left_cancel₀ h.2.2.ne' e.2.2))

theorem rates_iff (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) :
    Turn.rates P V = radial P s ↔ sample 1 f = s := by
  have e : radial P (sample 1 f) = radial P s ↔ sample 1 f = s := (radial_injective hp).eq_iff
  rw [← e, measured H hp]
  simp only [sample, iteratedDeriv_one, radial]

lemma order_eq (hp : Sundman.ordinary P) (s : Rates) :
    order P (radial P s) = requiredOrder P s := by
  classical
  unfold order requiredOrder
  by_cases hc : Collinear P
  · simp only [hc, ↓reduceIte]
  by_cases he : Equilateral P
  · have hx : 0 < ‖a P‖ := norm_pos_iff.mpr ((ordinary_edges P).mp hp).1
    have x : ‖a P‖ = ‖b P‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.1
    have y : ‖b P‖ = ‖c P‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.2
    have e : Level (radial P s) ↔ Level s := by
      simp only [Level, radial, ← y, ← x, mul_right_inj' hx.ne']
    simp only [hc, he, ↓reduceIte]
    exact if_congr e rfl rfl
  simp only [hc, he, ↓reduceIte]

/-- Comparison at any ordinary launch. History includes equality of domains. -/
theorem comparison (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) (hr : sample 1 f = s) :
    (∀ i ≤ requiredOrder P s, sample i f = sample i g) ↔ History D F f g := by
  rw [samples_iff, ← order_eq hp, ← (rates_iff H hp).mpr hr]
  exact enough H K hp hq

/-- The compatibility condition is exactly realizability by a maximal motion. -/
theorem feasible (M : Masses) (hp : Sundman.ordinary P) (s : Rates) :
    (∃ V D f, MaximalFlight M P V D f ∧ sample 1 f = s) ↔ Compatible P s := by
  unfold Compatible
  rw [← possible M hp]
  refine ⟨?_, ?_⟩
  · rintro ⟨V, D, f, H, hs⟩
    exact ⟨V, D, f, H, (rates_iff H hp).mpr hs⟩
  rintro ⟨V, D, f, H, hs⟩
  exact ⟨V, D, f, H, (rates_iff H hp).mp hs⟩

/-- Sharpness at every feasible datum, even for two complete uniformly
separated motions. The first unequal triples have exactly the stated order. -/
theorem sharpness (M : Masses) (hp : Sundman.ordinary P) (hs : Compatible P s)
    {d : ℝ} (hd : 0 < d) (hi : 2 * d < Scatter.gap P) :
    ∃ V W f g, MaximalFlight M P V univ f ∧ MaximalFlight M P W univ g ∧
      sample 1 f = s ∧ sample 1 g = s ∧
      (∀ t, d * (1 + |t|) < Scatter.gap (f t)) ∧
      (∀ t, d * (1 + |t|) < Scatter.gap (g t)) ∧
      (∀ i < requiredOrder P s, sample i f = sample i g) ∧
      sample (requiredOrder P s) f ≠ sample (requiredOrder P s) g := by
  obtain ⟨V, W, f, g, H, K, v, w, hf, hg, eq, miss⟩ := Scatter.separated M hp hs hd hi
  have r := (rates_iff H hp).mp v
  rw [order_eq hp] at eq
  have below := samples_iff.mpr eq
  refine ⟨V, W, f, g, H, K, r, (rates_iff K hp).mp w, hf, hg, ?_, ?_⟩
  · exact fun i hi => below i (by omega)
  intro same
  apply miss
  apply (comparison H K hp hp r).mp
  intro i hi
  rcases hi.eq_or_lt with h | h
  · exact h.symm ▸ same
  exact below i (by omega)

/-- The least sufficient order over the entire class of eligible velocities. -/
theorem least (M : Masses) (hp : Sundman.ordinary P) (hs : Compatible P s) :
    IsLeast {n | Sufficient M P s n} (requiredOrder P s) := by
  have e : {n | Sufficient M P s n} = {n | Determines M P (radial P s) n} := by
    ext n
    change Sufficient M P s n ↔ Determines M P (radial P s) n
    constructor
    · intro h V Q W D F f g H K hq v eq
      exact h H K hq ((rates_iff H hp).mp v) (samples_iff.mpr eq)
    intro h V Q W D F f g H K hq v eq
    exact h H K hq ((rates_iff H hp).mpr v) (samples_iff.mp eq)
  rw [e, ← order_eq hp]
  exact minimum M hp hs

end Papers.PrescribedRates
end
end
