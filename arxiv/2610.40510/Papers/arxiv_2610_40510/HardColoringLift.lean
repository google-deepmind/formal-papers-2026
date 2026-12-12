module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (Lemma B.1 `lem:global-entropy-coercivity` and the permutation lift
used in Steps 2--3 of the proof of Lemma 4.22).
-/

public import Papers.arxiv_2610_40510.HardColoringProfile
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Monoid

/-!
# Global Entropy Coercivity Interface and Permutation Lift (Appendix B)

Formalization of the Lemma B.1 interface and the permutation lift of Appendix B of
Chen--Wang--Zhang (arXiv:2610.40510v2):
1. **Lemma B.1 (`lem:global-entropy-coercivity`)**: product-of-symmetric-groups expectation,
   entropy, restriction events (`card_restrictionEvent`), conditional `L²` norm, transposition
   Dirichlet form, and the hypothesis `GlobalEntropyCoercivityHyp` stating Lemma B.1.
2. **Step 2 of the proof of Lemma 4.22**: canonical permutation lift `liftPairing`, constant
   fiber size (`card_liftPairing_fiber`), restriction-event fiber bound
   (`card_liftPairing_restriction_le`), and vertex-permutation averaging
   (`color_stabilizer_avg_le_perm_avg`).
3. **Step 3 of the proof of Lemma 4.22**: exact transposition-to-switch identity
   (`liftPairing_update_swap`).

The global conditional `L²` bounds of Step 2 and the Dirichlet-form cancellation of Step 3 are in
`HardColoringCoercivity.lean` (`step2_condL2_sq_bound`, `step3_profile_dirichlet_le`). The KL
chain rule (`klDivQuenchedPlanted_div_n_tendsto_zero`) and Lemma 4.22
(`coloring_pointwise_rs_free_energy`) are in `HardColoringEntropy.lean`.
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Product-of-Symmetric-Groups Coercivity Interface (Lemma B.1) -/

section GlobalEntropyCoercivity

/-- Product of symmetric groups `∏_{a : Fin b} Sym(Fin (N a))`. -/
abbrev ProdPerm {b : ℕ} (N : Fin b → ℕ) : Type :=
  ∀ a : Fin b, Equiv.Perm (Fin (N a))

/-- A family of index--value pairs `S a ⊆ Fin (N a) × Fin (N a)` is consistent if each block
defines a partial bijection. -/
@[expose] def IsConsistentRestriction {b : ℕ} {N : Fin b → ℕ}
    (S : ∀ a : Fin b, Finset (Fin (N a) × Fin (N a))) : Prop :=
  ∀ a : Fin b, ∀ p₁ ∈ S a, ∀ p₂ ∈ S a, (p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)

/-- Total number of prescribed coordinate values `|S| = ∑_a |S a|`. -/
@[expose] def restrictionSize {b : ℕ} {N : Fin b → ℕ}
    (S : ∀ a : Fin b, Finset (Fin (N a) × Fin (N a))) : ℕ :=
  ∑ a : Fin b, #(S a)

/-- The restriction event `R_S = {ω ∈ ProdPerm N | ∀ a, ∀ (i, j) ∈ S a, ω a i = j}`. -/
@[expose] def restrictionEvent {b : ℕ} {N : Fin b → ℕ}
    (S : ∀ a : Fin b, Finset (Fin (N a) × Fin (N a))) : Finset (ProdPerm N) :=
  Finset.univ.filter fun ω ↦ ∀ a : Fin b, ∀ p ∈ S a, ω a p.1 = p.2

private lemma card_perm_restriction {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset (α × α)) (hT : ∀ p₁ ∈ T, ∀ p₂ ∈ T, (p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)) :
    #((Finset.univ : Finset (Equiv.Perm α)).filter fun π ↦ ∀ p ∈ T, π p.1 = p.2) =
      (Fintype.card α - #T)! := by
  classical
  let dom : Finset α := T.image Prod.fst
  let img : Finset α := T.image Prod.snd
  have hdom_card : #dom = #T := Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
    Prod.ext heq ((hT p₁ hp₁ p₂ hp₂).mp heq)
  have himg_card : #img = #T := Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
    Prod.ext ((hT p₁ hp₁ p₂ hp₂).mpr heq) heq
  have hex_y (x : {x : α // x ∈ dom}) : ∃ y : α, (x.1, y) ∈ T := by
    obtain ⟨⟨x', y⟩, hmem, hx⟩ := Finset.mem_image.mp x.2
    dsimp only at hx; subst hx; exact ⟨y, hmem⟩
  have hex_x (y : {y : α // y ∈ img}) : ∃ x : α, (x, y.1) ∈ T := by
    obtain ⟨⟨x, y'⟩, hmem, hy⟩ := Finset.mem_image.mp y.2
    dsimp only at hy; subst hy; exact ⟨x, hmem⟩
  let eT : {x : α // x ∈ dom} ≃ {y : α // y ∈ img} :=
    { toFun := fun x ↦ ⟨(hex_y x).choose, Finset.mem_image.mpr ⟨_, (hex_y x).choose_spec, rfl⟩⟩
      invFun := fun y ↦ ⟨(hex_x y).choose, Finset.mem_image.mpr ⟨_, (hex_x y).choose_spec, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext
        ((hT _ (hex_x _).choose_spec _ (hex_y x).choose_spec).mpr rfl)
      right_inv := fun y ↦ Subtype.ext
        ((hT _ (hex_y _).choose_spec _ (hex_x y).choose_spec).mp rfl) }
  have heT_mem (x : {x : α // x ∈ dom}) : (x.1, (eT x).1) ∈ T := (hex_y x).choose_spec
  have heT_eq {x y : α} (hxy : (x, y) ∈ T) :
      (eT ⟨x, Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩⟩).1 = y :=
    (hT _ (heT_mem _) _ hxy).mp rfl
  let Dc := {x : α // x ∉ dom}
  let Ic := {y : α // y ∉ img}
  have hDc_card : Fintype.card Dc = Fintype.card α - #T := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hdom_card]
  have hIc_card : Fintype.card Ic = Fintype.card α - #T := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, himg_card]
  let eFib : {π : Equiv.Perm α // ∀ p ∈ T, π p.1 = p.2} ≃ (Dc ≃ Ic) :=
    { toFun := fun ⟨π, hπ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨π x, fun him ↦ by
            obtain ⟨⟨x', y'⟩, hmem, hy⟩ := Finset.mem_image.mp him; dsimp only at hy
            have hxx' : x = x' := π.injective (hy.symm.trans (hπ _ hmem).symm)
            exact hx (hxx' ▸ Finset.mem_image.mpr ⟨(x', y'), hmem, rfl⟩)⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, fun hdm ↦ by
            obtain ⟨⟨x', y'⟩, hmem, hx⟩ := Finset.mem_image.mp hdm; dsimp only at hx
            have hyy' : y = y' := by rw [← π.apply_symm_apply y, ← hx, hπ _ hmem]
            exact hy (hyy' ▸ Finset.mem_image.mpr ⟨(x', y'), hmem, rfl⟩)⟩
          left_inv := fun _ ↦ Subtype.ext (π.symm_apply_apply _)
          right_inv := fun _ ↦ Subtype.ext (π.apply_symm_apply _) }
      invFun := fun f ↦
        ⟨{ toFun := fun x ↦ if hx : x ∈ dom then (eT ⟨x, hx⟩).1 else (f ⟨x, hx⟩).1
           invFun := fun y ↦ if hy : y ∈ img then (eT.symm ⟨y, hy⟩).1 else (f.symm ⟨y, hy⟩).1
           left_inv := fun x ↦ by
             by_cases hx : x ∈ dom
             · simp only [hx, ↓reduceDIte, (eT ⟨x, hx⟩).2, eT.symm_apply_apply]
             · simp only [hx, ↓reduceDIte, (f ⟨x, hx⟩).2]
               exact congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)
           right_inv := fun y ↦ by
             by_cases hy : y ∈ img
             · simp only [hy, ↓reduceDIte, (eT.symm ⟨y, hy⟩).2, eT.apply_symm_apply]
             · simp only [hy, ↓reduceDIte, (f.symm ⟨y, hy⟩).2]
               exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩) },
         fun ⟨x, y⟩ hxy ↦ by
           have hx : x ∈ dom := Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩
           simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, heT_eq hxy]⟩
      left_inv := fun ⟨π, hπ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        by_cases hx : x ∈ dom
        · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
          exact (hπ _ (heT_mem ⟨x, hx⟩)).symm
        · simp [hx]
      right_inv := fun f ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by simp [hx] }
  rw [← Fintype.card_subtype, Fintype.card_congr eFib,
    Fintype.card_equiv (Fintype.equivOfCardEq (hDc_card.trans hIc_card.symm)), hDc_card]

/-- Exact cardinality of a consistent restriction event on `ProdPerm N`. -/
theorem card_restrictionEvent {b : ℕ} {N : Fin b → ℕ}
    (S : ∀ a : Fin b, Finset (Fin (N a) × Fin (N a))) (hS : IsConsistentRestriction S) :
    #(restrictionEvent S) = ∏ a : Fin b, (N a - #(S a))! := by
  let e : {ω : ProdPerm N // ∀ a, ∀ p ∈ S a, ω a p.1 = p.2} ≃
      ∀ a : Fin b, {π : Equiv.Perm (Fin (N a)) // ∀ p ∈ S a, π p.1 = p.2} :=
    ⟨fun ⟨ω, hω⟩ a ↦ ⟨ω a, hω a⟩, fun f ↦ ⟨fun a ↦ (f a).1, fun a ↦ (f a).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [restrictionEvent, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fintype.card_subtype, card_perm_restriction (S a) (hS a), Fintype.card_fin]

/-- Uniform expectation `𝔼_{U}[f]` on `ProdPerm N`. -/
@[expose] noncomputable def prodPermExpect {b : ℕ} (N : Fin b → ℕ) (f : ProdPerm N → ℝ) : ℝ :=
  (Fintype.card (ProdPerm N) : ℝ)⁻¹ * ∑ ω : ProdPerm N, f ω

/-- Relative entropy `Ent_U(f) = 𝔼_U[f log f]` on `ProdPerm N` (for nonnegative density `f`). -/
@[expose] noncomputable def prodPermEntropy {b : ℕ} (N : Fin b → ℕ) (f : ProdPerm N → ℝ) : ℝ :=
  prodPermExpect N fun ω ↦ f ω * Real.log (f ω)

/-- Conditional `L²` norm `‖g‖_{L²(U | R_S)}` of `g` on the restriction event `R_S`. -/
@[expose] noncomputable def prodPermCondL2 {b : ℕ} {N : Fin b → ℕ}
    (S : ∀ a : Fin b, Finset (Fin (N a) × Fin (N a))) (g : ProdPerm N → ℝ) : ℝ :=
  Real.sqrt ((#(restrictionEvent S) : ℝ)⁻¹ * ∑ ω ∈ restrictionEvent S, g ω ^ 2)

/-- Product transposition Dirichlet form `ℰ_U(g, g)` on `ProdPerm N` (Lemma B.1). -/
@[expose] noncomputable def prodPermDirichlet {b : ℕ} (N : Fin b → ℕ) (g : ProdPerm N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin b, prodPermExpect N fun ω ↦
    ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ * ∑ x : Fin (N a), ∑ y : Fin (N a),
      if x ≠ y then (g (Function.update ω a (ω a * Equiv.swap x y)) - g ω) ^ 2 else 0

/-- **Lemma B.1 (`lem:global-entropy-coercivity`)**: global-density entropy coercivity on products
of symmetric groups. The source proves it in Appendix B from the sharp hypercontractivity theorems
of Keevash and Lifshitz (arXiv:2307.15030, Theorem 1.10) and Keller, Lifshitz, and Marcus
(J. Eur. Math. Soc. 2026, Theorem 4.10 of arXiv:2307.01356v2). It is not proved here. -/
@[expose] def GlobalEntropyCoercivityHyp : Prop :=
  ∀ (b : ℕ), 1 ≤ b → ∀ (c₀ C₀ L A K δ : ℝ),
    0 < c₀ → 0 < C₀ → 0 < L → 1 ≤ A → 0 ≤ K → 0 < δ →
    ∃ η > 0, ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (N : Fin b → ℕ),
      (∀ a : Fin b, c₀ * (n : ℝ) ≤ (N a : ℝ) ∧ (N a : ℝ) ≤ C₀ * (n : ℝ)) →
      ∀ (f : ProdPerm N → ℝ),
        (∀ ω, 0 ≤ f ω ∧ f ω ≤ Real.exp (L * (n : ℝ))) →
        prodPermExpect N f = 1 →
        (∀ S, IsConsistentRestriction S →
          prodPermCondL2 S (fun ω ↦ Real.sqrt (f ω)) ≤
            (n : ℝ) ^ (K / 2) * A ^ (restrictionSize S)) →
        δ * (n : ℝ) ≤ prodPermEntropy N f →
        η ≤ prodPermDirichlet N (fun ω ↦ Real.sqrt (f ω))

end GlobalEntropyCoercivity

/-! ### 2. Combinatorial Estimates, Permutation Lift, and Step 2 Global Bounds -/

section PermutationLift

/-- Falling-factorial ratio bound `(m - r)! / m! ≤ (e / m)^r`. -/
theorem falling_factorial_ratio_le {m r : ℕ} (hm : 1 ≤ m) (hr : r ≤ m) :
    (((m - r)! : ℕ) : ℝ) / ((m ! : ℕ) : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ r := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hr0 : r = 0
  · subst hr0; simp [div_self (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero m))]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hprod_fact : ∀ a b : ℕ, b ≤ a →
      (a ! : ℝ) / ((a - b)! : ℝ) = ∏ j ∈ Finset.range b, ((a - j : ℕ) : ℝ) := fun a b hab ↦ by
    have hnat : (a - b)! * ∏ j ∈ Finset.range b, (a - j) = a ! := by
      induction b with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, mul_comm ((a - (k + 1))!), mul_assoc]
        have hstep : (a - (k + 1))! * (a - k) = (a - k)! := by
          rw [show a - k = (a - (k + 1)) + 1 by omega, Nat.factorial_succ, mul_comm]
        rw [hstep, mul_comm, ih (by omega)]
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]
    exact_mod_cast hnat.symm
  have hr_fact : (r ! : ℝ) = ∏ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) := by
    simpa using hprod_fact r r le_rfl
  have hchoose : ((m : ℝ) / (r : ℝ)) ^ r ≤ (m ! : ℝ) / (((m - r)! : ℝ) * (r ! : ℝ)) := by
    rw [← div_div, hprod_fact m r hr, hr_fact, ← Finset.prod_div_distrib,
      show ((m : ℝ) / (r : ℝ)) ^ r = ∏ _j ∈ Finset.range r, ((m : ℝ) / (r : ℝ)) by
        rw [Finset.prod_const, Finset.card_range]]
    apply Finset.prod_le_prod₀
    · intro _ _; positivity
    · intro j hj
      have hjlt : j < r := Finset.mem_range.mp hj
      have hrj_pos : (0 : ℝ) < ((r - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hr_pos hrj_pos]
      have hnat : m * (r - j) ≤ (m - j) * r := by
        zify [show j ≤ r by omega, show j ≤ m by omega]; nlinarith
      exact_mod_cast hnat
  have hrf_ge : ((r : ℝ) / Real.exp 1) ^ r ≤ (r ! : ℝ) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos r)), div_pow,
      ← Real.exp_nat_mul, mul_one, ← Real.exp_log (pow_pos hr_pos r), ← Real.exp_sub,
      Real.log_pow]
    exact Real.exp_le_exp.mpr (log_factorial_ge r)
  have hlow : ((m : ℝ) / Real.exp 1) ^ r ≤ (m ! : ℝ) / ((m - r)! : ℝ) := by
    calc ((m : ℝ) / Real.exp 1) ^ r = ((m : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r := by
          rw [← mul_pow]; congr 1; field_simp [hr_pos.ne']
      _ ≤ ((m ! : ℝ) / (((m - r)! : ℝ) * (r ! : ℝ))) * (r ! : ℝ) :=
          mul_le_mul hchoose hrf_ge (by positivity) (by positivity)
      _ = (m ! : ℝ) / ((m - r)! : ℝ) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  rw [show (Real.exp 1 / (m : ℝ)) ^ r = (((m : ℝ) / Real.exp 1) ^ r)⁻¹ by
      rw [← inv_pow, inv_div], ← inv_div]
  exact inv_anti₀ (by positivity) hlow

/-- Odd double-factorial ratio bound `(S - 2e - 1)‼ / (S - 1)‼ ≤ (2e / S)^e`. -/
theorem odd_doubleFactorial_ratio_le {S e : ℕ} (hS : Even S) (hS2 : 2 ≤ S) (he : 2 * e ≤ S) :
    (((S - 2 * e - 1)‼ : ℕ) : ℝ) / (((S - 1)‼ : ℕ) : ℝ) ≤
      (2 * Real.exp 1 / (S : ℝ)) ^ e := by
  obtain ⟨M, rfl⟩ := hS
  have hM1 : 1 ≤ M := by omega
  have heM : e ≤ M := by omega
  have hprod_ge : ((M ! : ℕ) : ℝ) / (((M - e)! : ℕ) : ℝ) ≤
      (((M + M - 1)‼ : ℕ) : ℝ) / (((M + M - 2 * e - 1)‼ : ℕ) : ℝ) := by
    have hnat : (M + M - 2 * e - 1)‼ * (M ! / (M - e)!) ≤ (M + M - 1)‼ := by
      have hdvd : (M - e)! ∣ M ! := Nat.factorial_dvd_factorial (by omega)
      suffices h : (M + M - 2 * e - 1)‼ * M ! ≤ (M + M - 1)‼ * (M - e)! from
        Nat.le_of_mul_le_mul_right (by simpa [Nat.div_mul_cancel hdvd, mul_assoc] using h)
          (Nat.factorial_pos (M - e))
      clear hdvd
      induction e with
      | zero => simp
      | succ k ih =>
        have hk : k ≤ M := by omega
        have hstep1 : (M - k)! = (M - k) * (M - (k + 1))! := by
          rw [show M - k = (M - (k + 1)) + 1 by omega, Nat.factorial_succ]
        have hstep2 : (M + M - 2 * k - 1)‼ = (M + M - 2 * k - 1) * (M + M - 2 * (k + 1) - 1)‼ := by
          cases h0 : M - (k + 1) with
          | zero =>
            have h1 : M + M - 2 * k - 1 = 1 := by omega
            have h2 : M + M - 2 * (k + 1) - 1 = 0 := by omega
            simp [h1, h2]
          | succ t =>
            rw [show M + M - 2 * k - 1 = (2 * t + 1) + 2 by omega,
              show M + M - 2 * (k + 1) - 1 = 2 * t + 1 by omega, Nat.doubleFactorial_add_two]
        have hih := ih (by omega) hk
        rw [hstep1, hstep2] at hih
        have hge : M - k ≤ M + M - 2 * k - 1 := by omega
        have hmul : (M - k) * ((M + M - 2 * (k + 1) - 1)‼ * M !) ≤
            (M - k) * ((M + M - 1)‼ * (M - (k + 1))!) := by
          calc (M - k) * ((M + M - 2 * (k + 1) - 1)‼ * M !)
              ≤ (M + M - 2 * k - 1) * ((M + M - 2 * (k + 1) - 1)‼ * M !) :=
                Nat.mul_le_mul_right _ hge
            _ = (M + M - 2 * k - 1) * (M + M - 2 * (k + 1) - 1)‼ * M ! := (mul_assoc _ _ _).symm
            _ ≤ (M + M - 1)‼ * ((M - k) * (M - (k + 1))!) := hih
            _ = (M - k) * ((M + M - 1)‼ * (M - (k + 1))!) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hdiv : ((M ! : ℕ) : ℝ) / (((M - e)! : ℕ) : ℝ) = ((M ! / (M - e)! : ℕ) : ℝ) := by
      rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rw [hdiv, le_div_iff₀ (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)), mul_comm]
    exact_mod_cast hnat
  have hff := falling_factorial_ratio_le hM1 heM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((M + M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast, show 2 * Real.exp 1 / (2 * (M : ℝ)) = Real.exp 1 / (M : ℝ) by
    field_simp [hM_pos.ne']]
  calc (((M + M - 2 * e - 1)‼ : ℕ) : ℝ) / (((M + M - 1)‼ : ℕ) : ℝ)
      = ((((M + M - 1)‼ : ℕ) : ℝ) / (((M + M - 2 * e - 1)‼ : ℕ) : ℝ))⁻¹ := (inv_div _ _).symm
    _ ≤ (((M ! : ℕ) : ℝ) / (((M - e)! : ℕ) : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hprod_ge
    _ = (((M - e)! : ℕ) : ℝ) / ((M ! : ℕ) : ℝ) := inv_div _ _
    _ ≤ (Real.exp 1 / (M : ℝ)) ^ e := hff

/-- Exact count of pairings containing `e` disjoint prescribed half-edge pairs. -/
theorem card_pairingFinset_filter_pairs {d n e : ℕ} (hS : Even (d * n))
    (h₁ h₂ : Fin e → RegHalfEdge d n) (hinj : Function.Injective (Sum.elim h₁ h₂)) :
    #((SimpleGraph.pairingFinset (RegHalfEdge d n)).filter fun m ↦ ∀ r : Fin e, m (h₁ r) = h₂ r) =
      (d * n - 2 * e - 1)‼ := by
  classical
  let H := RegHalfEdge d n
  let Sset : Finset H := Finset.univ.image (Sum.elim h₁ h₂)
  have hS_card : #Sset = 2 * e := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]; omega
  let Hc := {h : H // h ∉ Sset}
  have hH_card : Fintype.card H = d * n := by
    rw [SimpleGraph.card_halfEdge]; simp [mul_comm]
  have hHc_card : Fintype.card Hc = 2 * (d * n / 2 - e) := by
    have hle : #Sset ≤ Fintype.card H := Finset.card_le_univ Sset
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hH_card, hS_card]
    obtain ⟨M, hM⟩ := hS; omega
  have hmem_S (r : Fin e) : h₁ r ∈ Sset ∧ h₂ r ∈ Sset :=
    ⟨Finset.mem_image.mpr ⟨Sum.inl r, Finset.mem_univ _, rfl⟩,
     Finset.mem_image.mpr ⟨Sum.inr r, Finset.mem_univ _, rfl⟩⟩
  have hne12 (r₁ r₂ : Fin e) : h₁ r₁ ≠ h₂ r₂ := fun h ↦
    Sum.inl_ne_inr (hinj h)
  have hinj1 : Function.Injective h₁ := fun r₁ r₂ h ↦ Sum.inl.inj (hinj h)
  have hinj2 : Function.Injective h₂ := fun r₁ r₂ h ↦ Sum.inr.inj (hinj h)
  let ePair : {m : Equiv.Perm H // SimpleGraph.IsPairing m ∧ ∀ r : Fin e, m (h₁ r) = h₂ r} ≃
      {m' : Equiv.Perm Hc // SimpleGraph.IsPairing m'} :=
    { toFun := fun ⟨m, hmP, hmR⟩ ↦
        have hpres : ∀ h : H, h ∉ Sset → m h ∉ Sset := fun h hh hmS ↦ by
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmS
          rcases s with r | r
          · simp only [Sum.elim_inl] at hs
            have : h = h₂ r := by rw [← hmP.apply_apply h, ← hs, hmR r]
            exact hh (this ▸ (hmem_S r).2)
          · simp only [Sum.elim_inr] at hs
            have : h = h₁ r := by rw [← hmP.apply_apply h, ← hs, ← hmR r, hmP.apply_apply]
            exact hh (this ▸ (hmem_S r).1)
        ⟨{ toFun := fun ⟨h, hh⟩ ↦ ⟨m h, hpres h hh⟩
           invFun := fun ⟨h, hh⟩ ↦ ⟨m h, hpres h hh⟩
           left_inv := fun _ ↦ Subtype.ext (hmP.apply_apply _)
           right_inv := fun _ ↦ Subtype.ext (hmP.apply_apply _) },
         ⟨fun _ ↦ Subtype.ext (hmP.apply_apply _),
          fun ⟨h, _⟩ heq ↦ hmP.apply_ne h (congrArg Subtype.val heq)⟩⟩
      invFun := fun ⟨m', hm'P⟩ ↦
        let f (h : H) : H :=
          if hh : h ∈ Sset then
            match (Finset.mem_image.mp hh).choose with
            | Sum.inl r => h₂ r
            | Sum.inr r => h₁ r
          else (m' ⟨h, hh⟩).1
        have hf1 (r : Fin e) : f (h₁ r) = h₂ r := by
          have hh := (hmem_S r).1
          simp only [f, hh, ↓reduceDIte]
          have hch := (Finset.mem_image.mp hh).choose_spec.2
          cases hs : (Finset.mem_image.mp hh).choose with
          | inl r' => rw [hs] at hch; exact congrArg h₂ (hinj1 hch)
          | inr r' => rw [hs] at hch; exact False.elim (hne12 r r' hch.symm)
        have hf2 (r : Fin e) : f (h₂ r) = h₁ r := by
          have hh := (hmem_S r).2
          simp only [f, hh, ↓reduceDIte]
          have hch := (Finset.mem_image.mp hh).choose_spec.2
          cases hs : (Finset.mem_image.mp hh).choose with
          | inl r' => rw [hs] at hch; exact False.elim (hne12 r' r hch)
          | inr r' => rw [hs] at hch; exact congrArg h₁ (hinj2 hch)
        have hfinv : ∀ h : H, f (f h) = h := fun h ↦ by
          by_cases hh : h ∈ Sset
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hh
            rcases s with r | r
            · change f (f (h₁ r)) = h₁ r; rw [hf1, hf2]
            · change f (f (h₂ r)) = h₂ r; rw [hf2, hf1]
          · have h1 : f h = (m' ⟨h, hh⟩).1 := by simp [f, hh]
            rw [h1]; simp only [f, (m' ⟨h, hh⟩).2, ↓reduceDIte]
            exact congrArg Subtype.val (hm'P.apply_apply ⟨h, hh⟩)
        have hfne : ∀ h : H, f h ≠ h := fun h ↦ by
          by_cases hh : h ∈ Sset
          · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hh
            rcases s with r | r
            · change f (h₁ r) ≠ h₁ r; rw [hf1]; exact (hne12 r r).symm
            · change f (h₂ r) ≠ h₂ r; rw [hf2]; exact hne12 r r
          · intro heq; have h1 : f h = (m' ⟨h, hh⟩).1 := by simp [f, hh]
            exact hm'P.apply_ne ⟨h, hh⟩ (Subtype.ext (h1.symm.trans heq))
        ⟨⟨f, f, hfinv, hfinv⟩, ⟨hfinv, hfne⟩, hf1⟩
      left_inv := fun ⟨m, hmP, hmR⟩ ↦ Subtype.ext <| Equiv.ext fun h ↦ by
        change (if hh : h ∈ Sset then _ else _) = m h
        split_ifs with hh
        · have hch := (Finset.mem_image.mp hh).choose_spec.2
          cases hs : (Finset.mem_image.mp hh).choose with
          | inl r' => rw [hs] at hch; simp only [Sum.elim_inl] at hch; rw [← hch, hmR r']
          | inr r' =>
            rw [hs] at hch; simp only [Sum.elim_inr] at hch; rw [← hch, ← hmR r', hmP.apply_apply]
        · rfl
      right_inv := fun ⟨m', _⟩ ↦ Subtype.ext <| Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext <| by
        simp [hh] }
  have hcard_eq : #((SimpleGraph.pairingFinset H).filter fun m ↦ ∀ r : Fin e, m (h₁ r) = h₂ r) =
      #(SimpleGraph.pairingFinset Hc) := by
    rw [show #((SimpleGraph.pairingFinset H).filter fun m ↦ ∀ r : Fin e, m (h₁ r) = h₂ r) =
        Fintype.card {m : Equiv.Perm H // SimpleGraph.IsPairing m ∧ ∀ r : Fin e, m (h₁ r) = h₂ r}
        by rw [Fintype.card_subtype]; congr 1; ext m; simp [SimpleGraph.mem_pairingFinset],
      Fintype.card_congr ePair, Fintype.card_subtype]; rfl
  rw [hcard_eq, SimpleGraph.card_pairingFinset hHc_card]
  congr 1; obtain ⟨M, hM⟩ := hS; omega

/-- Lift of a vertex permutation `π : Perm (Fin n)` to half-edges `RegHalfEdge d n`. -/
@[expose] def coloringLiftVertexPerm {d n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (RegHalfEdge d n) :=
  ⟨fun ⟨v, j⟩ ↦ ⟨π v, j⟩, fun ⟨v, j⟩ ↦ ⟨π.symm v, j⟩,
   fun ⟨v, j⟩ ↦ by simp, fun ⟨v, j⟩ ↦ by simp⟩

/-- Action of a vertex permutation `π` on a configuration-model pairing `m`. -/
@[expose] def actPairing {d n : ℕ} (π : Equiv.Perm (Fin n)) (m : RegPairing d n) :
    RegPairing d n :=
  (coloringLiftVertexPerm π).permCongr m

/-- Action of a vertex permutation `π` on a vertex coloring `σ`. -/
@[expose] def actColoring {n q : ℕ} (π : Equiv.Perm (Fin n)) (σ : Fin n → Fin q) : Fin n → Fin q :=
  fun v ↦ σ (π.symm v)

private lemma coloringLiftVertexPerm_mk {d n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) (j : Fin d) :
    coloringLiftVertexPerm (d := d) π ⟨v, j⟩ = ⟨π v, j⟩ := rfl

private lemma coloringLiftVertexPerm_symm_mk {d n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin n) (j : Fin d) :
    (coloringLiftVertexPerm (d := d) π).symm ⟨v, j⟩ = ⟨π.symm v, j⟩ := rfl

private lemma coloringLiftVertexPerm_fst {d n : ℕ} (π : Equiv.Perm (Fin n)) (h : RegHalfEdge d n) :
    (coloringLiftVertexPerm π h).1 = π h.1 := rfl

private lemma coloringLiftVertexPerm_symm_fst {d n : ℕ} (π : Equiv.Perm (Fin n))
    (h : RegHalfEdge d n) :
    ((coloringLiftVertexPerm π).symm h).1 = π.symm h.1 := rfl

private lemma actPairing_apply {d n : ℕ} (π : Equiv.Perm (Fin n)) (m : RegPairing d n)
    (h : RegHalfEdge d n) :
    actPairing π m h = coloringLiftVertexPerm π (m ((coloringLiftVertexPerm π).symm h)) := rfl

/-- Vertex permutations preserve simplicity of pairings. -/
theorem actPairing_isSimple {d n : ℕ} (π : Equiv.Perm (Fin n)) {m : RegPairing d n} :
    SimpleGraph.IsSimplePairing (actPairing π m) ↔ SimpleGraph.IsSimplePairing m := by
  have hfwd (ρ : Equiv.Perm (Fin n)) (g : RegPairing d n) (hg : SimpleGraph.IsSimplePairing g) :
      SimpleGraph.IsSimplePairing (actPairing ρ g) :=
    ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hg.1,
     fun ⟨v, j⟩ heq ↦ hg.2.1 ⟨ρ.symm v, j⟩ (ρ.injective (by
       simpa [actPairing_apply, coloringLiftVertexPerm_fst, coloringLiftVertexPerm_symm_mk] using
         heq)),
     fun ⟨v, j₁⟩ ⟨v', j₂⟩ h1 h2 ↦ by
       dsimp only at h1; subst h1
       have hfst : (g ⟨ρ.symm v, j₁⟩).1 = (g ⟨ρ.symm v, j₂⟩).1 := ρ.injective (by
         simpa [actPairing_apply, coloringLiftVertexPerm_fst, coloringLiftVertexPerm_symm_mk] using
           h2)
       have hjeq := hg.2.2 ⟨ρ.symm v, j₁⟩ ⟨ρ.symm v, j₂⟩ rfl hfst
       have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hjeq).2
       subst hj; rfl⟩
  refine ⟨fun h ↦ ?_, hfwd π m⟩
  have h1 := hfwd π.symm (actPairing π m) h
  rwa [show actPairing π.symm (actPairing π m) = m from Equiv.ext fun ⟨v, j⟩ ↦ by
    simp only [actPairing_apply, coloringLiftVertexPerm_symm_mk, Equiv.symm_symm,
      Equiv.symm_apply_apply]
    generalize m ⟨v, j⟩ = u
    rcases u with ⟨w, k⟩
    simp only [coloringLiftVertexPerm_mk, Equiv.symm_apply_apply]] at h1

/-- Vertex permutations preserve proper colorings. -/
theorem actPairing_isProper {d n q : ℕ} (π : Equiv.Perm (Fin n))
    (m : RegPairing d n) (σ : Fin n → Fin q) :
    IsProperPairingColoring (actPairing π m) (actColoring π σ) ↔ IsProperPairingColoring m σ := by
  constructor
  · intro h ⟨v, j⟩ heq
    exact h ⟨π v, j⟩ (by
      simpa [actPairing_apply, coloringLiftVertexPerm_fst, coloringLiftVertexPerm_symm_mk,
        actColoring] using heq)
  · intro h ⟨v, j⟩ heq
    exact h ⟨π.symm v, j⟩ (by
      simpa [actPairing_apply, coloringLiftVertexPerm_fst, coloringLiftVertexPerm_symm_mk,
        actColoring] using heq)

/-- Vertex permutations preserve `coloringCountPairing`. -/
theorem actPairing_coloringCount {d n q : ℕ} (π : Equiv.Perm (Fin n)) (m : RegPairing d n) :
    coloringCountPairing (q := q) (actPairing π m) = coloringCountPairing (q := q) m :=
  Finset.card_bij (fun σ _ ↦ actColoring π.symm σ)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (actPairing_isProper π m _).mp (by
      have hact : actColoring π (actColoring π.symm σ) = σ := funext fun v ↦ by
        simp [actColoring]
      rw [hact]; exact (Finset.mem_filter.mp hσ).2)⟩)
    (fun σ₁ _ σ₂ _ h ↦ funext fun v ↦ by
      have := congrFun h (π.symm v)
      simpa [actColoring] using this)
    (fun σ hσ ↦ ⟨actColoring π σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (actPairing_isProper π m σ).mpr (Finset.mem_filter.mp hσ).2⟩,
      funext fun v ↦ by simp [actColoring]⟩)

/-- Vertex permutations preserve `simpleColorablePairingsFinset`. -/
theorem actPairing_mem_simpleColorable {d n q : ℕ} (π : Equiv.Perm (Fin n))
    (m : RegPairing d n) :
    actPairing π m ∈ simpleColorablePairingsFinset d n q ↔
      m ∈ simpleColorablePairingsFinset d n q := by
  simp only [simpleColorablePairingsFinset, simplePairingsFinset, Finset.mem_filter,
    SimpleGraph.mem_pairingFinset, actPairing_isSimple, actPairing_coloringCount]
  rw [actPairing, SimpleGraph.isPairing_permCongr_iff]

/-- Vertex permutations preserve `quenchedColoringPMF`. -/
theorem actPairing_quenchedColoringPMF {d n q : ℕ} (π : Equiv.Perm (Fin n))
    (m : RegPairing d n) (σ : Fin n → Fin q) :
    quenchedColoringPMF d n q (actPairing π m, actColoring π σ) =
      quenchedColoringPMF d n q (m, σ) := by
  simp only [quenchedColoringPMF, actPairing_mem_simpleColorable, actPairing_isProper,
    actPairing_coloringCount]

/-- Vertex permutations preserve `spinProfile`. -/
theorem actPairing_spinProfile {d n q : ℕ} (π : Equiv.Perm (Fin n))
    (m : RegPairing d n) (σ : Fin n → Fin q) :
    spinProfile (actColoring π σ) (actPairing π m) = spinProfile σ m := by
  refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ funext fun b ↦ ?_)
  · exact Finset.card_bij (fun v _ ↦ π.symm v)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ π.symm.injective h)
      (fun v hv ↦ by
        have hv' : σ v = a := (Finset.mem_filter.mp hv).2
        exact ⟨π v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [actColoring] using hv'⟩,
          π.symm_apply_apply v⟩)
  · exact Finset.card_bij (fun h _ ↦ (coloringLiftVertexPerm π).symm h)
      (fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h' := (Finset.mem_filter.mp hh).2
        simpa [actPairing_apply, coloringLiftVertexPerm_fst, coloringLiftVertexPerm_symm_fst,
          actColoring] using h'⟩)
      (fun _ _ _ _ h ↦ (coloringLiftVertexPerm π).symm.injective h)
      (fun h hh ↦ ⟨coloringLiftVertexPerm π h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h' := (Finset.mem_filter.mp hh).2
        simpa [actPairing_apply, coloringLiftVertexPerm_fst, coloringLiftVertexPerm_symm_fst,
          actColoring] using h'⟩,
        (coloringLiftVertexPerm π).symm_apply_apply h⟩)

/-- Any two colorings with the same vertex spin counts differ by a vertex permutation. -/
theorem exists_perm_actColoring {n q : ℕ} {σ₀ σ : Fin n → Fin q}
    (h : vertexSpinCount σ = vertexSpinCount σ₀) :
    ∃ π : Equiv.Perm (Fin n), actColoring π σ₀ = σ := by
  let e_a (a : Fin q) : {v : Fin n // σ₀ v = a} ≃ {v : Fin n // σ v = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (congrFun h a).symm)
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv σ₀).symm.trans ((Equiv.sigmaCongrRight e_a).trans
      (Equiv.sigmaFiberEquiv σ))
  refine ⟨π, funext fun v ↦ ?_⟩
  change σ₀ (π.symm v) = σ v
  have h1 : π.symm v = ((e_a (σ v)).symm ⟨v, rfl⟩).1 := rfl
  rw [h1]; exact ((e_a (σ v)).symm ⟨v, rfl⟩).2

private lemma card_halfEdge_color {d n q : ℕ} (σ : Fin n → Fin q) (a : Fin q) :
    Fintype.card {h : RegHalfEdge d n // σ h.1 = a} = d * vertexSpinCount σ a := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun h : RegHalfEdge d n ↦ σ h.1 = a) =
      (Finset.univ.filter fun v : Fin n ↦ σ v = a).sigma (fun _ ↦ Finset.univ) by
      ext ⟨v, k⟩; simp,
    Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]; rfl

/-- Canonical bijection `Fin (d * n_a) ≃ {h : RegHalfEdge d n // σ₀ h.1 = a}`. -/
@[expose] noncomputable def colorHalfEdgeEquiv {d n q : ℕ} (σ₀ : Fin n → Fin q) (a : Fin q) :
    Fin (d * vertexSpinCount σ₀ a) ≃ {h : RegHalfEdge d n // σ₀ h.1 = a} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_halfEdge_color])

/-- Canonical global half-edge permutation `colorPerm σ₀ ω` induced by `ω ∈ ProdPerm (d * n_a)`. -/
@[expose] noncomputable def colorPerm {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) : Equiv.Perm (RegHalfEdge d n) :=
  let eH : (Σ a : Fin q, Fin (d * vertexSpinCount σ₀ a)) ≃ RegHalfEdge d n :=
    (Equiv.sigmaCongrRight (colorHalfEdgeEquiv σ₀)).trans
      (Equiv.sigmaFiberEquiv fun h : RegHalfEdge d n ↦ σ₀ h.1)
  eH.permCongr (Equiv.sigmaCongrRight ω)

private lemma colorPerm_apply {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) (a : Fin q)
    (x : Fin (d * vertexSpinCount σ₀ a)) :
    colorPerm σ₀ ω (colorHalfEdgeEquiv σ₀ a x).1 = (colorHalfEdgeEquiv σ₀ a (ω a x)).1 := by
  let eH : (Σ a : Fin q, Fin (d * vertexSpinCount σ₀ a)) ≃ RegHalfEdge d n :=
    (Equiv.sigmaCongrRight (colorHalfEdgeEquiv σ₀)).trans
      (Equiv.sigmaFiberEquiv fun h : RegHalfEdge d n ↦ σ₀ h.1)
  change eH (Equiv.sigmaCongrRight ω (eH.symm (eH ⟨a, x⟩))) = eH ⟨a, ω a x⟩
  rw [eH.symm_apply_apply]; rfl

private lemma colorPerm_color {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) (h : RegHalfEdge d n) :
    σ₀ (colorPerm σ₀ ω h).1 = σ₀ h.1 := by
  let a := σ₀ h.1
  let x := (colorHalfEdgeEquiv σ₀ a).symm ⟨h, rfl⟩
  have hx : h = (colorHalfEdgeEquiv σ₀ a x).1 := by simp [x]
  rw [hx, colorPerm_apply]; exact ((colorHalfEdgeEquiv σ₀ a (ω a x)).2).trans
    ((colorHalfEdgeEquiv σ₀ a x).2).symm

private lemma colorPerm_mul {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (ω₁ ω₂ : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) :
    colorPerm σ₀ (ω₁ * ω₂) = colorPerm σ₀ ω₁ * colorPerm σ₀ ω₂ :=
  Equiv.ext fun h ↦ by
    let a := σ₀ h.1; let x := (colorHalfEdgeEquiv σ₀ a).symm ⟨h, rfl⟩
    have hx : h = (colorHalfEdgeEquiv σ₀ a x).1 := by simp [x]
    rw [hx, Equiv.Perm.mul_apply, colorPerm_apply, colorPerm_apply, colorPerm_apply]; rfl

private lemma colorPerm_inv {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) :
    colorPerm σ₀ ω⁻¹ = (colorPerm σ₀ ω)⁻¹ := by
  apply mul_left_cancel (a := colorPerm σ₀ ω)
  rw [← colorPerm_mul, mul_inv_cancel, mul_inv_cancel]
  exact Equiv.ext fun u ↦ by
    let a := σ₀ u.1; let x := (colorHalfEdgeEquiv σ₀ a).symm ⟨u, rfl⟩
    have hx : u = (colorHalfEdgeEquiv σ₀ a x).1 := by simp [x]
    rw [hx, colorPerm_apply]; rfl

private lemma colorPerm_injective {d n q : ℕ} (σ₀ : Fin n → Fin q) :
    Function.Injective (colorPerm (d := d) σ₀) := fun ω₁ ω₂ h ↦ funext fun a ↦ Equiv.ext fun x ↦ by
  have h1 := congrArg (fun g : Equiv.Perm (RegHalfEdge d n) ↦ g (colorHalfEdgeEquiv σ₀ a x).1) h
  rw [colorPerm_apply, colorPerm_apply] at h1
  exact (colorHalfEdgeEquiv σ₀ a).injective (Subtype.ext h1)

private lemma colorPerm_update_swap {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) (a : Fin q)
    (x y : Fin (d * vertexSpinCount σ₀ a)) :
    colorPerm σ₀ (Function.update ω a (ω a * Equiv.swap x y)) =
      Equiv.swap (colorHalfEdgeEquiv σ₀ a (ω a x)).1 (colorHalfEdgeEquiv σ₀ a (ω a y)).1 *
        colorPerm σ₀ ω :=
  Equiv.ext fun h ↦ by
    let b := σ₀ h.1; let z := (colorHalfEdgeEquiv σ₀ b).symm ⟨h, rfl⟩
    have hz : h = (colorHalfEdgeEquiv σ₀ b z).1 := by simp [z]
    rw [hz, Equiv.Perm.mul_apply, colorPerm_apply, colorPerm_apply]
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self, Equiv.Perm.mul_apply]
      by_cases hzx : z = x
      · subst hzx; simp
      by_cases hzy : z = y
      · subst hzy; simp
      have hne1 : (colorHalfEdgeEquiv σ₀ b (ω b z)).1 ≠ (colorHalfEdgeEquiv σ₀ b (ω b x)).1 :=
        fun heq ↦ hzx ((ω b).injective ((colorHalfEdgeEquiv σ₀ b).injective (Subtype.ext heq)))
      have hne2 : (colorHalfEdgeEquiv σ₀ b (ω b z)).1 ≠ (colorHalfEdgeEquiv σ₀ b (ω b y)).1 :=
        fun heq ↦ hzy ((ω b).injective ((colorHalfEdgeEquiv σ₀ b).injective (Subtype.ext heq)))
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [Function.update_of_ne hba]
      have hne1 : (colorHalfEdgeEquiv σ₀ b (ω b z)).1 ≠ (colorHalfEdgeEquiv σ₀ a (ω a x)).1 :=
        fun heq ↦ hba (by
          have := congrArg (fun u : RegHalfEdge d n ↦ σ₀ u.1) heq
          rw [(colorHalfEdgeEquiv σ₀ b (ω b z)).2, (colorHalfEdgeEquiv σ₀ a (ω a x)).2] at this
          exact this)
      have hne2 : (colorHalfEdgeEquiv σ₀ b (ω b z)).1 ≠ (colorHalfEdgeEquiv σ₀ a (ω a y)).1 :=
        fun heq ↦ hba (by
          have := congrArg (fun u : RegHalfEdge d n ↦ σ₀ u.1) heq
          rw [(colorHalfEdgeEquiv σ₀ b (ω b z)).2, (colorHalfEdgeEquiv σ₀ a (ω a y)).2] at this
          exact this)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Canonical lifted pairing `M_lift ω = (colorPerm σ₀ ω).permCongr m₀`. -/
@[expose] noncomputable def liftPairing {d n q : ℕ} (σ₀ : Fin n → Fin q) (m₀ : RegPairing d n)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) : RegPairing d n :=
  (colorPerm σ₀ ω).permCongr m₀

/-- `liftPairing` maps `ProdPerm` into `compatiblePairings`. -/
theorem liftPairing_mem {d n q : ℕ} {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    {m₀ : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) :
    liftPairing σ₀ m₀ ω ∈ compatiblePairings d σ₀ E := by
  rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm₀ ⊢
  refine ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm₀.1, funext fun a ↦ funext fun b ↦ ?_⟩
  rw [← congrFun (congrFun hm₀.2 a) b]
  refine Finset.card_bij (fun h _ ↦ (colorPerm σ₀ ω).symm h)
    (fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    (fun _ _ _ _ h ↦ (colorPerm σ₀ ω).symm.injective h)
    (fun h hh ↦ ⟨colorPerm σ₀ ω h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      (colorPerm σ₀ ω).symm_apply_apply h⟩)
  · dsimp only
    rw [← colorPerm_color σ₀ ω ((colorPerm σ₀ ω).symm h), Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hh).2.1
  · dsimp only
    rw [← colorPerm_color σ₀ ω (m₀ ((colorPerm σ₀ ω).symm h))]
    exact (Finset.mem_filter.mp hh).2.2
  · dsimp only; rw [colorPerm_color σ₀ ω h]; exact (Finset.mem_filter.mp hh).2.1
  · change σ₀ (colorPerm σ₀ ω (m₀ ((colorPerm σ₀ ω).symm (colorPerm σ₀ ω h)))).1 = b
    rw [Equiv.symm_apply_apply, colorPerm_color σ₀ ω (m₀ h)]; exact (Finset.mem_filter.mp hh).2.2

/-- Updating one block of `ω` by a transposition acts on `liftPairing` by `switchPairing`. -/
theorem liftPairing_update_swap {d n q : ℕ} (σ₀ : Fin n → Fin q) (m₀ : RegPairing d n)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) (a : Fin q)
    (x y : Fin (d * vertexSpinCount σ₀ a)) :
    liftPairing σ₀ m₀ (Function.update ω a (ω a * Equiv.swap x y)) =
      switchPairing (liftPairing σ₀ m₀ ω)
        (colorHalfEdgeEquiv σ₀ a (ω a x)).1 (colorHalfEdgeEquiv σ₀ a (ω a y)).1 := by
  rw [liftPairing, switchPairing, colorPerm_update_swap, liftPairing]
  exact Equiv.ext fun h ↦ by
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.trans_apply]

private lemma liftPairing_surj {d n q : ℕ} {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    {m₀ m : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hm : m ∈ compatiblePairings d σ₀ E) (hdiag : ∀ a, E a a = 0) :
    ∃ ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a), liftPairing σ₀ m₀ ω = m := by
  classical
  have hm₀P := SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hm₀).1
  have hmP := SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hm).1
  have hE₀ := (Finset.mem_filter.mp hm₀).2
  have hEm := (Finset.mem_filter.mp hm).2
  let H₀ (a b : Fin q) := {h : RegHalfEdge d n // σ₀ h.1 = a ∧ σ₀ (m₀ h).1 = b}
  let Hm (a b : Fin q) := {h : RegHalfEdge d n // σ₀ h.1 = a ∧ σ₀ (m h).1 = b}
  have hcard (a b : Fin q) : Fintype.card (H₀ a b) = Fintype.card (Hm a b) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (congrFun (congrFun hE₀ a) b).trans (congrFun (congrFun hEm a) b).symm
  let φ_lt (a b : Fin q) : H₀ a b ≃ Hm a b := Fintype.equivOfCardEq (hcard a b)
  let swap₀ (a b : Fin q) : H₀ a b ≃ H₀ b a :=
    ⟨fun ⟨h, h1, h2⟩ ↦ ⟨m₀ h, h2, by rw [hm₀P.apply_apply]; exact h1⟩,
     fun ⟨h, h1, h2⟩ ↦ ⟨m₀ h, h2, by rw [hm₀P.apply_apply]; exact h1⟩,
     fun _ ↦ Subtype.ext (hm₀P.apply_apply _), fun _ ↦ Subtype.ext (hm₀P.apply_apply _)⟩
  let swapm (a b : Fin q) : Hm a b ≃ Hm b a :=
    ⟨fun ⟨h, h1, h2⟩ ↦ ⟨m h, h2, by rw [hmP.apply_apply]; exact h1⟩,
     fun ⟨h, h1, h2⟩ ↦ ⟨m h, h2, by rw [hmP.apply_apply]; exact h1⟩,
     fun _ ↦ Subtype.ext (hmP.apply_apply _), fun _ ↦ Subtype.ext (hmP.apply_apply _)⟩
  let ψ (a b : Fin q) : H₀ a b ≃ Hm a b :=
    if a < b then φ_lt a b else if b < a then (swap₀ a b).trans ((φ_lt b a).trans (swapm b a))
    else φ_lt a b
  have hψ_conj (a b : Fin q) (x : H₀ a b) : (ψ b a (swap₀ a b x)).1 = m (ψ a b x).1 := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have h1 : ¬ b < a := not_lt.mpr (le_of_lt hlt)
      simp only [ψ, hlt, h1, ↓reduceIte, Equiv.trans_apply]
      change m (φ_lt a b ((swap₀ b a) (swap₀ a b x))).1 = m (φ_lt a b x).1
      rw [show swap₀ b a (swap₀ a b x) = x from Subtype.ext (hm₀P.apply_apply x.1)]
    · exfalso
      have h0 : halfEdgeEdgeCount (fun h ↦ σ₀ h.1) m₀ a a = 0 :=
        (congrFun (congrFun hE₀ a) a).trans (hdiag a)
      exact (Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩).ne' h0
    · have h1 : ¬ a < b := not_lt.mpr (le_of_lt hgt)
      simp only [ψ, hgt, h1, ↓reduceIte, Equiv.trans_apply]
      exact (hmP.apply_apply (φ_lt b a (swap₀ a b x)).1).symm
  let e₀ (a : Fin q) : {h : RegHalfEdge d n // σ₀ h.1 = a} ≃ Σ b : Fin q, H₀ a b :=
    ⟨fun ⟨h, ha⟩ ↦ ⟨σ₀ (m₀ h).1, ⟨h, ha, rfl⟩⟩, fun ⟨_, ⟨h, ha, _⟩⟩ ↦ ⟨h, ha⟩,
     fun _ ↦ rfl, fun ⟨_, ⟨_, _, rfl⟩⟩ ↦ rfl⟩
  let em (a : Fin q) : {h : RegHalfEdge d n // σ₀ h.1 = a} ≃ Σ b : Fin q, Hm a b :=
    ⟨fun ⟨h, ha⟩ ↦ ⟨σ₀ (m h).1, ⟨h, ha, rfl⟩⟩, fun ⟨_, ⟨h, ha, _⟩⟩ ↦ ⟨h, ha⟩,
     fun _ ↦ rfl, fun ⟨_, ⟨_, _, rfl⟩⟩ ↦ rfl⟩
  let ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a) := fun a ↦
    (colorHalfEdgeEquiv σ₀ a).trans ((e₀ a).trans
      ((Equiv.sigmaCongrRight (ψ a)).trans ((em a).symm.trans (colorHalfEdgeEquiv σ₀ a).symm)))
  refine ⟨ω, Equiv.ext fun h ↦ ?_⟩
  have hcol (u : RegHalfEdge d n) :
      colorPerm σ₀ ω u = (ψ (σ₀ u.1) (σ₀ (m₀ u).1) ⟨u, rfl, rfl⟩).1 := by
    let a := σ₀ u.1; let x := (colorHalfEdgeEquiv σ₀ a).symm ⟨u, rfl⟩
    have hx : u = (colorHalfEdgeEquiv σ₀ a x).1 := by simp [x]
    conv_lhs => rw [hx, colorPerm_apply]
    simp only [ω, Equiv.trans_apply, Equiv.apply_symm_apply]
    change (ψ a (σ₀ (m₀ (colorHalfEdgeEquiv σ₀ a x).1).1)
      ⟨(colorHalfEdgeEquiv σ₀ a x).1, (colorHalfEdgeEquiv σ₀ a x).2, rfl⟩).1 =
      (ψ (σ₀ u.1) (σ₀ (m₀ u).1) ⟨u, rfl, rfl⟩).1
    have hstep : ∀ {b₁ b₂ : Fin q} (_ : b₁ = b₂) {x₁ : H₀ a b₁} {x₂ : H₀ a b₂},
        x₁.1 = x₂.1 → (ψ a b₁ x₁).1 = (ψ a b₂ x₂).1 := by
      rintro b _ rfl x₁ x₂ h1; rw [Subtype.ext h1]
    exact hstep (congrArg (fun v : RegHalfEdge d n ↦ σ₀ (m₀ v).1) hx.symm) hx.symm
  change colorPerm σ₀ ω (m₀ ((colorPerm σ₀ ω).symm h)) = m h
  set u := (colorPerm σ₀ ω).symm h
  have hu : colorPerm σ₀ ω u = h := (colorPerm σ₀ ω).apply_symm_apply h
  rw [← hu, hcol (m₀ u), hcol u]
  have hconj := hψ_conj (σ₀ u.1) (σ₀ (m₀ u).1) ⟨u, rfl, rfl⟩
  rw [← hconj]
  have hstep : ∀ {b a₁ a₂ : Fin q} (_ : a₁ = a₂) {x₁ : H₀ b a₁} {x₂ : H₀ b a₂},
      x₁.1 = x₂.1 → (ψ b a₁ x₁).1 = (ψ b a₂ x₂).1 := by
    rintro b a _ rfl x₁ x₂ hx; rw [Subtype.ext hx]
  exact hstep (congrArg (fun v : RegHalfEdge d n ↦ σ₀ v.1) (hm₀P.apply_apply u)) rfl

/-- Every compatible pairing has constant `liftPairing`-fiber size `∏_{a < b} E_{ab}!`. -/
theorem card_liftPairing_fiber {d n q : ℕ} {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    {m₀ m : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hm : m ∈ compatiblePairings d σ₀ E)
    (hfeas : IsFeasibleProfile n d q (vertexSpinCount σ₀) E) (hdiag : ∀ a, E a a = 0) :
    #((Finset.univ : Finset (ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a))).filter
        fun ω ↦ liftPairing σ₀ m₀ ω = m) =
      ∏ p ∈ strictUpperPairs q, (E p.1 p.2)! := by
  let N : Fin q → ℕ := fun a ↦ d * vertexSpinCount σ₀ a
  have hconst (m₁ m₂ : RegPairing d n) (hm₁ : m₁ ∈ compatiblePairings d σ₀ E)
      (hm₂ : m₂ ∈ compatiblePairings d σ₀ E) :
      #((Finset.univ : Finset (ProdPerm N)).filter fun ω ↦ liftPairing σ₀ m₀ ω = m₁) =
        #((Finset.univ : Finset (ProdPerm N)).filter fun ω ↦ liftPairing σ₀ m₀ ω = m₂) := by
    obtain ⟨ω₁, hω₁⟩ := liftPairing_surj hm₀ hm₁ hdiag
    obtain ⟨ω₂, hω₂⟩ := liftPairing_surj hm₀ hm₂ hdiag
    have hact (ρ₁ ρ₂ ω : ProdPerm N)
        (heq : (colorPerm σ₀ ω).permCongr m₀ = (colorPerm σ₀ ρ₁).permCongr m₀) :
        liftPairing σ₀ m₀ (ρ₂ * ρ₁⁻¹ * ω) = (colorPerm σ₀ ρ₂).permCongr m₀ := by
      rw [liftPairing, colorPerm_mul, colorPerm_mul, colorPerm_inv]
      refine Equiv.ext fun h ↦ ?_
      have h1 := congrArg (fun g : RegPairing d n ↦
        (colorPerm σ₀ ρ₂) ((colorPerm σ₀ ρ₁).symm
          (g ((colorPerm σ₀ ρ₁) ((colorPerm σ₀ ρ₂).symm h))))) heq
      simpa only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_def,
        Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply] using h1
    refine Finset.card_bij (fun ω _ ↦ ω₂ * ω₁⁻¹ * ω)
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hact ω₁ ω₂ ω ((Finset.mem_filter.mp hω).2.trans hω₁.symm)).trans hω₂⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun ω hω ↦ ⟨ω₁ * ω₂⁻¹ * ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hact ω₂ ω₁ ω ((Finset.mem_filter.mp hω).2.trans hω₂.symm)).trans hω₁⟩, by group⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ProdPerm N)))
    (t := compatiblePairings d σ₀ E) (f := liftPairing σ₀ m₀) fun ω _ ↦ liftPairing_mem hm₀ ω
  rw [Finset.sum_congr rfl fun m' hm' ↦ hconst m' m hm' hm, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_pi] at hsum
  have hcard_prod : (∏ a : Fin q, Fintype.card (Equiv.Perm (Fin (N a)))) =
      ∏ a : Fin q, (d * vertexSpinCount σ₀ a)! := Finset.prod_congr rfl fun a _ ↦ by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hmul := card_compatiblePairings_mul d σ₀ E hfeas
  rw [show (∏ a : Fin q, (E a a)‼) = 1 from Finset.prod_eq_one fun a _ ↦ by simp [hdiag a],
    mul_one] at hmul
  rw [hcard_prod, ← hmul] at hsum
  have hpos : 0 < #(compatiblePairings d σ₀ E) := Finset.card_pos.mpr ⟨m, hm⟩
  exact Nat.eq_of_mul_eq_mul_left hpos hsum.symm

/-- **Step 2 fiber bound**: for any consistent restriction `S` on `ProdPerm (d * n_a)` and any
`m ∈ compatiblePairings d σ₀ E`, every doubly-pinned edge of `m₀` is forced into `m`, and the
restricted fiber size is bounded by `∏_{a < b} (E_{ab} - s_{ab})!`. -/
theorem card_liftPairing_restriction_le {d n q : ℕ} {σ₀ : Fin n → Fin q}
    {E : Fin q → Fin q → ℕ} {m₀ : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hdiag : ∀ a, E a a = 0)
    (S : ∀ a : Fin q, Finset (Fin (d * vertexSpinCount σ₀ a) × Fin (d * vertexSpinCount σ₀ a)))
    (hS : IsConsistentRestriction S) :
    let U : Finset (RegHalfEdge d n) := Finset.univ.filter fun h ↦
      ∃ p ∈ S (σ₀ h.1), h = (colorHalfEdgeEquiv σ₀ (σ₀ h.1) p.1).1
    let Hlt (a b : Fin q) : Finset (RegHalfEdge d n) :=
      Finset.univ.filter fun h ↦ σ₀ h.1 = a ∧ σ₀ (m₀ h).1 = b
    let T (a b : Fin q) : Finset (RegHalfEdge d n) :=
      (Hlt a b).filter fun h ↦ h ∈ U ∨ m₀ h ∈ U
    let E₂ : Finset (RegHalfEdge d n) :=
      Finset.univ.filter fun h ↦ σ₀ h.1 < σ₀ (m₀ h).1 ∧ h ∈ U ∧ m₀ h ∈ U
    (∑ p ∈ strictUpperPairs q, #(T p.1 p.2)) + #E₂ = restrictionSize S ∧
      (∀ p ∈ strictUpperPairs q, #(T p.1 p.2) ≤ E p.1 p.2) ∧
      ∃ ψ : RegHalfEdge d n → RegHalfEdge d n,
        (∀ h ∈ U, ∀ ω ∈ restrictionEvent S, colorPerm σ₀ ω h = ψ h) ∧
        Set.InjOn ψ (U : Set (RegHalfEdge d n)) ∧
        (∀ m : RegPairing d n,
          ((∃ ω ∈ restrictionEvent S, liftPairing σ₀ m₀ ω = m) →
            ∀ h ∈ E₂, m (ψ h) = ψ (m₀ h)) ∧
          #((restrictionEvent S).filter fun ω ↦ liftPairing σ₀ m₀ ω = m) ≤
            ∏ p ∈ strictUpperPairs q, (E p.1 p.2 - #(T p.1 p.2))!) := by
  classical
  intro U Hlt T E₂
  have hm₀P := SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hm₀).1
  have hE₀ := (Finset.mem_filter.mp hm₀).2
  have hHlt_card (a b : Fin q) : #(Hlt a b) = E a b := congrFun (congrFun hE₀ a) b
  have hne_col (h : RegHalfEdge d n) : σ₀ h.1 ≠ σ₀ (m₀ h).1 := fun heq ↦ by
    have h0 : halfEdgeEdgeCount (fun u ↦ σ₀ u.1) m₀ (σ₀ h.1) (σ₀ h.1) = 0 :=
      (congrFun (congrFun hE₀ (σ₀ h.1)) (σ₀ h.1)).trans (hdiag _)
    exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heq.symm⟩⟩).ne' h0
  have hU_card : #U = restrictionSize S := by
    let g : (Σ a : Fin q, {p : Fin (d * vertexSpinCount σ₀ a) × Fin (d * vertexSpinCount σ₀ a) //
        p ∈ S a}) → RegHalfEdge d n := fun ⟨a, ⟨p, _⟩⟩ ↦ (colorHalfEdgeEquiv σ₀ a p.1).1
    have hU_eq : U = Finset.univ.image g := by
      ext h; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Sigma.exists, Subtype.exists, g]
      constructor
      · rintro ⟨p, hp, heq⟩; exact ⟨σ₀ h.1, p, hp, heq.symm⟩
      · rintro ⟨a, p, hp, rfl⟩
        have hc : σ₀ (colorHalfEdgeEquiv σ₀ a p.1).1.1 = a := (colorHalfEdgeEquiv σ₀ a p.1).2
        rw [hc]; exact ⟨p, hp, rfl⟩
    have hg_inj : Function.Injective g := fun ⟨a₁, ⟨p₁, hp₁⟩⟩ ⟨a₂, ⟨p₂, hp₂⟩⟩ heq ↦ by
      have ha : a₁ = a₂ := by
        have := congrArg (fun u : RegHalfEdge d n ↦ σ₀ u.1) heq
        rwa [(colorHalfEdgeEquiv σ₀ a₁ p₁.1).2, (colorHalfEdgeEquiv σ₀ a₂ p₂.1).2] at this
      subst ha
      have h1 : p₁.1 = p₂.1 := (colorHalfEdgeEquiv σ₀ a₁).injective (Subtype.ext heq)
      have h2 : p₁.2 = p₂.2 := (hS a₁ p₁ hp₁ p₂ hp₂).mp h1
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext h1 h2)))
    rw [hU_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun a _ ↦ Fintype.card_coe (S a)
  have hsum_T : (∑ p ∈ strictUpperPairs q, #(T p.1 p.2)) + #E₂ = restrictionSize S := by
    rw [← hU_card]
    let A : Finset (RegHalfEdge d n) :=
      Finset.univ.filter fun h ↦ σ₀ h.1 < σ₀ (m₀ h).1 ∧ (h ∈ U ∨ m₀ h ∈ U)
    have hA_eq : ∑ p ∈ strictUpperPairs q, #(T p.1 p.2) = #A := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun h : RegHalfEdge d n ↦ (σ₀ h.1, σ₀ (m₀ h).1))
        (t := strictUpperPairs q) (fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hh).2.1⟩)]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ congrArg Finset.card ?_
      ext h; simp only [T, Hlt, A, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      have hlt : a < b := (Finset.mem_filter.mp hab).2
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by rw [h1, h2]; exact hlt, h3⟩, h1, h2⟩,
        fun ⟨⟨_, h3⟩, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hA_eq]
    have hU_split : #U = #(U.filter fun h ↦ σ₀ h.1 < σ₀ (m₀ h).1) +
        #(U.filter fun h ↦ σ₀ (m₀ h).1 < σ₀ h.1) := by
      rw [← Finset.card_filter_add_card_filter_not (s := U) (p := fun h ↦ σ₀ h.1 < σ₀ (m₀ h).1)]
      congr 2; ext h; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, hnl⟩ ↦ ⟨hu, lt_of_le_of_ne (not_lt.mp hnl) (hne_col h).symm⟩,
        fun ⟨hu, hlt⟩ ↦ ⟨hu, not_lt.mpr (le_of_lt hlt)⟩⟩
    have hU_gt : #(U.filter fun h ↦ σ₀ (m₀ h).1 < σ₀ h.1) =
        #(Finset.univ.filter fun h : RegHalfEdge d n ↦ σ₀ h.1 < σ₀ (m₀ h).1 ∧ m₀ h ∈ U) :=
      Finset.card_bij (fun h _ ↦ m₀ h)
        (fun h hh ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hm₀P.apply_apply]; exact (Finset.mem_filter.mp hh).2,
          by rw [hm₀P.apply_apply]; exact (Finset.mem_filter.mp hh).1⟩)
        (fun _ _ _ _ h ↦ m₀.injective h)
        (fun h hh ↦ ⟨m₀ h, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).2.2, by
          rw [hm₀P.apply_apply]; exact (Finset.mem_filter.mp hh).2.1⟩, hm₀P.apply_apply h⟩)
    rw [hU_split, hU_gt]
    let B₁ := Finset.univ.filter fun h : RegHalfEdge d n ↦ σ₀ h.1 < σ₀ (m₀ h).1 ∧ h ∈ U
    let B₂ := Finset.univ.filter fun h : RegHalfEdge d n ↦ σ₀ h.1 < σ₀ (m₀ h).1 ∧ m₀ h ∈ U
    have h1 : U.filter (fun h ↦ σ₀ h.1 < σ₀ (m₀ h).1) = B₁ := by ext h; simp [B₁, and_comm]
    have h2 : A = B₁ ∪ B₂ := by ext h; simp only [A, B₁, B₂, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; tauto
    have h3 : E₂ = B₁ ∩ B₂ := by ext h; simp only [E₂, B₁, B₂, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]; tauto
    rw [h1, h2, h3, Finset.card_union_add_card_inter]
  have hT_le (p : Fin q × Fin q) (_hp : p ∈ strictUpperPairs q) : #(T p.1 p.2) ≤ E p.1 p.2 :=
    (Finset.card_filter_le _ _).trans_eq (hHlt_card p.1 p.2)
  let ψ : RegHalfEdge d n → RegHalfEdge d n := fun h ↦
    if hh : ∃ p ∈ S (σ₀ h.1), h = (colorHalfEdgeEquiv σ₀ (σ₀ h.1) p.1).1 then
      (colorHalfEdgeEquiv σ₀ (σ₀ h.1) hh.choose.2).1
    else h
  have hψ_eq (h : RegHalfEdge d n) (hh : h ∈ U) (ω : ProdPerm (fun a ↦ d * vertexSpinCount σ₀ a))
      (hω : ω ∈ restrictionEvent S) : colorPerm σ₀ ω h = ψ h := by
    have hex : ∃ p ∈ S (σ₀ h.1), h = (colorHalfEdgeEquiv σ₀ (σ₀ h.1) p.1).1 :=
      (Finset.mem_filter.mp hh).2
    simp only [ψ, hex, ↓reduceDIte]
    obtain ⟨hpS, hheq⟩ := hex.choose_spec
    conv_lhs => rw [hheq]
    rw [colorPerm_apply, (Finset.mem_filter.mp hω).2 (σ₀ h.1) _ hpS]
  have hψ_inj : Set.InjOn ψ (U : Set (RegHalfEdge d n)) := fun h₁ hh₁ h₂ hh₂ heq ↦ by
    have hex₁ : ∃ p ∈ S (σ₀ h₁.1), h₁ = (colorHalfEdgeEquiv σ₀ (σ₀ h₁.1) p.1).1 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2
    have hex₂ : ∃ p ∈ S (σ₀ h₂.1), h₂ = (colorHalfEdgeEquiv σ₀ (σ₀ h₂.1) p.1).1 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2
    simp only [ψ, hex₁, hex₂, ↓reduceDIte] at heq
    have ha : σ₀ h₁.1 = σ₀ h₂.1 := by
      have := congrArg (fun u : RegHalfEdge d n ↦ σ₀ u.1) heq
      rwa [(colorHalfEdgeEquiv σ₀ _ _).2, (colorHalfEdgeEquiv σ₀ _ _).2] at this
    have hstep : ∀ {a₁ a₂ : Fin q} (_ : a₁ = a₂)
        {p₁ : Fin (d * vertexSpinCount σ₀ a₁) × Fin (d * vertexSpinCount σ₀ a₁)}
        {p₂ : Fin (d * vertexSpinCount σ₀ a₂) × Fin (d * vertexSpinCount σ₀ a₂)},
        p₁ ∈ S a₁ → p₂ ∈ S a₂ →
        (colorHalfEdgeEquiv σ₀ a₁ p₁.2).1 = (colorHalfEdgeEquiv σ₀ a₂ p₂.2).1 →
        (colorHalfEdgeEquiv σ₀ a₁ p₁.1).1 = (colorHalfEdgeEquiv σ₀ a₂ p₂.1).1 := by
      rintro a _ rfl p₁ p₂ hp₁ hp₂ h2
      rw [(hS a p₁ hp₁ p₂ hp₂).mpr ((colorHalfEdgeEquiv σ₀ a).injective (Subtype.ext h2))]
    rw [hex₁.choose_spec.2, hex₂.choose_spec.2]
    exact hstep ha hex₁.choose_spec.1 hex₂.choose_spec.1 heq
  refine ⟨hsum_T, hT_le, ψ, hψ_eq, hψ_inj, fun m ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ω, hω, rfl⟩ h hh
    have h1 : h ∈ U := (Finset.mem_filter.mp hh).2.2.1
    have h2 : m₀ h ∈ U := (Finset.mem_filter.mp hh).2.2.2
    rw [← hψ_eq h h1 ω hω, ← hψ_eq (m₀ h) h2 ω hω, liftPairing, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
  · let Fib := (restrictionEvent S).filter fun ω ↦ liftPairing σ₀ m₀ ω = m
    by_cases hne : Fib.Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hω₀R := (Finset.mem_filter.mp hω₀).1
      have hω₀m := (Finset.mem_filter.mp hω₀).2
      let Rem (p : {p : Fin q × Fin q // p ∈ strictUpperPairs q}) :=
        {h : RegHalfEdge d n // h ∈ Hlt p.1.1 p.1.2 ∧ h ∉ T p.1.1 p.1.2}
      let Target := ∀ p : {p : Fin q × Fin q // p ∈ strictUpperPairs q}, Equiv.Perm (Rem p)
      have hcardT : Fintype.card Target =
          ∏ p ∈ strictUpperPairs q, (E p.1 p.2 - #(T p.1 p.2))! := by
        rw [Fintype.card_pi]
        refine Finset.prod_bij (fun p _ ↦ p.1) (fun p _ ↦ p.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun p hp ↦ ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩) fun p _ ↦ ?_
        rw [Fintype.card_perm, Fintype.card_subtype]
        congr 1
        have hsub : T p.1.1 p.1.2 ⊆ Hlt p.1.1 p.1.2 := Finset.filter_subset _ _
        rw [show (Finset.univ.filter fun h : RegHalfEdge d n ↦
            h ∈ Hlt p.1.1 p.1.2 ∧ h ∉ T p.1.1 p.1.2) = Hlt p.1.1 p.1.2 \ T p.1.1 p.1.2 by
            ext h; simp, Finset.card_sdiff_of_subset hsub, hHlt_card]
      have hg_props (ω : ProdPerm (fun a ↦ d * vertexSpinCount σ₀ a)) (hω : ω ∈ Fib) :
          let g := (colorPerm σ₀ ω₀)⁻¹ * colorPerm σ₀ ω
          (∀ h, g (m₀ h) = m₀ (g h)) ∧ (∀ h, σ₀ (g h).1 = σ₀ h.1) ∧
            (∀ a b, ∀ h ∈ T a b, g h = h) := by
        intro g
        have hωR := (Finset.mem_filter.mp hω).1
        have hωm := (Finset.mem_filter.mp hω).2
        have hcomm : ∀ h, g (m₀ h) = m₀ (g h) := fun h ↦ by
          have heq : (colorPerm σ₀ ω).permCongr m₀ = (colorPerm σ₀ ω₀).permCongr m₀ :=
            hωm.trans hω₀m.symm
          have h1 := congrArg (fun f : RegPairing d n ↦ (colorPerm σ₀ ω₀)⁻¹ (f (colorPerm σ₀ ω h)))
            heq
          simpa [g, Equiv.permCongr_apply] using h1
        have hcol : ∀ h, σ₀ (g h).1 = σ₀ h.1 := fun h ↦ by
          change σ₀ ((colorPerm σ₀ ω₀)⁻¹ (colorPerm σ₀ ω h)).1 = σ₀ h.1
          rw [← colorPerm_color σ₀ ω₀ ((colorPerm σ₀ ω₀)⁻¹ (colorPerm σ₀ ω h)),
            Equiv.Perm.inv_def, Equiv.apply_symm_apply, colorPerm_color σ₀ ω h]
        have hfix : ∀ a b, ∀ h ∈ T a b, g h = h := fun a b h hh ↦ by
          rcases (Finset.mem_filter.mp hh).2 with hu | hmu
          · change (colorPerm σ₀ ω₀)⁻¹ (colorPerm σ₀ ω h) = h
            rw [hψ_eq h hu ω hωR, ← hψ_eq h hu ω₀ hω₀R,
              Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · have hm_eq : g (m₀ h) = m₀ h := by
              change (colorPerm σ₀ ω₀)⁻¹ (colorPerm σ₀ ω (m₀ h)) = m₀ h
              rw [hψ_eq (m₀ h) hmu ω hωR, ← hψ_eq (m₀ h) hmu ω₀ hω₀R,
                Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            exact m₀.injective ((hcomm h).symm.trans hm_eq)
        exact ⟨hcomm, hcol, hfix⟩
      let mkTarget (ω : ProdPerm (fun a ↦ d * vertexSpinCount σ₀ a)) : Target :=
        if hω : ω ∈ Fib then
          let g := (colorPerm σ₀ ω₀)⁻¹ * colorPerm σ₀ ω
          have hp := hg_props ω hω
          have hpres (p : {p : Fin q × Fin q // p ∈ strictUpperPairs q}) (h : RegHalfEdge d n) :
              (h ∈ Hlt p.1.1 p.1.2 ∧ h ∉ T p.1.1 p.1.2) →
              (g h ∈ Hlt p.1.1 p.1.2 ∧ g h ∉ T p.1.1 p.1.2) := fun ⟨hH, hnT⟩ ↦ by
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hp.2.1 h).trans (Finset.mem_filter.mp hH).2.1,
              by rw [← hp.1 h, hp.2.1]; exact (Finset.mem_filter.mp hH).2.2⟩, fun hgT ↦ ?_⟩
            have := hp.2.2 p.1.1 p.1.2 (g h) hgT
            exact hnT (g.injective this ▸ hgT)
          have hpres_inv (p : {p : Fin q × Fin q // p ∈ strictUpperPairs q}) (h : RegHalfEdge d n) :
              (h ∈ Hlt p.1.1 p.1.2 ∧ h ∉ T p.1.1 p.1.2) →
              (g⁻¹ h ∈ Hlt p.1.1 p.1.2 ∧ g⁻¹ h ∉ T p.1.1 p.1.2) := fun ⟨hH, hnT⟩ ↦ by
            have hcol_inv : ∀ u, σ₀ (g⁻¹ u).1 = σ₀ u.1 := fun u ↦ by
              have h1 : σ₀ (g (g⁻¹ u)).1 = σ₀ (g⁻¹ u).1 := hp.2.1 (g⁻¹ u)
              rw [Equiv.Perm.inv_def, g.apply_symm_apply] at h1
              exact h1.symm
            have hcomm_inv : ∀ u, g⁻¹ (m₀ u) = m₀ (g⁻¹ u) := fun u ↦ g.injective (by
              rw [Equiv.Perm.inv_def, g.apply_symm_apply, hp.1, g.apply_symm_apply])
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hcol_inv h).trans (Finset.mem_filter.mp hH).2.1,
              by rw [← hcomm_inv h, hcol_inv]; exact (Finset.mem_filter.mp hH).2.2⟩, fun hgT ↦ ?_⟩
            have hfix' : g (g⁻¹ h) = g⁻¹ h := hp.2.2 p.1.1 p.1.2 (g⁻¹ h) hgT
            have hgg : g (g⁻¹ h) = h := by rw [Equiv.Perm.inv_def]; exact g.apply_symm_apply h
            exact hnT ((hfix'.symm.trans hgg) ▸ hgT)
          fun p ↦
            ⟨fun ⟨h, hh⟩ ↦ ⟨g h, hpres p h hh⟩, fun ⟨h, hh⟩ ↦ ⟨g⁻¹ h, hpres_inv p h hh⟩,
             fun ⟨h, _⟩ ↦ Subtype.ext (by
               change g⁻¹ (g h) = h; rw [Equiv.Perm.inv_def]; exact g.symm_apply_apply h),
             fun ⟨h, _⟩ ↦ Subtype.ext (by
               change g (g⁻¹ h) = h; rw [Equiv.Perm.inv_def]; exact g.apply_symm_apply h)⟩
        else fun _ ↦ Equiv.refl _
      rw [← hcardT, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn mkTarget (fun _ _ ↦ Finset.mem_univ _)
        fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_
      have hω₁' : ω₁ ∈ Fib := Finset.mem_coe.mp hω₁
      have hω₂' : ω₂ ∈ Fib := Finset.mem_coe.mp hω₂
      have hp₁ := hg_props ω₁ hω₁'; have hp₂ := hg_props ω₂ hω₂'
      let g₁ := (colorPerm σ₀ ω₀)⁻¹ * colorPerm σ₀ ω₁
      let g₂ := (colorPerm σ₀ ω₀)⁻¹ * colorPerm σ₀ ω₂
      have hg_lt (h : RegHalfEdge d n) (hlt : σ₀ h.1 < σ₀ (m₀ h).1) : g₁ h = g₂ h := by
        let p : {p : Fin q × Fin q // p ∈ strictUpperPairs q} :=
          ⟨(σ₀ h.1, σ₀ (m₀ h).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        by_cases hT : h ∈ T p.1.1 p.1.2
        · exact (hp₁.2.2 _ _ h hT).trans (hp₂.2.2 _ _ h hT).symm
        · have hh : h ∈ Hlt p.1.1 p.1.2 ∧ h ∉ T p.1.1 p.1.2 :=
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, hT⟩
          have := congrArg (fun f : Target ↦ (f p ⟨h, hh⟩).1) heq
          simpa [mkTarget, hω₁', hω₂', g₁, g₂] using this
      have hg_all (h : RegHalfEdge d n) : g₁ h = g₂ h := by
        rcases lt_trichotomy (σ₀ h.1) (σ₀ (m₀ h).1) with hlt | heq' | hgt
        · exact hg_lt h hlt
        · exact False.elim (hne_col h heq')
        · have h1 := hg_lt (m₀ h) (by rw [hm₀P.apply_apply]; exact hgt)
          rw [hp₁.1, hp₂.1] at h1; exact m₀.injective h1
      have hcp : colorPerm σ₀ ω₁ = colorPerm σ₀ ω₂ :=
        mul_left_cancel (a := (colorPerm σ₀ ω₀)⁻¹) (Equiv.ext hg_all)
      exact colorPerm_injective σ₀ hcp
    · change #Fib ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Vertex-permutation averaging comparison between the color-preserving subgroup `G₀` and
`Equiv.Perm (Fin n)` for any fixed finite family of disjoint half-edge pairs. -/
theorem color_stabilizer_avg_le_perm_avg {d n q e : ℕ} (σ₀ : Fin n → Fin q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hv_lo : ∀ a, c₀ * (n : ℝ) ≤ (vertexSpinCount σ₀ a : ℝ))
    (hn1 : 1 ≤ n) (h₁ h₂ : Fin e → RegHalfEdge d n) (m : RegPairing d n) :
    let G₀ : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ ∀ v, σ₀ (π v) = σ₀ v
    let hit (π : Equiv.Perm (Fin n)) : Prop :=
      ∀ r : Fin e, m (coloringLiftVertexPerm π (h₁ r)) = coloringLiftVertexPerm π (h₂ r)
    (#G₀ : ℝ)⁻¹ * (#(G₀.filter hit) : ℝ) ≤
      (Real.exp 1 / c₀) ^ (2 * e) *
        ((n ! : ℝ)⁻¹ * (#((Finset.univ : Finset (Equiv.Perm (Fin n))).filter hit) : ℝ)) := by
  classical
  intro G₀ hit
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let VF : Finset (Fin n) := Finset.univ.image fun s : Fin e ⊕ Fin e ↦ (Sum.elim h₁ h₂ s).1
  have hVF_le : #VF ≤ 2 * e := (Finset.card_image_le).trans (by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega)
  let va (a : Fin q) : ℕ := #(VF.filter fun v ↦ σ₀ v = a)
  have hva_sum : ∑ a : Fin q, va a = #VF := by
    rw [Finset.card_eq_sum_card_fiberwise (f := σ₀) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hva_le (a : Fin q) : va a ≤ vertexSpinCount σ₀ a :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  let InjAll : Finset (VF → Fin n) := Finset.univ.filter fun ι ↦ Function.Injective ι
  let InjCol : Finset (VF → Fin n) := InjAll.filter fun ι ↦ ∀ v : VF, σ₀ (ι v) = σ₀ v.1
  let hitI (ι : VF → Fin n) : Prop :=
    ∀ r : Fin e,
      m ⟨ι ⟨(h₁ r).1, Finset.mem_image.mpr ⟨Sum.inl r, Finset.mem_univ _, rfl⟩⟩, (h₁ r).2⟩ =
        ⟨ι ⟨(h₂ r).1, Finset.mem_image.mpr ⟨Sum.inr r, Finset.mem_univ _, rfl⟩⟩, (h₂ r).2⟩
  have hhit_iff (π : Equiv.Perm (Fin n)) : hit π ↔ hitI (fun v : VF ↦ π v.1) := by
    dsimp only [hit, hitI]
    exact forall_congr' fun r ↦ by
      rcases h₁ r with ⟨v₁, j₁⟩; rcases h₂ r with ⟨v₂, j₂⟩
      simp only [coloringLiftVertexPerm_mk]
  have hG₀_card : #G₀ = ∏ a : Fin q, (vertexSpinCount σ₀ a)! := by
    let eG : {π : Equiv.Perm (Fin n) // ∀ v, σ₀ (π v) = σ₀ v} ≃
        ∀ a : Fin q, Equiv.Perm {v : Fin n // σ₀ v = a} :=
      { toFun := fun ⟨π, hπ⟩ a ↦
          ⟨fun ⟨v, hv⟩ ↦ ⟨π v, (hπ v).trans hv⟩, fun ⟨v, hv⟩ ↦ ⟨π.symm v, by
              rw [← hπ (π.symm v), π.apply_symm_apply]; exact hv⟩,
           fun _ ↦ Subtype.ext (π.symm_apply_apply _), fun _ ↦ Subtype.ext (π.apply_symm_apply _)⟩
        invFun := fun f ↦
          ⟨(Equiv.sigmaFiberEquiv σ₀).symm.trans ((Equiv.sigmaCongrRight f).trans
            (Equiv.sigmaFiberEquiv σ₀)), fun v ↦ by
            change σ₀ ((f (σ₀ v) ⟨v, rfl⟩).1) = σ₀ v; exact (f (σ₀ v) ⟨v, rfl⟩).2⟩
        left_inv := fun ⟨π, _⟩ ↦ Subtype.ext <| Equiv.ext fun _ ↦ rfl
        right_inv := fun f ↦ funext fun a ↦ Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext <| by
          cases hv; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eG, Fintype.card_pi]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]; rfl
  have hfib_all (ι : VF → Fin n) (hι : ι ∈ InjAll) :
      #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ (fun v : VF ↦ π v.1) = ι) =
        (n - #VF)! := by
    let T : Finset (Fin n × Fin n) := Finset.univ.image fun v : VF ↦ (v.1, ι v)
    have hT_card : #T = #VF := by
      rw [Finset.card_image_of_injOn fun v₁ _ v₂ _ h ↦ Subtype.ext (Prod.mk.inj h).1,
        Finset.card_univ, Fintype.card_coe]
    have hT_con : ∀ p₁ ∈ T, ∀ p₂ ∈ T, (p₁.1 = p₂.1 ↔ p₁.2 = p₂.2) := fun p₁ hp₁ p₂ hp₂ ↦ by
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hp₂
      exact ⟨fun h ↦ by rw [Subtype.ext h],
        fun h ↦ congrArg Subtype.val ((Finset.mem_filter.mp hι).2 h)⟩
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (fun v : VF ↦ π v.1) = ι) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ p ∈ T, π p.1 = p.2 := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_image]
      exact ⟨fun h p ⟨v, hv⟩ ↦ hv ▸ congrFun h v,
        fun h ↦ funext fun v ↦ h (v.1, ι v) ⟨v, rfl⟩⟩
    rw [hfilt, card_perm_restriction T hT_con, Fintype.card_fin, hT_card]
  have hfib_col (ι : VF → Fin n) (hι : ι ∈ InjCol) :
      #(G₀.filter fun π ↦ (fun v : VF ↦ π v.1) = ι) =
        ∏ a : Fin q, (vertexSpinCount σ₀ a - va a)! := by
    have hι_inj := (Finset.mem_filter.mp (Finset.mem_filter.mp hι).1).2
    have hι_col := (Finset.mem_filter.mp hι).2
    let fTa (a : Fin q) :
        {v : VF // σ₀ v.1 = a} → {v : Fin n // σ₀ v = a} × {v : Fin n // σ₀ v = a} :=
      fun v ↦ (⟨v.1.1, v.2⟩, ⟨ι v.1, (hι_col v.1).trans v.2⟩)
    let Ta (a : Fin q) : Finset ({v : Fin n // σ₀ v = a} × {v : Fin n // σ₀ v = a}) :=
      (Finset.univ : Finset {v : VF // σ₀ v.1 = a}).image (fTa a)
    have hTa_card (a : Fin q) : #(Ta a) = va a := by
      have hf_inj : Function.Injective (fTa a) := fun ⟨⟨v₁, hv₁⟩, ha₁⟩ ⟨⟨v₂, hv₂⟩, ha₂⟩ h ↦ by
        have hv : v₁ = v₂ := congrArg Subtype.val (Prod.mk.inj h).1
        subst hv; rfl
      rw [show #(Ta a) = #((Finset.univ : Finset {v : VF // σ₀ v.1 = a}).image (fTa a)) from rfl,
        Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_subtype]
      exact Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
    have hTa_con (a : Fin q) : ∀ p₁ ∈ Ta a, ∀ p₂ ∈ Ta a, (p₁.1 = p₂.1 ↔ p₁.2 = p₂.2) :=
      fun p₁ hp₁ p₂ hp₂ ↦ by
        obtain ⟨⟨⟨v₁, hv₁⟩, ha₁⟩, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨⟨⟨v₂, hv₂⟩, ha₂⟩, _, rfl⟩ := Finset.mem_image.mp hp₂
        constructor
        · intro h
          have hv : v₁ = v₂ := congrArg Subtype.val h
          subst hv; rfl
        · intro h
          have hιeq : ι ⟨v₁, hv₁⟩ = ι ⟨v₂, hv₂⟩ := congrArg Subtype.val h
          have hv : v₁ = v₂ := congrArg Subtype.val (hι_inj hιeq)
          subst hv; rfl
    let eG : {π : Equiv.Perm (Fin n) // (∀ v, σ₀ (π v) = σ₀ v) ∧ (fun v : VF ↦ π v.1) = ι} ≃
        ∀ a : Fin q, {π : Equiv.Perm {v : Fin n // σ₀ v = a} // ∀ p ∈ Ta a, π p.1 = p.2} :=
      { toFun := fun ⟨π, hπc, hπι⟩ a ↦
          ⟨⟨fun ⟨v, hv⟩ ↦ ⟨π v, (hπc v).trans hv⟩, fun ⟨v, hv⟩ ↦ ⟨π.symm v, by
              rw [← hπc (π.symm v), π.apply_symm_apply]; exact hv⟩,
            fun _ ↦ Subtype.ext (π.symm_apply_apply _), fun _ ↦ Subtype.ext (π.apply_symm_apply _)⟩,
           fun p hp ↦ by
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
            exact Subtype.ext (congrFun hπι v.1)⟩
        invFun := fun f ↦
          ⟨(Equiv.sigmaFiberEquiv σ₀).symm.trans ((Equiv.sigmaCongrRight fun a ↦ (f a).1).trans
            (Equiv.sigmaFiberEquiv σ₀)),
           fun v ↦ ((f (σ₀ v)).1 ⟨v, rfl⟩).2,
           funext fun v ↦ congrArg Subtype.val ((f (σ₀ v.1)).2 _
             (Finset.mem_image.mpr ⟨⟨v, rfl⟩, Finset.mem_univ _, rfl⟩))⟩
        left_inv := fun ⟨π, _, _⟩ ↦ Subtype.ext <| Equiv.ext fun _ ↦ rfl
        right_inv := fun f ↦ funext fun a ↦ Subtype.ext <| Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext <|
          by cases hv; rfl }
    rw [show #(G₀.filter fun π ↦ (fun v : VF ↦ π v.1) = ι) =
        Fintype.card
          {π : Equiv.Perm (Fin n) // (∀ v, σ₀ (π v) = σ₀ v) ∧ (fun v : VF ↦ π v.1) = ι}
        by rw [Fintype.card_subtype]; congr 1; ext π; simp [G₀],
      Fintype.card_congr eG, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Fintype.card_subtype, card_perm_restriction (Ta a) (hTa_con a), Fintype.card_subtype,
      hTa_card a]; rfl
  have hcnt_col : #(G₀.filter hit) =
      #(InjCol.filter hitI) * ∏ a : Fin q, (vertexSpinCount σ₀ a - va a)! := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) ↦ fun v : VF ↦ π v.1)
      (t := InjCol.filter hitI) (fun π hπ ↦ by
        have hπG : π ∈ G₀ := (Finset.mem_filter.mp hπ).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v₁ v₂ h ↦ Subtype.ext (π.injective h)⟩,
            fun v ↦ (Finset.mem_filter.mp hπG).2 v.1⟩,
          (hhit_iff π).mp (Finset.mem_filter.mp hπ).2⟩)]
    rw [Finset.sum_congr (g := fun _ ↦ ∏ a : Fin q, (vertexSpinCount σ₀ a - va a)!) rfl
      fun ι hι ↦ by
        rw [show ((G₀.filter hit).filter fun π ↦ (fun v : VF ↦ π v.1) = ι) =
            (G₀.filter fun π ↦ (fun v : VF ↦ π v.1) = ι) by
          ext π; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦
            ⟨⟨h1, (hhit_iff π).mpr (h3.symm ▸ (Finset.mem_filter.mp hι).2)⟩, h3⟩⟩]
        exact hfib_col ι (Finset.mem_filter.mp hι).1, Finset.sum_const, smul_eq_mul]
  have hcnt_all : #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter hit) =
      #(InjAll.filter hitI) * (n - #VF)! := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) ↦ fun v : VF ↦ π v.1)
      (t := InjAll.filter hitI) (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun v₁ v₂ h ↦ Subtype.ext (π.injective h)⟩,
        (hhit_iff π).mp (Finset.mem_filter.mp hπ).2⟩)]
    rw [Finset.sum_congr (g := fun _ ↦ (n - #VF)!) rfl fun ι hι ↦ by
      rw [show (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter hit).filter
            fun π ↦ (fun v : VF ↦ π v.1) = ι) =
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (fun v : VF ↦ π v.1) = ι) by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h3⟩ ↦ h3, fun h3 ↦
          ⟨(hhit_iff π).mpr (h3.symm ▸ (Finset.mem_filter.mp hι).2), h3⟩⟩]
      exact hfib_all ι (Finset.mem_filter.mp hι).1, Finset.sum_const, smul_eq_mul]
  have hsub_inj : #(InjCol.filter hitI) ≤ #(InjAll.filter hitI) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have hff_n : ((n ! : ℕ) : ℝ) / (((n - #VF)! : ℕ) : ℝ) ≤ (n : ℝ) ^ #VF := by
    have hnat : n ! ≤ (n - #VF)! * n ^ #VF := by
      have hle : #VF ≤ n := (Finset.card_le_univ VF).trans_eq (Fintype.card_fin n)
      generalize #VF = r at hle
      induction r with
      | zero => simp
      | succ k ih =>
        have hstep : (n - k)! = (n - k) * (n - (k + 1))! := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
        have h1 : n ! ≤ (n - k)! * n ^ k := ih (by omega)
        rw [hstep] at h1
        rw [pow_succ]
        have h2 : n - k ≤ n := Nat.sub_le n k
        nlinarith [Nat.zero_le ((n - (k + 1))! * n ^ k)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm]
    exact_mod_cast hnat
  have hprod_le : (∏ a : Fin q, (((vertexSpinCount σ₀ a - va a)! : ℕ) : ℝ) /
      (((vertexSpinCount σ₀ a)! : ℕ) : ℝ)) ≤ (Real.exp 1 / (c₀ * (n : ℝ))) ^ #VF := by
    calc _ ≤ ∏ a : Fin q, (Real.exp 1 / (vertexSpinCount σ₀ a : ℝ)) ^ va a :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦
            falling_factorial_ratio_le (by
              have hpos : (0 : ℝ) < (vertexSpinCount σ₀ a : ℝ) := lt_of_lt_of_le (by positivity)
                (hv_lo a)
              exact Nat.cast_pos.mp hpos) (hva_le a)
      _ ≤ ∏ a : Fin q, (Real.exp 1 / (c₀ * (n : ℝ))) ^ va a :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (Real.exp_pos 1).le
              (by positivity) (hv_lo a)) _
      _ = (Real.exp 1 / (c₀ * (n : ℝ))) ^ #VF := by rw [Finset.prod_pow_eq_pow_sum, hva_sum]
  have hratio_le : ((n ! : ℕ) : ℝ) / (((n - #VF)! : ℕ) : ℝ) *
      (∏ a : Fin q, (((vertexSpinCount σ₀ a - va a)! : ℕ) : ℝ) /
        (((vertexSpinCount σ₀ a)! : ℕ) : ℝ)) ≤ (Real.exp 1 / c₀) ^ (2 * e) := by
    have h1 := mul_le_mul hff_n hprod_le
      (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    have heq : (n : ℝ) ^ #VF * (Real.exp 1 / (c₀ * (n : ℝ))) ^ #VF = (Real.exp 1 / c₀) ^ #VF := by
      rw [← mul_pow]; congr 1; field_simp [hc₀.ne', hn_pos.ne']
    rw [heq] at h1
    by_cases hge1 : 1 ≤ Real.exp 1 / c₀
    · exact h1.trans (pow_le_pow_right₀ hge1 hVF_le)
    · exfalso; push Not at hge1
      have h1_le : (c₀ : ℝ) ≤ 1 := by
        have hsum_v : ∑ a : Fin q, (vertexSpinCount σ₀ a : ℝ) = (n : ℝ) := by
          exact_mod_cast (by
            simp only [vertexSpinCount]
            rw [← Finset.card_eq_sum_card_fiberwise (f := σ₀) (fun _ _ ↦ Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin] : ∑ a : Fin q, vertexSpinCount σ₀ a = n)
        have hq_pos : 0 < q := by
          by_contra h0; push Not at h0
          have hq0 : q = 0 := by omega
          subst hq0; simp at hsum_v; linarith
        have ha := hv_lo ⟨0, hq_pos⟩
        have hle_n : (vertexSpinCount σ₀ ⟨0, hq_pos⟩ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        nlinarith
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have : 1 ≤ Real.exp 1 / c₀ := (one_le_div hc₀).mpr (h1_le.trans hexp1)
      linarith
  rw [hcnt_col, hcnt_all, hG₀_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
    ← mul_assoc, mul_comm ((∏ a : Fin q, (((vertexSpinCount σ₀ a)! : ℕ) : ℝ))⁻¹), mul_assoc,
    inv_mul_eq_div, ← Finset.prod_div_distrib]
  have hrew : (Real.exp 1 / c₀) ^ (2 * e) * ((n ! : ℝ)⁻¹ *
      ((#(InjAll.filter hitI) : ℝ) * (((n - #VF)! : ℕ) : ℝ))) =
      (#(InjAll.filter hitI) : ℝ) * (((n - #VF)! : ℕ) : ℝ) / (n ! : ℝ) *
        (Real.exp 1 / c₀) ^ (2 * e) := by ring
  rw [hrew]
  calc (#(InjCol.filter hitI) : ℝ) *
        (∏ a : Fin q, (((vertexSpinCount σ₀ a - va a)! : ℕ) : ℝ) /
          (((vertexSpinCount σ₀ a)! : ℕ) : ℝ))
      ≤ (#(InjAll.filter hitI) : ℝ) *
          (∏ a : Fin q, (((vertexSpinCount σ₀ a - va a)! : ℕ) : ℝ) /
            (((vertexSpinCount σ₀ a)! : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub_inj)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = (#(InjAll.filter hitI) : ℝ) * (((n - #VF)! : ℕ) : ℝ) / (n ! : ℝ) *
          (((n ! : ℕ) : ℝ) / (((n - #VF)! : ℕ) : ℝ) *
            ∏ a : Fin q, (((vertexSpinCount σ₀ a - va a)! : ℕ) : ℝ) /
              (((vertexSpinCount σ₀ a)! : ℕ) : ℝ)) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio_le (by positivity)

end PermutationLift

end Papers.arxiv_2610_40510
