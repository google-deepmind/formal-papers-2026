module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Stabilization of increasing chains and short Krylov witnesses

Two auxiliary tools used in the proofs of Lemma 4, Lemma 5 and the full-cycle branch of
Theorem 1 of `arXiv:2612.02492v1`.

* `le_of_stabilizes`: an increasing chain whose rank is bounded by `N`, whose first term has rank
  at least one, and which stays constant after the first repetition, is constant from index
  `N - 1` on. This is the argument "if `V_t = V_{t+1}`, all later spaces agree with it".
* `exists_short_act`: if a family of linear maps indexed by letters acts on a finite-dimensional
  space and a linear functional is nonzero on some image `u ⬝ y` of a vector of `Y`, then it is
  already nonzero on such an image with `|u| + 1 ≤ dim`.
-/

public section

namespace Papers.arxiv_2612_02492

private theorem stays_of_le {α : Type*} [PartialOrder α] {f : ℕ → α}
    (step : ∀ t, f (t + 1) ≤ f t → f (t + 2) ≤ f (t + 1)) {t : ℕ} (ht : f (t + 1) ≤ f t) :
    ∀ s, f (t + s) ≤ f t := by
  have key : ∀ s, f (t + s + 1) ≤ f (t + s) := by
    intro s
    induction s with
    | zero => exact ht
    | succ s ih' => exact step (t + s) ih'
  intro s
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (key s).trans ih

private theorem grow_of_strict {α : Type*} [PartialOrder α] {f : ℕ → α} {ρ : α → ℕ}
    (mono : Monotone f) (strict : ∀ x y, x < y → ρ x < ρ y) (start : 1 ≤ ρ (f 0)) :
    ∀ t, (∀ s < t, ¬ f (s + 1) ≤ f s) → t + 1 ≤ ρ (f t) := by
  intro t
  induction t with
  | zero => intro _; simpa using start
  | succ t ih =>
    intro h
    have hlt : f t < f (t + 1) :=
      lt_of_le_of_ne (mono (Nat.le_succ t)) fun he => h t (Nat.lt_succ_self t) he.ge
    have := strict _ _ hlt
    have := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    omega

/-- An increasing chain whose rank strictly increases along strict inclusions, is bounded by
`N`, starts at rank at least one, and stabilizes after the first repetition, is bounded by its
term of index `N - 1`. -/
theorem le_of_stabilizes {α : Type*} [PartialOrder α] (f : ℕ → α) (ρ : α → ℕ)
    (mono : Monotone f) (strict : ∀ x y, x < y → ρ x < ρ y) (N : ℕ)
    (bound : ∀ t, ρ (f t) ≤ N) (start : 1 ≤ ρ (f 0))
    (step : ∀ t, f (t + 1) ≤ f t → f (t + 2) ≤ f (t + 1)) :
    ∀ t, f t ≤ f (N - 1) := by
  by_cases hex : ∃ s < N, f (s + 1) ≤ f s
  · obtain ⟨s, hsN, hs⟩ := hex
    intro t
    rcases le_total t (N - 1) with htN | htN
    · exact mono htN
    · have h1 : f t ≤ f s := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ t)
        exact stays_of_le step hs r
      exact h1.trans (mono (by omega))
  · push Not at hex
    have := grow_of_strict mono strict start N hex
    have := bound N
    omega

variable {𝕜 K V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Apply the maps of the letters of `u` to `y`, the first letter last:
`act T (c :: u) y = T c (act T u y)`. -/
@[expose] def act (T : K → V →ₗ[𝕜] V) : List K → V → V
  | [], y => y
  | c :: u, y => T c (act T u y)

@[simp] theorem act_nil (T : K → V →ₗ[𝕜] V) (y : V) : act T [] y = y := rfl

@[simp] theorem act_cons (T : K → V →ₗ[𝕜] V) (c : K) (u : List K) (y : V) :
    act T (c :: u) y = T c (act T u y) := rfl

theorem act_zero (T : K → V →ₗ[𝕜] V) (u : List K) : act T u 0 = 0 := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [act_cons, ih, map_zero]

/-- The span of all images of `Y` under words of length at most `t`. -/
private def krylov (T : K → V →ₗ[𝕜] V) (Y : Set V) (t : ℕ) : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ y ∈ Y, ∃ u : List K, u.length ≤ t ∧ act T u y = v}

private theorem krylov_def (T : K → V →ₗ[𝕜] V) (Y : Set V) (t : ℕ) :
    krylov T Y t = Submodule.span 𝕜 {v | ∃ y ∈ Y, ∃ u : List K, u.length ≤ t ∧ act T u y = v} :=
  rfl

private theorem mem_krylov (T : K → V →ₗ[𝕜] V) {Y : Set V} {y : V} (hy : y ∈ Y) {u : List K}
    {t : ℕ} (hu : u.length ≤ t) : act T u y ∈ krylov T Y t :=
  Submodule.subset_span ⟨y, hy, u, hu, rfl⟩

private theorem krylov_mono (T : K → V →ₗ[𝕜] V) (Y : Set V) : Monotone (krylov T Y) := by
  intro s t hst
  apply Submodule.span_mono
  rintro v ⟨y, hy, u, hu, rfl⟩
  exact ⟨y, hy, u, hu.trans hst, rfl⟩

private theorem map_krylov_le (T : K → V →ₗ[𝕜] V) (Y : Set V) (c : K) (t : ℕ) :
    (krylov T Y t).map (T c) ≤ krylov T Y (t + 1) := by
  rw [krylov, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨y, hy, u, hu, rfl⟩, rfl⟩
  exact mem_krylov T hy (u := c :: u) (by simpa using hu)

private theorem krylov_step (T : K → V →ₗ[𝕜] V) (Y : Set V) (t : ℕ)
    (h : krylov T Y (t + 1) ≤ krylov T Y t) : krylov T Y (t + 2) ≤ krylov T Y (t + 1) := by
  rw [krylov_def T Y (t + 2), Submodule.span_le]
  rintro _ ⟨y, hy, u, hu, rfl⟩
  cases u with
  | nil => exact mem_krylov T hy (by simp)
  | cons c u =>
    have hu' : u.length ≤ t + 1 := by simpa using hu
    have hmem : act T u y ∈ krylov T Y t := h (mem_krylov T hy hu')
    exact map_krylov_le T Y c t (Submodule.mem_map_of_mem hmem)

/-- Short Krylov witness: a functional that is nonzero on some `act T u y` with `y ∈ Y` is
nonzero on such a vector with `|u| + 1 ≤ dim V`. -/
theorem exists_short_act [FiniteDimensional 𝕜 V] (T : K → V →ₗ[𝕜] V) (Y : Set V)
    (φ : V →ₗ[𝕜] 𝕜) (h : ∃ y ∈ Y, ∃ u : List K, φ (act T u y) ≠ 0) :
    ∃ y ∈ Y, ∃ u : List K, u.length + 1 ≤ Module.finrank 𝕜 V ∧ φ (act T u y) ≠ 0 := by
  obtain ⟨y₀, hy₀, u₀, hu₀⟩ := h
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl
    exact hu₀ (by rw [act_zero, map_zero])
  have start : 1 ≤ Module.finrank 𝕜 (krylov T Y 0) := by
    by_contra hlt
    have h0 : krylov T Y 0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hmem : act T [] y₀ ∈ krylov T Y 0 := mem_krylov T hy₀ le_rfl
    rw [h0, Submodule.mem_bot, act_nil] at hmem
    exact hy₀0 hmem
  have stab := le_of_stabilizes (krylov T Y) (fun W => Module.finrank 𝕜 W)
    (krylov_mono T Y) (fun _ _ h => Submodule.finrank_lt_finrank_of_lt h)
    (Module.finrank 𝕜 V) (fun _ => Submodule.finrank_le _) start (krylov_step T Y)
  have hN : 1 ≤ Module.finrank 𝕜 V := start.trans (Submodule.finrank_le _)
  by_contra hcon
  push Not at hcon
  have hker : krylov T Y (Module.finrank 𝕜 V - 1) ≤ LinearMap.ker φ := by
    rw [krylov, Submodule.span_le]
    rintro _ ⟨y, hy, u, hu, rfl⟩
    exact hcon y hy u (by omega)
  exact hu₀ (hker (stab u₀.length (mem_krylov T hy₀ le_rfl)))

end Papers.arxiv_2612_02492
