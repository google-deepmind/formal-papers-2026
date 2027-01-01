# Formalization of arXiv:2612.29269v1

> Source version formalized: `arXiv:2612.29269v1` (see [`formalization.yaml`](formalization.yaml) for machine-readable metadata).

This package formalizes *"A simple and full proof of termination of Buchholz hydras"* by Gabriel Nivasch and Lior Shiboli (`arXiv:2612.29269v1`, 17 Dec 2026) in Lean 4 (`v4.37.0`).

## Source & Attribution

- **Title:** *A simple and full proof of termination of Buchholz hydras*
- **Author(s):** Gabriel Nivasch, Lior Shiboli
- **Copyright:** Copyright © 2026 Gabriel Nivasch and Lior Shiboli (retained under CC BY 4.0).
- **Source:** [`https://arxiv.org/abs/2612.29269`](https://arxiv.org/abs/2612.29269) (`arXiv:2612.29269v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-assisted mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Formalization License:** Apache-2.0 (see [`LICENSE`](LICENSE))

## Section Map

| Paper section / result | Lean module & declarations |
| --- | --- |
| Section 1.1: Buchholz & Okada hydra definitions | [`Defs.lean`](Papers/arxiv_2612_29269/Defs.lean): `Label`, `Tree`, `Hydra`, `ProperHydra`, `ImproperHeadCtx`, `BuchholzStep`, `OkadaStep`, `NoInfiniteBattle` |
| Section 2: Level-`n` special moves & termination | [`Defs.lean`](Papers/arxiv_2612_29269/Defs.lean): `SpecialReplace`, `LevelStep`, `SpecialStep`, `Terminating` |
| Section 2, Lemma 5 (`lem_termin_components`) | [`Termination.lean`](Papers/arxiv_2612_29269/Termination.lean): `lem_termin_components` |
| Section 2, Lemma 6 (`lem_add_root`) | [`Termination.lean`](Papers/arxiv_2612_29269/Termination.lean): `lem_add_root` |
| Section 2, Theorem 3 (`thm_main`) | [`Termination.lean`](Papers/arxiv_2612_29269/Termination.lean): `all_hydras_terminating`, `thm_main` |
| Section 3, Lemma 7 (`lem_trunk`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_trunk` |
| Section 3, Lemma 8 (`lem_lower_to_0`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_lower_to_0` |
| Section 3, Observation 9 (`obs_sim_nonzero`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `obs_sim_nonzero_pos`, `obs_sim_nonzero_omega` |
| Section 3, Lemma 10 (`lem_sim_zero`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_sim_zero_kp`, `lem_sim_zero_root` |
| Section 3, Lemma 4 (`lem_o_to_b`) | [`Okada.lean`](Papers/arxiv_2612_29269/Okada.lean): `lem_o_to_b` |
| Package entry point | [`Main.lean`](Papers/arxiv_2612_29269/Main.lean) |

## Formalization Notes

- Hydras are represented as finite ordered lists of rooted trees (`List Tree`). Every rule allows choosing any component or child position regardless of list order (preserving the order of unaffected siblings).
- `thm_main`, `all_hydras_terminating`, and `lem_o_to_b` quantify over all possible battles (arbitrary head choices and arbitrary replication parameters `n : ℕ` at every step). Helper lemmas `lem_trunk`, `lem_lower_to_0`, and `lem_sim_zero_kp` prove existential finite Okada traces (`ReflTransGen` / `TransGen OkadaStep`, choosing `n = 0` or `1` in intermediate steps), which is all `lem_o_to_b` requires.
- `BuchholzPosChop.here` and `OkadaPosChop.here` share a single one-hole `ImproperHeadCtx`, guaranteeing that both substitutions target the exact same improper head occurrence `u`.
- Theorem 1–2 (Kirby–Paris background) and the metamathematical remark in Lemma 4 that the reduction can be carried out in `RCA_0` are not formalized inside Lean 4's type theory; the mathematical content of Lemma 4 (`lem_o_to_b`) is proved directly.
- Positive and negative non-vacuity witnesses at the bottom of `Defs.lean` cover `zeroRoot`, `KPChop.here`, `KPChop.step` (depth ≥ 2), `BuchholzPosChop.here` (direct and skipping a `≥ b + 1` ancestor), `OmegaChop`, `LevelStep 1` / `SpecialReplace`, a multi-child contrast between `BuchholzStep` and `OkadaStep` on `(0, (0), (1))`, and rejection of cross-head substitution by both `BuchholzPosChop` and `OkadaPosChop`.
