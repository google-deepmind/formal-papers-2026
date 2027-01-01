/-
Copyright (c) 2026 zeworman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: zeworman
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-assisted Lean 4 formalization) from: Gabriel Nivasch, Lior Shiboli,
   "A simple and full proof of termination of Buchholz hydras", arXiv:2612.29269 (v1),
   https://arxiv.org/abs/2612.29269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2612_29269.Defs
public import Papers.arxiv_2612_29269.Termination
public import Papers.arxiv_2612_29269.Okada

/-!
# A Simple and Full Proof of Termination of Buchholz Hydras (arXiv:2612.29269v1)

Released under Apache 2.0 license as described in the file LICENSE.

Formalization of:
  Gabriel Nivasch and Lior Shiboli,
  "A simple and full proof of termination of Buchholz hydras" (2026),
  arXiv:2612.29269v1, licensed under CC-BY-4.0
  (https://creativecommons.org/licenses/by/4.0/).

Main results exported from this package:
- `Papers.arxiv_2612_29269.thm_main`: Theorem 3 — there exists no infinite battle
  in the Buchholz hydra game.
- `Papers.arxiv_2612_29269.lem_o_to_b`: Lemma 4 — termination under Okada's
  restricted rule implies termination under Buchholz's original rule.
-/

namespace Papers.arxiv_2612_29269

@[expose] public section

end

end Papers.arxiv_2612_29269
