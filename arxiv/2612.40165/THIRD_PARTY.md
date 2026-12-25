# Source and attribution notices

This package adapts [Caius Folkerts's Lean project][source] and its
[registered snapshot][registered]. The Lean code is distributed under the
[Apache License, Version 2.0](LICENSE). The manuscript retains its separate
license, as described in the [README](README.md).

## Polytope geometry

Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.

The [geometry modules](Papers/arxiv_2612_40165/Geometry) marked with this
notice derive from `SolarYs431/lean-eval-platonic-classification` through the
[polytope sources][geometry] in Folkerts's project. The upstream module names
remain in the file headers. See the [original license notice][license].

The adaptation isolates the geometric prerequisites for cubical polytopes.
It uses nonempty exposed faces in the intrinsic affine dimension, including
the whole polytope. The [hypercube module](Papers/arxiv_2612_40165/Geometry/Hypercube.lean)
also uses the cospherical extreme-point lemma from [`Submission.Ortoplesse`][ortho].
The classification of regular polytopes is outside the scope of this package.

Changes include renaming modules, moving declarations into the paper
namespace and revising proofs for the pinned Lean and Mathlib releases.
The proof of the second intermediate face supplies the special case for
three-dimensional polytopes as well.

## Polynomial minors

Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.

[AffinePath.lean](Papers/arxiv_2612_40165/Rigidity/AffinePath.lean) adapts
lemmas on polynomial minors and linear independence from
`CombinatorialRigidity/Mathlib/LinearAlgebra/Matrix/Rank.lean`, revision
`021c2284bc387efee3c3b20a18eb5f769638b578`, under Apache-2.0. The
[intermediate source][minors] identifies the author and revision. The
adaptation uses the paper's namespace and the current matrix API.

The [source notice][notice] is retained in [NOTICE](NOTICE).

[source]: https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound
[registered]: https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9
[geometry]: https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound/source/cubical/polytope
[license]: https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound/licenses/cubical/polytope/license
[ortho]: https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound/source/cubical/polytope/ortoplesse.lean
[minors]: https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound/source/cubical/affine_path.lean
[notice]: https://github.com/caiusdfolkerts/research/blob/4b455f80df437627864bbf3b44ccd44e03a92de8/cubical_lower_bound/NOTICE
