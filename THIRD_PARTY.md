# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000824**
(Erdős Problem #991: spherical cap equidistribution and quantitative discrepancy bounds for
$n$-point Fekete configurations on $S^2 \subset \mathbb{R}^3$ maximizing $\prod_{i < j} |w_i - w_j|$).

## Upstream Lean Libraries & Verification Tooling (Pinned via Lake)

1. **`google-deepmind/formal-papers` (`FormalPapers`)**
   - URL: https://github.com/google-deepmind/formal-papers
   - Commit: `91adefe6461210c45db016e24d90cbff62062886`
   - License: Apache License 2.0 (Copyright 2026 Google LLC / The PaperLib contributors)
   - Used for unit-sphere cap geometry, Hausdorff surface area, spherical polar integration, and
     normalized spherical cap discrepancy (`PaperLib.Geometry.Sphere.CapArea`,
     `PaperLib.Geometry.Sphere.CapDiscrepancy`, `PaperLib.Geometry.Sphere.SphericalEnergy`,
     `PaperLib.Geometry.Sphere.VoronoiComparison`), as well as the `axioms` and `module-system`
     verification executables.

2. **`TauCetiProject/TauCeti`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/TauCetiProject/TauCeti
   - Revision: `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`)
   - License: Apache License 2.0
   - Used for the rotation-invariant uniform probability measure on unit spheres and its 1D Beta
     coordinate projection (`TauCeti.Probability.uniformSphereMeasure`,
     `TauCeti.Probability.map_inner_uniformSphereMeasure`).

3. **`leanprover-community/mathlib4`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0
   - Used for real/complex analysis, Jensen's circle-average formula
     (`Mathlib.Analysis.Complex.JensenFormula`), Hausdorff/Bochner integration, calculus, and
     asymptotics.

## Mathematical Sources Credited

- **Paul Erdős**, *Problems and results on diophantine approximations*, Compositio Mathematica,
  Vol. 16 (1964), pp. 52–65 (`[Er64b]`), recorded as Problem #991 at
  [erdosproblems.com/991](https://www.erdosproblems.com/991).
- **Johann S. Brauchart**, *Optimal logarithmic energy points on the unit sphere*, Mathematics of
  Computation, Vol. 77, No. 263 (2008), pp. 1599–1613 (`[Br08]`,
  https://doi.org/10.1090/S0025-5718-08-02085-1).
- **Thomas Wolff**, unpublished lecture notes proving the $O(n^{2/3})$ spherical cap discrepancy
  bound for logarithmic Fekete points on $S^2$ (cited in `[MaMa21]` and at
  [erdosproblems.com/991](https://www.erdosproblems.com/991)).
- **Jordi Marzo and Albert Mas**, *Discrepancy of minimal Riesz energy points*, Constructive
  Approximation, Vol. 54 (2021), pp. 473–506 (`[MaMa21]`,
  https://doi.org/10.1007/s00365-021-09534-5).
