# JSP-000824 (Erdős Problem #991) — Lean 4 Formalization

Complete, `sorry`-free, standard-axioms-only Lean 4 (`v4.36.0`) formalization resolving
**JSP-000824** ([Erdős Problem #991](https://www.erdosproblems.com/991)):

> Suppose $A = \{w_1, \dots, w_n\} \subset S^2$ maximizes $\prod_{i < j} |w_i - w_j|$ among
> $n$-element subsets of the unit sphere $S^2 \subset \mathbb{R}^3$. Is it true that
> $$\max_C \bigl||A \cap C| - \alpha_C n\bigr| = o(n)$$
> as $n \to \infty$, where the maximum is taken over all spherical caps $C \subset S^2$ and
> $\alpha_C$ is the surface area of $C$ (normalized so that $S^2$ has surface area $1$)?

The answer is **yes** (Johann S. Brauchart `[Br08]`, who proved the quantitative discrepancy bound
$O(n^{3/4})$; strengthened to $O(n^{2/3})$ by Thomas Wolff, unpublished, and Jordi Marzo & Albert
Mas `[MaMa21]`): in fact, for every $n \in \mathbb{N}$, every $n$-point Fekete configuration
$A \subset S^2$ maximizing $\prod_{i < j} \|w_i - w_j\|$, and every closed or open spherical cap
$C \subset S^2$,
$$\bigl||A \cap C| - \alpha_C n\bigr| \le 6 \, n^{2/3} (\log(n + 2))^{1/3} \le 12 \, n^{3/4},$$
whence $\max_C \bigl||A \cap C| - \alpha_C n\bigr| = o(n)$ as $n \to \infty$.

## Main Theorems

All target theorems are proved in `JSP000824/Main.lean` and re-exported in the `Erdos991` and
`JSP000824` namespaces:

1. **`Erdos991.erdos_991`** / **`JSP000824.erdos_991_finset`** / **`JSP000824.erdos_991_tuple`**
   (affirmative resolution of Erdős Problem #991):
   ```lean
   theorem erdos_991 (A : ℕ → Finset S2)
       (hA : ∀ n : ℕ, IsMaxDistProdFinset n (A n)) :
       (fun n : ℕ ↦ maxCapDiscrepancyCount (A n)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))
   ```
2. **`Erdos991.erdos_991_two_thirds_log`** / **`JSP000824.maxCapDiscrepancyCount_le_rpow_log`** /
   **`JSP000824.abs_ncard_inter_sub_area_le_rpow_log`**:
   explicit quantitative bound
   `maxCapDiscrepancyCount A ≤ 6 * (n : ℝ) ^ (2 / 3) * (Real.log (n + 2)) ^ (1 / 3)`.
3. **`Erdos991.erdos_991_brauchart`** / **`JSP000824.maxCapDiscrepancyCount_le_three_quarters`** /
   **`JSP000824.abs_ncard_inter_sub_area_le_three_quarters`** (`[Br08]`):
   explicit quantitative bound `maxCapDiscrepancyCount A ≤ 12 * (n : ℝ) ^ (3 / 4)`.
4. **`JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy`**,
   **`JSP000824.paperlib_sphericalCapDiscrepancy_le_rpow_log`**, and
   **`JSP000824.paperlib_sphericalCapDiscrepancy_le_neg_quarter`**:
   direct bridges proving `PaperLib.Metric.sphericalCapDiscrepancy (A n) → 0` as `n → ∞` with
   explicit rates `6 * (log(n + 2) / n)^{1/3}` and `12 * n^{-1/4}`.
5. **`JSP000824.exists_isMaxDistProdFinset`** and **`JSP000824.exists_isMaxDistProdTuple`**:
   compactness existence of `n`-point Fekete maximizers on `S²` for every `n : ℕ`, together with
   mutual equivalence between ordered-tuple and `Finset` maximizers.

All theorems depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, zero `@[megatheorem]`
assumptions, and zero `native_decide` / `Lean.ofReduceBool` trust extensions.

## Architecture

| Module | Contents |
| --- | --- |
| `JSP000824/Defs.lean` | `S² ⊆ ℝ³`, normalized `2`-dimensional Hausdorff surface area `normalizedCapArea` (`= (uniformSphereProb C).toReal`), `IsSphericalCap` covering closed/open half-space caps, geodesic balls, chordal balls, and ambient Euclidean ball intersections; Fekete maximizers `IsMaxDistProdTuple` and `IsMaxDistProdFinset`, compactness existence, injectivity, tuple/`Finset` equivalence, exact equilibrium integral `∫ y, log (1 / ‖x - y‖) dσ̃(y) = 1 / 2 - log 2`, and probabilistic Fekete energy upper bound `sphericalLogEnergy w ≤ n(n - 1)(1 / 2 - log 2)`. |
| `JSP000824/PositiveDefinite.lean` | Product-measure integrability of `logChordKernel` on `S² × S²`, symmetric bilinear logarithmic energy form `logEnergyForm`, conditional positive semidefiniteness `0 ≤ logEnergyForm h h` on bounded measurable zero-mean densities via power-series expansion and dominated convergence, and bilinear Cauchy–Schwarz `(logEnergyForm g h)² ≤ logEnergyForm g g * logEnergyForm h h`. |
| `JSP000824/ZonalKernel.lean` | Exact azimuthal zonal kernel identity `∫ y, logChordKernel x y * ψ ⟪y, a⟫ dσ̃(y) = (1 / 2) * ∫ u in -1..1, zonalLogKernel ⟪x, a⟫ u * ψ u` proved via spherical polar coordinates, polynomial half-angle complex chord factorization, and Jensen's circle-average formula; diagonal and off-diagonal small-cap potential bounds; and smoothed empirical Fekete energy bound `logEnergyForm h_η h_η ≤ 4 * log(n + 2) / n` at `η = 1 / (16 * n)`. |
| `JSP000824/Main.lean` | 1D Sturm–Liouville potential inversion and exact Dirichlet energy formula `logEnergyForm g g = ∫ u in -1..1, (1 - u²) * (Φ'(u))²`, `C²` quintic ramp `quinticRamp` majorants/minorants of energy `≤ 4 / L`, optimal balancing at `L = (log(n + 2) / n)^{1/3}`, quantitative `6 * n^{2/3} (log(n + 2))^{1/3}` and `12 * n^{3/4}` bounds, `PaperLib.Metric.sphericalCapDiscrepancy` bridges, and `Erdos991.erdos_991`. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`).
- Pinned dependencies in `lakefile.toml` and `lake-manifest.json`: `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### Fast Build (with upstream prebuilt caches)
```bash
lake exe cache get
lake build
```
To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Axiom, Linter & Semantic-Bridge Verification
```bash
lake exe axioms --root JSP000824
lake exe runLinter --no-build JSP000824.Defs JSP000824.PositiveDefinite JSP000824.ZonalKernel JSP000824.Main JSP000824
lake exe module-system JSP000824
lake env lean --trust=0 JSP000824.lean
lake env lean --trust=0 verification/SemanticBridge.lean
lake env lean --stdin <<'EOF'
import JSP000824
#check @Erdos991.erdos_991
#check @Erdos991.erdos_991_brauchart
#check @Erdos991.erdos_991_two_thirds_log
#check @JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy
#print axioms Erdos991.erdos_991
#print axioms Erdos991.erdos_991_brauchart
#print axioms Erdos991.erdos_991_two_thirds_log
#print axioms JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy
EOF
```

## License & Attribution
- **Mathematical problem**: Paul Erdős, *Problems and results on diophantine approximations*, Compositio Mathematica 16 (1964), 52–65 (`[Er64b]`; [erdosproblems.com/991](https://www.erdosproblems.com/991)).
- **Mathematical solvers**: Johann S. Brauchart, *Optimal logarithmic energy points on the unit sphere*, Mathematics of Computation 77 (2008), 1599–1613 (`[Br08]`); Thomas Wolff (unpublished lecture notes); Jordi Marzo and Albert Mas, *Discrepancy of minimal Riesz energy points*, Constructive Approximation 54 (2021), 473–506 (`[MaMa21]`).
- **Lean 4 formalization**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party dependency notices are recorded in `THIRD_PARTY.md`.
