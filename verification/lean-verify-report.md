# Pre-Submission `lean-verify` Report — JSP-000824 (Erdős Problem #991)

## Verdict

**Verification passed.**

At proof commit **`c447055b006b0f7b46275cf8eb841e2f7898a909`** (`https://github.com/haoruilee/jsp-000824-lean`, branch `main`), the Lean 4 (`v4.36.0`) formalization completely resolves **JSP-000824** ([Erdős Problem #991](https://www.erdosproblems.com/991)):
1. **Erdős's original spherical cap equidistribution problem (`[Er64b]`)**: `Erdos991.erdos_991` / `JSP000824.erdos_991_finset` / `JSP000824.erdos_991_tuple` — for any sequence of $n$-point configurations $A_n = \{w_1, \dots, w_n\} \subset S^2$ maximizing $\prod_{i < j} \|w_i - w_j\|$ among $n$-element subsets of the unit sphere $S^2 \subset \mathbb{R}^3$, $\max_C \bigl||A_n \cap C| - \alpha_C n\bigr| = o(n)$ as $n \to \infty$, where $C$ ranges over all closed and open spherical caps (including all closed/open half-space slices, geodesic balls, chordal balls, and ambient Euclidean ball intersections) and $\alpha_C$ is the $2$-dimensional Hausdorff surface area of $C$ normalized so that $\mathrm{area}(S^2) = 1$.
2. **Explicit quantitative discrepancy bounds (`[Br08]`, Wolff, `[MaMa21]`)**: `Erdos991.erdos_991_two_thirds_log` (`JSP000824.maxCapDiscrepancyCount_le_rpow_log`, `JSP000824.abs_ncard_inter_sub_area_le_rpow_log`) and `Erdos991.erdos_991_brauchart` (`JSP000824.maxCapDiscrepancyCount_le_three_quarters`, `JSP000824.abs_ncard_inter_sub_area_le_three_quarters`) — for every $n \in \mathbb{N}$, every $n$-point Fekete maximizer $A \subset S^2$, and every spherical cap $C \subset S^2$, $\bigl||A \cap C| - \alpha_C n\bigr| \le 6 \, n^{2/3} (\log(n + 2))^{1/3} \le 12 \, n^{3/4}$.
3. **`PaperLib` normalized spherical cap discrepancy bridge & Fekete existence**: `JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy` (`PaperLib.Metric.sphericalCapDiscrepancy (A n) → 0`), `JSP000824.paperlib_sphericalCapDiscrepancy_le_rpow_log`, `JSP000824.paperlib_sphericalCapDiscrepancy_le_neg_quarter`, `JSP000824.exists_isMaxDistProdFinset`, and `JSP000824.exists_isMaxDistProdTuple`.

All modules build cleanly without modification (`lake exe cache get && lake build`), pass `--trust=0` elaboration/import checking, pass `lake exe axioms --root JSP000824` (5 local modules, 376 local declarations, and 5,870 dependency modules audited with 0 duplicate declarations and 0 megatheorems), pass all 19 Mathlib linters (`lake exe runLinter --no-build` across `JSP000824.Defs`, `JSP000824.PositiveDefinite`, `JSP000824.ZonalKernel`, `JSP000824.Main`, and `JSP000824`, checking 2,029 declarations) and `lake exe module-system JSP000824`, pass the `skills/lean-verify/scripts/audit.py` target-scoped check from `TheJustinSunPrize/awards`, pass the standalone pure-`Mathlib` ambient semantic bridge `verification/SemanticBridge.lean`, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `c447055b006b0f7b46275cf8eb841e2f7898a909` add only `verification/lean-verify-report.md`; every proof file `JSP000824.lean`, `JSP000824/*.lean`, `verification/SemanticBridge.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remains bit-for-bit identical to proof commit `c447055b006b0f7b46275cf8eb841e2f7898a909`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000824` asks: *"Do spherical configurations maximizing the product of pairwise distances become uniformly distributed as their size grows?"* ([Erdős Problem #991](https://www.erdosproblems.com/991): whether $\max_C \bigl||A \cap C| - \alpha_C n\bigr| = o(n)$ over all spherical caps $C \subset S^2$ for $n$-point subsets $A \subset S^2$ maximizing $\prod_{i < j} |w_i - w_j|$) and cites `[Br08]` and `[MaMa21]` in `Publication details`.
   - In addition, `verification/SemanticBridge.lean` (`lake env lean --trust=0 verification/SemanticBridge.lean`, exit code 0, included directly in proof commit `c447055b006b0f7b46275cf8eb841e2f7898a909`) machine-checks pure-`Mathlib` ambient formulations on `EuclideanSpace ℝ (Fin 3)` (`ambient_erdos_991_finset_hausdorff`, `ambient_erdos_991_brauchart_hausdorff`, `ambient_erdos_991_epsilon_N_caps_and_balls`, `ambient_erdos_991_tuple_upperTriangular`, `ambient_exists_max_finset`, and `ambient_exists_max_tuple`) whose theorem signatures reference zero `JSP000824`, `PaperLib`, or `TauCeti` definitions.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `c447055b006b0f7b46275cf8eb841e2f7898a909`.
   - `lake exe cache get && lake build` succeeded across all 8,326 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 JSP000824.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` exited with code 0.
   - `lake exe axioms --root JSP000824` audited all 5 local modules (376 declarations) and 5,870 dependency modules with 0 duplicate declarations, 0 megatheorems, and `axioms-used: ["propext","Classical.choice","Quot.sound"]`.
   - `lake exe runLinter --no-build` passed across all 5 modules (2,029 declarations, 19 linters), and `lake exe module-system JSP000824` passed cleanly.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`) verified all eight exported target declarations (`Erdos991.erdos_991`, `Erdos991.erdos_991_brauchart`, `Erdos991.erdos_991_two_thirds_log`, `JSP000824.erdos_991_finset`, `JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy`, `JSP000824.erdos_991_tuple`, `JSP000824.abs_ncard_inter_sub_area_le_rpow_log`, `JSP000824.exists_isMaxDistProdFinset`) with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully solve the original problem?** **Yes.**
   - Both the affirmative `= o(n)` spherical cap equidistribution theorem and explicit quantitative $O(n^{2/3} (\log n)^{1/3})$ and $O(n^{3/4})$ bounds are proved unconditionally from standard Lean 4 axioms.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000824` (`problems/catalog-0801-0900.md`), `[Er64b]`, `[Br08]`, `[MaMa21]`, and `erdosproblems.com/991`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `JSP000824.lean` and `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check**: `lake env lean --trust=0` passed (exit code 0) on every source module and on `verification/SemanticBridge.lean`.
- **Cache provenance**: Upstream `.olean` caches for `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) were hydrated from Google DeepMind's official `lake exe cache get` release artifacts, and all `JSP000824.*` modules were compiled from clean source.

## Target & File Hashes (Commit `c447055b006b0f7b46275cf8eb841e2f7898a909`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `c1a0bd28a6171641edda8253774685b8866cd66b1039bdfb23bbffffbe9afb0b`
- `lake-manifest.json`: `0689662aed3d3975a5d76a9bae2c9169f56b0c751730d613726b3475307b076f`
- `JSP000824/Defs.lean`: `965fd0d4665dcdd8d3bc9820e7f800bf28bc0abf13a8b875a662e2229374bfde`
- `JSP000824/PositiveDefinite.lean`: `fb50799920c7c96925f943954a955fd5d511f468f723ab1a32c61d515179bec9`
- `JSP000824/ZonalKernel.lean`: `770f9b7c62579e926360142ec29289a1feee6ff4f6647451c96a3efe85efc3f6`
- `JSP000824/Main.lean`: `6aaad2625bdf2e212d8cada1e682b7b6872fe8e009b890bd4476bc1cd74b3fd2`
- `JSP000824.lean`: `bdef5d921c7b9a0f1ec87fb6455686bb9d13824636275eaf6724424be757b28c`
- `verification/SemanticBridge.lean`: `0586d09700805fc92d494a912944b591aaed12bdb1f9c3fb5758753180eefc12`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos991.erdos_991` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos991.erdos_991_brauchart` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos991.erdos_991_two_thirds_log` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000824.erdos_991_finset` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000824.erdos_991_tuple` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000824.abs_ncard_inter_sub_area_le_rpow_log` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000824.exists_isMaxDistProdFinset` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
