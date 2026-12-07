/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import JSP000824.Defs
public import JSP000824.PositiveDefinite
public import JSP000824.ZonalKernel
public import JSP000824.Main

/-!
# Root Module for `JSP-000824` (Erdős Problem #991)

Re-exports the complete `sorry`-free, standard-axiom-only Lean 4 (`v4.36.0`) formalization
resolving Erdős Problem #991 (`JSP-000824`):
* `Erdos991.erdos_991` / `JSP000824.erdos_991_finset` / `JSP000824.erdos_991_tuple`
* `Erdos991.erdos_991_brauchart` / `JSP000824.maxCapDiscrepancyCount_le_three_quarters`
* `Erdos991.erdos_991_two_thirds_log` / `JSP000824.maxCapDiscrepancyCount_le_rpow_log`
* `JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy`
* `JSP000824.exists_isMaxDistProdFinset` / `JSP000824.exists_isMaxDistProdTuple`
-/

@[expose] public section

/-- info: 'Erdos991.erdos_991' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos991.erdos_991

/-- info: 'Erdos991.erdos_991_brauchart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos991.erdos_991_brauchart

/--
info: 'Erdos991.erdos_991_two_thirds_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos991.erdos_991_two_thirds_log

/-- info: 'JSP000824.erdos_991_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000824.erdos_991_finset

/-- info: 'JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000824.erdos_991_tendsto_sphericalCapDiscrepancy

/-- info: 'JSP000824.erdos_991_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000824.erdos_991_tuple

/-- info: 'JSP000824.abs_ncard_inter_sub_area_le_rpow_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000824.abs_ncard_inter_sub_area_le_rpow_log

/-- info: 'JSP000824.exists_isMaxDistProdFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000824.exists_isMaxDistProdFinset
