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

public import PaperLib.Geometry.Sphere.CapArea
public import PaperLib.Geometry.Sphere.CapDiscrepancy
public import PaperLib.Geometry.Sphere.SphericalEnergy
public import PaperLib.Geometry.Sphere.VoronoiComparison

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Geometry.Sphere.CapMeasure
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Problem Definitions, Normalized Cap Area, and Fekete Energy Bounds (`JSP-000824`)

Foundational definitions and optimality lemmas for Erdős Problem #991 (`JSP-000824`) on the
two-dimensional unit sphere `S² ⊆ ℝ³`:

1. **Normalized surface area and spherical caps**: `JSP000824.normalizedCapArea C` is the
   `2`-dimensional Euclidean Hausdorff surface area of `C ⊆ S²` normalized by the total area of
   `S²` (`4π`), identified with `(uniformSphereMeasure E3 C).toReal`. `JSP000824.IsSphericalCap`
   covers both closed and open spherical caps (and hence all closed/open geodesic balls, chordal
   balls, and ambient Euclidean ball intersections with `S²`).
2. **Fekete point configurations maximizing `∏_{i < j} ‖w_i - w_j‖`**: both ordered-tuple
   maximizers (`JSP000824.IsMaxDistProdTuple`) and `n`-element `Finset` maximizers
   (`JSP000824.IsMaxDistProdFinset`) are defined, shown to exist by compactness of `(S²)ⁿ`, and
   proved mutually equivalent.
3. **Logarithmic equilibrium integral and Fekete energy upper bound**: for every `x ∈ S²`,
   `∫ y, log (1 / ‖x - y‖) dσ̃(y) = 1 / 2 - log 2`, and an inductive probabilistic-method argument
   yields `sphericalLogEnergy w ≤ n * (n - 1) * (1 / 2 - log 2)` for every maximizer `w`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace JSP000824

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The two-dimensional unit sphere `S² = {x ∈ ℝ³ | ‖x‖ = 1}`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Normalized rotation-invariant uniform probability measure `σ̃` on `S²`. -/
abbrev uniformSphereProb : Measure S2 := TauCeti.Probability.uniformSphereMeasure E3

/-- The north pole `(1, 0, 0) ∈ S²`. -/
def northPoleS2 : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

instance : Nonempty S2 := ⟨northPoleS2⟩

lemma finrank_E3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin

lemma two_le_finrank_E3 : 2 ≤ Module.finrank ℝ E3 := by
  rw [finrank_E3]; norm_num

instance : IsProbabilityMeasure uniformSphereProb := by
  have : Nontrivial E3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_E3]; norm_num)
  infer_instance

/-! ### 1. Normalized Surface Area and Spherical Caps on `S²` -/

/-- Surface area of `C ⊆ S²` normalized so that `area(S²) = 1`, defined directly as the ratio of
`2`-dimensional Euclidean Hausdorff measures `μHE[2] ((↑) '' C) / μHE[2] S²`. -/
def normalizedCapArea (C : Set S2) : ℝ :=
  (μHE[2] (((↑) : S2 → E3) '' C) / μHE[2] (Metric.sphere (0 : E3) 1)).toReal

/-- Normalized Hausdorff surface area on `S²` coincides identically with `uniformSphereProb` for
every subset `C ⊆ S²` (with no measurability hypothesis on `C`). -/
theorem normalizedCapArea_eq_uniformSphereProb (C : Set S2) :
    normalizedCapArea C = (uniformSphereProb C).toReal := by
  unfold normalizedCapArea uniformSphereProb
  have hbridge := Metric.euclideanHausdorffMeasure_image_sphere_zero_one (E := E3) C
  rw [finrank_E3] at hbridge
  norm_num only [Nat.reduceSub] at hbridge
  have hsph : μHE[2] (Metric.sphere (0 : E3) 1) = ENNReal.ofReal (4 * Real.pi) := by
    simpa using Metric.euclideanHausdorffMeasure_sphere_fin_three (0 : E3) zero_le_one
  have hne0 : μHE[2] (Metric.sphere (0 : E3) 1) ≠ 0 := by
    rw [hsph]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hnetop : μHE[2] (Metric.sphere (0 : E3) 1) ≠ ⊤ := by
    rw [hsph]; exact ENNReal.ofReal_ne_top
  rw [hbridge, mul_comm, ENNReal.mul_div_cancel_right hne0 hnetop]

/-- Predicate characterizing spherical caps on `S²`: a subset `C ⊆ S²` is a spherical cap if it is
either a closed spherical cap `{x ∈ S² | t ≤ ⟪x, u⟫}` or an open spherical cap
`{x ∈ S² | t < ⟪x, u⟫}` for some unit axis `u ∈ S²` and threshold `t ∈ ℝ`. -/
def IsSphericalCap (C : Set S2) : Prop :=
  ∃ u : S2, ∃ t : ℝ,
    C = Metric.closedSphericalCap (u : E3) t ∨ C = Metric.openSphericalCap (u : E3) t

/-- Every closed half-space slice `Metric.closedSphericalCap a t` (for arbitrary `a : E3`,
including `a = 0`) satisfies `IsSphericalCap`. -/
theorem isSphericalCap_closedSphericalCap (a : E3) (t : ℝ) :
    IsSphericalCap (Metric.closedSphericalCap a t) := by
  by_cases ha : a = 0
  · subst ha
    by_cases ht : t ≤ 0
    · refine ⟨northPoleS2, -1, Or.inl ?_⟩
      ext x
      simp only [Metric.mem_closedSphericalCap, inner_zero_right, ht, true_iff]
      have h := abs_real_inner_le_norm (x : E3) (northPoleS2 : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere northPoleS2, mul_one] at h
      linarith [(abs_le.mp h).1]
    · refine ⟨northPoleS2, 2, Or.inl ?_⟩
      ext x
      have hnot : ¬ t ≤ 0 := ht
      simp only [Metric.mem_closedSphericalCap, inner_zero_right, hnot, false_iff, not_le]
      have h := abs_real_inner_le_norm (x : E3) (northPoleS2 : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere northPoleS2, mul_one] at h
      linarith [(abs_le.mp h).2]
  · have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u : S2 := ⟨‖a‖⁻¹ • a, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']⟩
    refine ⟨u, t / ‖a‖, Or.inl ?_⟩
    ext x
    simp only [Metric.mem_closedSphericalCap, u, real_inner_smul_right, div_le_iff₀ hnorm_pos]
    rw [mul_comm ‖a‖⁻¹ ⟪(x : E3), a⟫, mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]

/-- Every open half-space slice `Metric.openSphericalCap a t` (for arbitrary `a : E3`, including
`a = 0`) satisfies `IsSphericalCap`. -/
theorem isSphericalCap_openSphericalCap (a : E3) (t : ℝ) :
    IsSphericalCap (Metric.openSphericalCap a t) := by
  by_cases ha : a = 0
  · subst ha
    by_cases ht : t < 0
    · refine ⟨northPoleS2, -2, Or.inr ?_⟩
      ext x
      simp only [Metric.mem_openSphericalCap, inner_zero_right, ht, true_iff]
      have h := abs_real_inner_le_norm (x : E3) (northPoleS2 : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere northPoleS2, mul_one] at h
      linarith [(abs_le.mp h).1]
    · refine ⟨northPoleS2, 1, Or.inr ?_⟩
      ext x
      simp only [Metric.mem_openSphericalCap, inner_zero_right, ht, false_iff, not_lt]
      have h := abs_real_inner_le_norm (x : E3) (northPoleS2 : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere northPoleS2, mul_one] at h
      exact (abs_le.mp h).2
  · have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u : S2 := ⟨‖a‖⁻¹ • a, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']⟩
    refine ⟨u, t / ‖a‖, Or.inr ?_⟩
    ext x
    simp only [Metric.mem_openSphericalCap, u, real_inner_smul_right, div_lt_iff₀ hnorm_pos]
    rw [mul_comm ‖a‖⁻¹ ⟪(x : E3), a⟫, mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]

/-- Every closed metric ball on `S²` is a spherical cap. -/
theorem isSphericalCap_closedBall (x₀ : S2) (r : ℝ) :
    IsSphericalCap (Metric.closedBall x₀ r) := by
  by_cases hr : 0 ≤ r
  · rw [Metric.closedBall_unitSphere_eq_closedSphericalCap x₀ hr]
    exact ⟨x₀, 1 - r ^ 2 / 2, Or.inl rfl⟩
  · rw [Metric.closedBall_eq_empty.mpr (not_le.mp hr)]
    refine ⟨northPoleS2, 1, Or.inr ?_⟩
    ext x
    simp only [mem_empty_iff_false, Metric.mem_openSphericalCap, false_iff, not_lt]
    have h := abs_real_inner_le_norm (x : E3) (northPoleS2 : E3)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere northPoleS2, mul_one] at h
    exact (abs_le.mp h).2

/-- Every open metric ball on `S²` is a spherical cap. -/
theorem isSphericalCap_ball (x₀ : S2) (r : ℝ) :
    IsSphericalCap (Metric.ball x₀ r) := by
  by_cases hr : 0 < r
  · rw [Metric.ball_unitSphere_eq_openSphericalCap x₀ hr]
    exact ⟨x₀, 1 - r ^ 2 / 2, Or.inr rfl⟩
  · rw [Metric.ball_eq_empty.mpr (not_lt.mp hr)]
    refine ⟨northPoleS2, 1, Or.inr ?_⟩
    ext x
    simp only [mem_empty_iff_false, Metric.mem_openSphericalCap, false_iff, not_lt]
    have h := abs_real_inner_le_norm (x : E3) (northPoleS2 : E3)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere northPoleS2, mul_one] at h
    exact (abs_le.mp h).2

/-- The intersection of `S²` with any ambient closed Euclidean ball `Metric.closedBall c r` in
`ℝ³` is a spherical cap. -/
theorem isSphericalCap_preimage_ambient_closedBall (c : E3) (r : ℝ) :
    IsSphericalCap (((↑) : S2 → E3) ⁻¹' Metric.closedBall c r) := by
  by_cases hr : 0 ≤ r
  · convert isSphericalCap_closedSphericalCap c ((1 + ‖c‖ ^ 2 - r ^ 2) / 2) using 1
    ext x
    simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, Metric.mem_closedSphericalCap]
    rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow]
    constructor <;> intro h <;> linarith
  · have hemp : (((↑) : S2 → E3) ⁻¹' Metric.closedBall c r) = ∅ := by
      rw [Metric.closedBall_eq_empty.mpr (not_le.mp hr), preimage_empty]
    rw [hemp]
    simpa [Metric.ball_eq_empty.mpr le_rfl] using isSphericalCap_ball northPoleS2 0

/-- The intersection of `S²` with any ambient open Euclidean ball `Metric.ball c r` in `ℝ³` is a
spherical cap. -/
theorem isSphericalCap_preimage_ambient_ball (c : E3) (r : ℝ) :
    IsSphericalCap (((↑) : S2 → E3) ⁻¹' Metric.ball c r) := by
  by_cases hr : 0 < r
  · convert isSphericalCap_openSphericalCap c ((1 + ‖c‖ ^ 2 - r ^ 2) / 2) using 1
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, Metric.mem_openSphericalCap]
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow]
    constructor <;> intro h <;> linarith
  · have hemp : (((↑) : S2 → E3) ⁻¹' Metric.ball c r) = ∅ := by
      rw [Metric.ball_eq_empty.mpr (not_lt.mp hr), preimage_empty]
    rw [hemp]
    simpa [Metric.ball_eq_empty.mpr le_rfl] using isSphericalCap_ball northPoleS2 0

/-- Every closed geodesic ball `{x ∈ S² | arccos ⟪x, x₀⟫ ≤ θ}` on `S²` (for arbitrary `x₀ : S2`
and `θ : ℝ`) is a spherical cap. -/
theorem isSphericalCap_closedGeodesicBall (x₀ : S2) (θ : ℝ) :
    IsSphericalCap {x : S2 | Real.arccos ⟪(x : E3), (x₀ : E3)⟫ ≤ θ} := by
  by_cases h0 : θ < 0
  · refine ⟨x₀, 1, Or.inr ?_⟩
    ext x
    have hcs := abs_real_inner_le_norm (x : E3) (x₀ : E3)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, mul_one] at hcs
    have hnn := Real.arccos_nonneg ⟪(x : E3), (x₀ : E3)⟫
    simp only [mem_ofPred_eq, Metric.mem_openSphericalCap]
    exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith [(abs_le.mp hcs).2])⟩
  · by_cases hpi : θ ≤ Real.pi
    · refine ⟨x₀, Real.cos θ, Or.inl ?_⟩
      ext x
      have hcs := abs_real_inner_le_norm (x : E3) (x₀ : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, mul_one] at hcs
      rcases abs_le.mp hcs with ⟨hlo, hhi⟩
      have hanti := Real.strictAntiOn_cos.le_iff_ge
        ⟨not_lt.mp h0, hpi⟩
        ⟨Real.arccos_nonneg ⟪(x : E3), (x₀ : E3)⟫, Real.arccos_le_pi ⟪(x : E3), (x₀ : E3)⟫⟩
      rw [Real.cos_arccos hlo hhi] at hanti
      simp only [mem_ofPred_eq, Metric.mem_closedSphericalCap]
      exact hanti.symm
    · refine ⟨x₀, -1, Or.inl ?_⟩
      ext x
      have hcs := abs_real_inner_le_norm (x : E3) (x₀ : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, mul_one] at hcs
      have hle_pi := Real.arccos_le_pi ⟪(x : E3), (x₀ : E3)⟫
      simp only [mem_ofPred_eq, Metric.mem_closedSphericalCap]
      exact ⟨fun _ ↦ (abs_le.mp hcs).1, fun _ ↦ hle_pi.trans (not_le.mp hpi).le⟩

/-- Every open geodesic ball `{x ∈ S² | arccos ⟪x, x₀⟫ < θ}` on `S²` (for arbitrary `x₀ : S2`
and `θ : ℝ`) is a spherical cap. -/
theorem isSphericalCap_openGeodesicBall (x₀ : S2) (θ : ℝ) :
    IsSphericalCap {x : S2 | Real.arccos ⟪(x : E3), (x₀ : E3)⟫ < θ} := by
  by_cases h0 : θ ≤ 0
  · refine ⟨x₀, 1, Or.inr ?_⟩
    ext x
    have hcs := abs_real_inner_le_norm (x : E3) (x₀ : E3)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, mul_one] at hcs
    have hnn := Real.arccos_nonneg ⟪(x : E3), (x₀ : E3)⟫
    simp only [mem_ofPred_eq, Metric.mem_openSphericalCap]
    exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith [(abs_le.mp hcs).2])⟩
  · by_cases hpi : θ ≤ Real.pi
    · refine ⟨x₀, Real.cos θ, Or.inr ?_⟩
      ext x
      have hcs := abs_real_inner_le_norm (x : E3) (x₀ : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, mul_one] at hcs
      rcases abs_le.mp hcs with ⟨hlo, hhi⟩
      have hanti := Real.strictAntiOn_cos.lt_iff_gt
        ⟨(not_le.mp h0).le, hpi⟩
        ⟨Real.arccos_nonneg ⟪(x : E3), (x₀ : E3)⟫, Real.arccos_le_pi ⟪(x : E3), (x₀ : E3)⟫⟩
      rw [Real.cos_arccos hlo hhi] at hanti
      simp only [mem_ofPred_eq, Metric.mem_openSphericalCap]
      exact hanti.symm
    · refine ⟨x₀, -1, Or.inl ?_⟩
      ext x
      have hcs := abs_real_inner_le_norm (x : E3) (x₀ : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x₀, mul_one] at hcs
      have hle_pi := Real.arccos_le_pi ⟪(x : E3), (x₀ : E3)⟫
      simp only [mem_ofPred_eq, Metric.mem_closedSphericalCap]
      exact ⟨fun _ ↦ (abs_le.mp hcs).1, fun _ ↦ lt_of_le_of_lt hle_pi (not_le.mp hpi)⟩

/-- Open and closed spherical caps with the same unit axis `u : S2` and threshold `t : ℝ` have
identical normalized surface area. -/
theorem normalizedCapArea_openSphericalCap_eq_closedSphericalCap (u : S2) (t : ℝ) :
    normalizedCapArea (Metric.openSphericalCap (u : E3) t) =
      normalizedCapArea (Metric.closedSphericalCap (u : E3) t) := by
  rw [normalizedCapArea_eq_uniformSphereProb, normalizedCapArea_eq_uniformSphereProb]
  have hu : (u : E3) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero u
  rw [PaperLib.Metric.uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap_of_ne_zero
    two_le_finrank_E3 hu t]

/-- Exact normalized surface area `(1 - t) / 2` of `Metric.closedSphericalCap (u : E3) t` for
`u : S2` and `t ∈ [-1, 1]`. -/
theorem normalizedCapArea_closedSphericalCap (u : S2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    normalizedCapArea (Metric.closedSphericalCap (u : E3) t) = (1 - t) / 2 := by
  rw [normalizedCapArea_eq_uniformSphereProb]
  exact PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_fin3 u ht

/-! ### 2. Pairwise Distance Product and Fekete Configurations on `S²` -/

/-- The product `∏_{i < j} ‖w i - w j‖` of pairwise Euclidean chordal distances for an ordered
`n`-tuple `w : Fin n → S²`. -/
def pairwiseDistProdTuple {n : ℕ} (w : Fin n → S2) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ‖(w i : E3) - (w j : E3)‖

/-- Nonnegativity of `pairwiseDistProdTuple w`. -/
theorem pairwiseDistProdTuple_nonneg {n : ℕ} (w : Fin n → S2) :
    0 ≤ pairwiseDistProdTuple w :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- Continuity of `w ↦ pairwiseDistProdTuple w` on `(S²)ⁿ`. -/
theorem continuous_pairwiseDistProdTuple (n : ℕ) :
    Continuous (pairwiseDistProdTuple (n := n)) := by
  unfold pairwiseDistProdTuple
  fun_prop

/-- Squaring `pairwiseDistProdTuple w` gives the full off-diagonal product
`∏_{(i, j) ∈ offDiag} ‖w i - w j‖`. -/
theorem pairwiseDistProdTuple_sq_eq_prod_offDiag {n : ℕ} (w : Fin n → S2) :
    (pairwiseDistProdTuple w) ^ 2 =
      ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖(w p.1 : E3) - (w p.2 : E3)‖ := by
  let U : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  let L : Finset (Fin n × Fin n) := U.filter fun p ↦ p.1 < p.2
  let R : Finset (Fin n × Fin n) := U.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint L R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : L ∪ R = U := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, U, L, R, Finset.mem_offDiag, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1),
      fun hne ↦ (lt_or_gt_of_ne hne).elim (fun h1 ↦ Or.inl ⟨hne, h1⟩) (fun h2 ↦ Or.inr ⟨hne, h2⟩)⟩
  have hprodL : ∏ p ∈ L, ‖(w p.1 : E3) - (w p.2 : E3)‖ = pairwiseDistProdTuple w := by
    unfold pairwiseDistProdTuple
    have hL_eq : L = (Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.filter (i < ·))).map
        ⟨fun s ↦ (s.1, s.2), fun a b h ↦ by cases a; cases b; cases h; rfl⟩ := by
      ext ⟨i, j⟩
      simp only [L, U, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun ⟨_, hij⟩ ↦ ⟨⟨i, j⟩, hij, rfl⟩,
        fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by cases heq; exact ⟨hab.ne, hab⟩⟩
    rw [hL_eq, Finset.prod_map, Finset.prod_sigma]
    rfl
  have hprodR : ∏ p ∈ R, ‖(w p.1 : E3) - (w p.2 : E3)‖ =
      ∏ p ∈ L, ‖(w p.1 : E3) - (w p.2 : E3)‖ := by
    refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [R, L, U, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ hp
      refine ⟨(j, i), ?_, rfl⟩
      simp only [R, L, U, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · intro ⟨i, j⟩ _
      exact norm_sub_rev (w i : E3) (w j : E3)
  change (pairwiseDistProdTuple w) ^ 2 = ∏ p ∈ U, ‖(w p.1 : E3) - (w p.2 : E3)‖
  rw [← hunion, Finset.prod_union hdisj, hprodR, hprodL, sq]

/-- `pairwiseDistProdTuple w` is strictly positive if and only if `w` is injective. -/
theorem pairwiseDistProdTuple_pos_iff_injective {n : ℕ} (w : Fin n → S2) :
    0 < pairwiseDistProdTuple w ↔ Function.Injective w := by
  have hnonneg := pairwiseDistProdTuple_nonneg w
  have hsq : 0 < pairwiseDistProdTuple w ↔ 0 < (pairwiseDistProdTuple w) ^ 2 :=
    ⟨fun h ↦ sq_pos_of_pos h, fun h ↦ lt_of_le_of_ne hnonneg fun hz ↦ by simp [← hz] at h⟩
  rw [hsq, pairwiseDistProdTuple_sq_eq_prod_offDiag]
  constructor
  · intro hpos i j hij
    by_contra hne
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n)).offDiag := by
      simp [Finset.mem_offDiag, hne]
    have hzero : ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖(w p.1 : E3) - (w p.2 : E3)‖ = 0 :=
      Finset.prod_eq_zero hmem (by simp [hij])
    linarith
  · intro hinj
    refine Finset.prod_pos fun p hp ↦ ?_
    simp only [Finset.mem_offDiag] at hp
    exact norm_sub_pos_iff.mpr fun hval ↦ hp.2.2 (hinj (Subtype.ext hval))

/-- For a non-injective tuple `w`, `pairwiseDistProdTuple w = 0`. -/
theorem pairwiseDistProdTuple_eq_zero_of_not_injective {n : ℕ} {w : Fin n → S2}
    (hw : ¬ Function.Injective w) : pairwiseDistProdTuple w = 0 :=
  le_antisymm (not_lt.mp (mt (pairwiseDistProdTuple_pos_iff_injective w).mp hw))
    (pairwiseDistProdTuple_nonneg w)

/-- For an injective tuple `w`, `-2 * log (pairwiseDistProdTuple w)` equals
`InnerProductGeometry.sphericalLogEnergy (fun i ↦ (w i : E3))`. -/
theorem neg_two_mul_log_pairwiseDistProdTuple {n : ℕ} {w : Fin n → S2}
    (hw : Function.Injective w) :
    -2 * Real.log (pairwiseDistProdTuple w) =
      InnerProductGeometry.sphericalLogEnergy (fun i ↦ (w i : E3)) := by
  have hpos : 0 < pairwiseDistProdTuple w := (pairwiseDistProdTuple_pos_iff_injective w).mpr hw
  have hlog_sq : 2 * Real.log (pairwiseDistProdTuple w) =
      Real.log ((pairwiseDistProdTuple w) ^ 2) := by
    rw [Real.log_pow]; ring
  have hne : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖(w p.1 : E3) - (w p.2 : E3)‖ ≠ 0 := by
    intro p hp
    simp only [Finset.mem_offDiag] at hp
    exact (norm_sub_pos_iff.mpr fun hval ↦ hp.2.2 (hw (Subtype.ext hval))).ne'
  calc -2 * Real.log (pairwiseDistProdTuple w)
      = -Real.log ((pairwiseDistProdTuple w) ^ 2) := by linarith [hlog_sq]
    _ = -Real.log (∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ‖(w p.1 : E3) - (w p.2 : E3)‖) := by rw [pairwiseDistProdTuple_sq_eq_prod_offDiag]
    _ = -∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          Real.log ‖(w p.1 : E3) - (w p.2 : E3)‖ := by rw [Real.log_prod hne]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          Real.log (1 / ‖(w p.1 : E3) - (w p.2 : E3)‖) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [one_div, Real.log_inv]
    _ = InnerProductGeometry.sphericalLogEnergy (fun i ↦ (w i : E3)) := rfl

/-- Permutation-invariant product `∏_{i < j} ‖w_i - w_j‖` for a finite subset `A ⊆ S²`, defined
canonically as `√(∏_{(x, y) ∈ A.offDiag} ‖x - y‖)`. -/
def pairwiseDistProdFinset (A : Finset S2) : ℝ :=
  Real.sqrt (∏ p ∈ A.offDiag, ‖(p.1 : E3) - (p.2 : E3)‖)

/-- For any injective tuple `w : Fin n → S²`, `pairwiseDistProdFinset (Finset.univ.image w)`
agrees with `pairwiseDistProdTuple w`. -/
theorem pairwiseDistProdFinset_image_eq {n : ℕ} {w : Fin n → S2} (hw : Function.Injective w) :
    pairwiseDistProdFinset (Finset.univ.image w) = pairwiseDistProdTuple w := by
  unfold pairwiseDistProdFinset
  have hbij : ∏ p ∈ (Finset.univ.image w).offDiag, ‖(p.1 : E3) - (p.2 : E3)‖ =
      ∏ q ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖(w q.1 : E3) - (w q.2 : E3)‖ := by
    symm
    refine Finset.prod_bij (fun q _ ↦ (w q.1, w q.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨i, j⟩ hq
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_image] at hq ⊢
      exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, fun h ↦ hq (hw h)⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases Prod.mk.inj h with
      | intro h1 h2 => exact Prod.ext (hw h1) (hw h2)
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hxy⟩
      refine ⟨(i, j), ?_, rfl⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact fun hij ↦ hxy (congrArg w hij)
  rw [hbij, ← pairwiseDistProdTuple_sq_eq_prod_offDiag,
    Real.sqrt_sq (pairwiseDistProdTuple_nonneg w)]

/-- Predicate asserting that `w : Fin n → S²` maximizes `∏_{i < j} ‖w i - w j‖` over all
`n`-tuples on `S²`. -/
def IsMaxDistProdTuple {n : ℕ} (w : Fin n → S2) : Prop :=
  ∀ v : Fin n → S2, pairwiseDistProdTuple v ≤ pairwiseDistProdTuple w

/-- Predicate asserting that `A ⊆ S²` is an `n`-element subset maximizing `∏_{i < j} ‖w_i - w_j‖`
over all `n`-element subsets of `S²`. -/
def IsMaxDistProdFinset (n : ℕ) (A : Finset S2) : Prop :=
  A.card = n ∧ ∀ B : Finset S2, B.card = n → pairwiseDistProdFinset B ≤ pairwiseDistProdFinset A

/-! ### 3. Logarithmic Chordal Kernel and Equilibrium Energy `1 / 2 - log 2` -/

/-- The logarithmic chordal kernel `R₀(x, y) = log (1 / ‖x - y‖)` on `S² × S²` (equal to `0` on
the diagonal `x = y` by `Real.log_zero`). -/
def logChordKernel (x y : S2) : ℝ :=
  Real.log (1 / ‖(x : E3) - (y : E3)‖)

theorem logChordKernel_symm (x y : S2) : logChordKernel x y = logChordKernel y x := by
  simp only [logChordKernel, norm_sub_rev]

@[simp]
theorem logChordKernel_self (x : S2) : logChordKernel x x = 0 := by
  simp [logChordKernel]

theorem logChordKernel_eq_neg_half_log_of_ne {x y : S2} (hxy : x ≠ y) :
    logChordKernel x y = -(1 / 2) * Real.log (2 * (1 - ⟪(x : E3), (y : E3)⟫)) := by
  have hnorm_pos : 0 < ‖(x : E3) - (y : E3)‖ :=
    norm_sub_pos_iff.mpr fun h ↦ hxy (Subtype.ext h)
  have hsq : ‖(x : E3) - (y : E3)‖ ^ 2 = 2 * (1 - ⟪(x : E3), (y : E3)⟫) :=
    InnerProductGeometry.norm_sub_sq_eq_two_mul_one_sub_inner
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)
  have hlog : Real.log (2 * (1 - ⟪(x : E3), (y : E3)⟫)) = 2 * Real.log ‖(x : E3) - (y : E3)‖ := by
    rw [← hsq, Real.log_pow]; ring
  rw [logChordKernel, one_div, Real.log_inv, hlog]
  ring

theorem measurable_logChordKernel : Measurable (Function.uncurry logChordKernel) := by
  change Measurable fun p : S2 × S2 ↦ Real.log (1 / ‖(p.1 : E3) - (p.2 : E3)‖)
  fun_prop

private lemma betaMeasure_one_one_eq_restrict :
    ProbabilityTheory.betaMeasure 1 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, one_mul,
      show (1 : ℝ) + 1 = 1 + 1 by rfl, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one,
      div_one]
  have hdens :
      (fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal 1 1 x)) =
        (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · have hx_mem : x ∈ Ioo (0 : ℝ) 1 := hx
      rw [indicator_of_mem hx_mem, ProbabilityTheory.betaPDFReal,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), hbeta]
      simp
    · have hx_nmem : x ∉ Ioo (0 : ℝ) 1 := hx
      rw [indicator_of_notMem hx_nmem, ProbabilityTheory.betaPDFReal,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]
      simp
  ext s hs
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs, hdens,
    setLIntegral_indicator measurableSet_Ioo, setLIntegral_one, Measure.restrict_apply hs,
    inter_comm]

/-- For every `x ∈ S²`, `y ↦ logChordKernel x y` is integrable with respect to
`uniformSphereProb`, and its integral equals `1 / 2 - Real.log 2`. -/
theorem integrable_and_integral_logChordKernel (x : S2) :
    Integrable (logChordKernel x) uniformSphereProb ∧
      ∫ y : S2, logChordKernel x y ∂uniformSphereProb = 1 / 2 - Real.log 2 := by
  let g : ℝ → ℝ := fun u ↦ if u = 1 then 0 else -(1 / 2) * Real.log (2 * (1 - u))
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton 1) measurable_const
      (measurable_const.mul (Real.measurable_log.comp
        (measurable_const.mul (measurable_const.sub measurable_id))))
  have hcomp : logChordKernel x = fun y : S2 ↦ g ⟪(x : E3), (y : E3)⟫ := by
    ext y
    by_cases hxy : x = y
    · subst hxy
      simp [g, norm_eq_of_mem_sphere x]
    · have hlt : ⟪(x : E3), (y : E3)⟫ < 1 :=
        InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one
          (fun h ↦ hxy (Subtype.ext h)) (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)
      simp only [g, hlt.ne, ↓reduceIte, logChordKernel_eq_neg_half_log_of_ne hxy]
  have hmap : Measure.map (fun y : S2 ↦ ⟪(x : E3), (y : E3)⟫) uniformSphereProb =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun s : ℝ ↦ -1 + 2 * s) := by
    have h1 := TauCeti.Probability.map_inner_uniformSphereMeasure two_le_finrank_E3 (x : E3)
    rw [finrank_E3, norm_eq_of_mem_sphere x] at h1
    norm_num at h1
    simpa [uniformSphereProb, betaMeasure_one_one_eq_restrict] using h1
  have hgs_eq : EqOn (fun s : ℝ ↦ g (-1 + 2 * s))
      (fun s : ℝ ↦ -Real.log 2 - (1 / 2) * Real.log (1 - s)) (Ioo (0 : ℝ) 1) := by
    intro s hs
    have hne1 : -1 + 2 * s ≠ 1 := by linarith [hs.2]
    have h1ms : 0 < 1 - s := by linarith [hs.2]
    simp only [g, hne1, ↓reduceIte]
    have h4 : 2 * (1 - (-1 + 2 * s)) = (2 : ℝ) ^ 2 * (1 - s) := by ring
    rw [h4, Real.log_mul (by positivity) h1ms.ne', Real.log_pow]
    push_cast
    ring
  have hint_log : IntervalIntegrable (fun s : ℝ ↦ Real.log (1 - s)) volume 0 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1).symm
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ -Real.log 2 - (1 / 2) * Real.log (1 - s))
      (Ioo (0 : ℝ) 1) volume := by
    have hII : IntervalIntegrable (fun s : ℝ ↦ -Real.log 2 - (1 / 2) * Real.log (1 - s))
        volume 0 1 :=
      intervalIntegrable_const.sub (hint_log.const_mul (1 / 2))
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hII)
  have hint_gs : Integrable (fun s : ℝ ↦ g (-1 + 2 * s)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hint_rhs.congr_fun hgs_eq.symm measurableSet_Ioo
  have hint_g_map :
      Integrable g (Measure.map (fun y : S2 ↦ ⟪(x : E3), (y : E3)⟫) uniformSphereProb) := by
    rw [hmap]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable (by fun_prop)).mpr hint_gs
  have hint_x : Integrable (logChordKernel x) uniformSphereProb := by
    rw [hcomp]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable (by fun_prop)).mp hint_g_map
  refine ⟨hint_x, ?_⟩
  calc ∫ y : S2, logChordKernel x y ∂uniformSphereProb
      = ∫ y : S2, g ⟪(x : E3), (y : E3)⟫ ∂uniformSphereProb := by rw [hcomp]
    _ = ∫ u : ℝ, g u ∂(Measure.map (fun y : S2 ↦ ⟪(x : E3), (y : E3)⟫) uniformSphereProb) := by
        rw [integral_map (by fun_prop) hg_meas.aestronglyMeasurable]
    _ = ∫ s in Ioo (0 : ℝ) 1, g (-1 + 2 * s) := by
        rw [hmap, integral_map (by fun_prop) hg_meas.aestronglyMeasurable]
    _ = ∫ s in Ioo (0 : ℝ) 1, (-Real.log 2 - (1 / 2) * Real.log (1 - s)) :=
        setIntegral_congr_fun measurableSet_Ioo hgs_eq
    _ = ∫ s in (0 : ℝ)..1, (-Real.log 2 - (1 / 2) * Real.log (1 - s)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = (∫ _s in (0 : ℝ)..1, (-Real.log 2)) -
          (1 / 2) * ∫ s in (0 : ℝ)..1, Real.log (1 - s) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_log.const_mul (1 / 2)),
          intervalIntegral.integral_const_mul]
    _ = 1 / 2 - Real.log 2 := by
        rw [intervalIntegral.integral_const,
          intervalIntegral.integral_comp_sub_left Real.log 1, sub_self, sub_zero, integral_log]
        simp only [smul_eq_mul, Real.log_one, Real.log_zero]
        ring

theorem integrable_logChordKernel (x : S2) : Integrable (logChordKernel x) uniformSphereProb :=
  (integrable_and_integral_logChordKernel x).1

theorem integral_logChordKernel (x : S2) :
    ∫ y : S2, logChordKernel x y ∂uniformSphereProb = 1 / 2 - Real.log 2 :=
  (integrable_and_integral_logChordKernel x).2

/-- Finite-sum integrability helper for `ℝ`-valued functions. -/
theorem integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum Bochner integral linearity helper for `ℝ`-valued functions. -/
theorem integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 4. Probabilistic Existence of Low-Energy Configurations and Fekete Optimality -/

/-- For every `n : ℕ`, there exists an injective configuration `u : Fin n → S²` whose discrete
logarithmic energy is at most `n * (n - 1) * (1 / 2 - log 2)`. -/
theorem exists_injective_sphericalLogEnergy_le (n : ℕ) :
    ∃ u : Fin n → S2, Function.Injective u ∧
      InnerProductGeometry.sphericalLogEnergy (fun i ↦ (u i : E3)) ≤
        (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - Real.log 2) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp [InnerProductGeometry.sphericalLogEnergy_def]
  | succ m ih =>
    rcases ih with ⟨u, hu_inj, hu_energy⟩
    let κ₀ : ℝ := 1 / 2 - Real.log 2
    let F : S2 → ℝ := fun y ↦ ∑ i : Fin m, logChordKernel (u i) y
    have hF_int : Integrable F uniformSphereProb :=
      integrable_finset_sum_fn Finset.univ fun i _ ↦ integrable_logChordKernel (u i)
    have hF_mean : ∫ y : S2, F y ∂uniformSphereProb = (m : ℝ) * κ₀ := by
      simp only [F]
      rw [integral_finset_sum_fn Finset.univ fun i _ ↦ integrable_logChordKernel (u i)]
      simp only [integral_logChordKernel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, κ₀]
    have : NullSingletonClass uniformSphereProb :=
      TauCeti.Probability.nullSingletonClass_uniformSphereMeasure two_le_finrank_E3
    have hS_null : uniformSphereProb (Set.range u) = 0 :=
      (Set.finite_range u).measure_zero uniformSphereProb
    have hex : ∃ y₀ : S2, y₀ ∉ Set.range u ∧ F y₀ ≤ (m : ℝ) * κ₀ := by
      by_contra! hgt
      let G : S2 → ℝ := fun y ↦ F y - (m : ℝ) * κ₀
      have hG_int : Integrable G uniformSphereProb := hF_int.sub (integrable_const _)
      have hG_mean : ∫ y : S2, G y ∂uniformSphereProb = 0 := by
        simp only [G]
        rw [integral_sub hF_int (integrable_const _), hF_mean, integral_const,
          Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
      have hae_pos : ∀ᵐ y : S2 ∂uniformSphereProb, 0 < G y := by
        rw [ae_iff]
        refine measure_mono_null (fun y hy ↦ ?_) hS_null
        by_contra hnotMem
        exact hy (sub_pos.mpr (hgt y hnotMem))
      have hae_nonneg : 0 ≤ᵐ[uniformSphereProb] G := hae_pos.mono fun _ h ↦ h.le
      have hae_zero : G =ᵐ[uniformSphereProb] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hG_int).mp hG_mean
      have hae_false : ∀ᵐ _y : S2 ∂uniformSphereProb, False := by
        filter_upwards [hae_pos, hae_zero] with y h1 h2
        exact h1.ne' h2
      rw [ae_iff] at hae_false
      simp at hae_false
    rcases hex with ⟨y₀, hy₀_notMem, hy₀_le⟩
    let u' : Fin (m + 1) → S2 := Fin.snoc u y₀
    have hu'_inj : Function.Injective u' := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j₀ =>
          exfalso
          simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hy₀_notMem ⟨j₀, hij.symm⟩
      | cast i₀ =>
        induction j using Fin.lastCases with
        | last =>
          exfalso
          simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hy₀_notMem ⟨i₀, hij⟩
        | cast j₀ =>
          simp only [u', Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hu_inj hij)
    refine ⟨u', hu'_inj, ?_⟩
    have hsplit : InnerProductGeometry.sphericalLogEnergy (fun i ↦ (u' i : E3)) =
        InnerProductGeometry.sphericalLogEnergy (fun i ↦ (u i : E3)) + 2 * F y₀ := by
      rw [InnerProductGeometry.sphericalLogEnergy_eq_sum_erase,
        InnerProductGeometry.sphericalLogEnergy_eq_sum_erase, Fin.sum_univ_castSucc]
      have hlast : ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m),
          Real.log (1 / ‖(u' (Fin.last m) : E3) - (u' j : E3)‖) = F y₀ := by
        have herase : (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
            Finset.univ.map Fin.castSuccEmb := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          refine ⟨fun hne ↦ ⟨j.castPred hne, Fin.castSucc_castPred j hne⟩, ?_⟩
          rintro ⟨i, rfl⟩
          exact Fin.castSucc_ne_last i
        rw [herase, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, u', Fin.snoc_last, Fin.snoc_castSucc, F, logChordKernel,
          norm_sub_rev]
      have hcast : ∀ i : Fin m,
          ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase i.castSucc,
            Real.log (1 / ‖(u' i.castSucc : E3) - (u' j : E3)‖) =
          (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
            Real.log (1 / ‖(u i : E3) - (u j : E3)‖)) + logChordKernel (u i) y₀ := by
        intro i
        have hins : insert (Fin.last m)
            ((Finset.univ.erase i).map Fin.castSuccEmb) =
            (Finset.univ : Finset (Fin (m + 1))).erase i.castSucc := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
            and_true, Fin.castSuccEmb_apply]
          constructor
          · rintro (rfl | ⟨k, hk, rfl⟩)
            · exact (Fin.castSucc_ne_last i).symm
            · exact Fin.castSucc_inj.not.mpr hk
          · intro hj
            induction j using Fin.lastCases with
            | last => exact Or.inl rfl
            | cast k =>
              exact Or.inr ⟨k, fun hki ↦ hj (congrArg Fin.castSucc hki), rfl⟩
        have hnotMem : Fin.last m ∉ (Finset.univ.erase i).map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _
          exact Fin.castSucc_ne_last k
        rw [← hins, Finset.sum_insert hnotMem, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, u', Fin.snoc_castSucc, Fin.snoc_last, logChordKernel]
        ring
      simp_rw [hcast, hlast, Finset.sum_add_distrib]
      dsimp only [F]
      ring
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    dsimp only [κ₀] at hy₀_le ⊢
    calc InnerProductGeometry.sphericalLogEnergy (fun i ↦ (u i : E3)) + 2 * F y₀
        ≤ (m : ℝ) * ((m : ℝ) - 1) * (1 / 2 - Real.log 2) +
            2 * ((m : ℝ) * (1 / 2 - Real.log 2)) := by
          linarith [hu_energy, hy₀_le]
      _ = ((m : ℝ) + 1) * (((m : ℝ) + 1) - 1) * (1 / 2 - Real.log 2) := by ring

/-- Global maximizers of `pairwiseDistProdTuple` exist on `(S²)ⁿ` for every `n : ℕ`. -/
theorem exists_isMaxDistProdTuple (n : ℕ) :
    ∃ w : Fin n → S2, IsMaxDistProdTuple w := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_pairwiseDistProdTuple n).continuousOn
  exact ⟨w, fun v ↦ hw (Set.mem_univ v)⟩

/-- Every tuple `w : Fin n → S²` maximizing `∏_{i < j} ‖w i - w j‖` is injective. -/
theorem IsMaxDistProdTuple.injective {n : ℕ} {w : Fin n → S2} (hw : IsMaxDistProdTuple w) :
    Function.Injective w := by
  obtain ⟨u, hu_inj, -⟩ := exists_injective_sphericalLogEnergy_le n
  have hpos_u : 0 < pairwiseDistProdTuple u :=
    (pairwiseDistProdTuple_pos_iff_injective u).mpr hu_inj
  exact (pairwiseDistProdTuple_pos_iff_injective w).mp (hpos_u.trans_le (hw u))

/-- Every tuple `w : Fin n → S²` maximizing `∏_{i < j} ‖w i - w j‖` minimizes
`InnerProductGeometry.sphericalLogEnergy` among injective tuples and satisfies
`sphericalLogEnergy w ≤ n * (n - 1) * (1 / 2 - log 2)`. -/
theorem IsMaxDistProdTuple.sphericalLogEnergy_le {n : ℕ} {w : Fin n → S2}
    (hw : IsMaxDistProdTuple w) :
    InnerProductGeometry.sphericalLogEnergy (fun i ↦ (w i : E3)) ≤
      (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - Real.log 2) := by
  obtain ⟨u, hu_inj, hu_energy⟩ := exists_injective_sphericalLogEnergy_le n
  have hw_inj : Function.Injective w := hw.injective
  have hpos_u : 0 < pairwiseDistProdTuple u :=
    (pairwiseDistProdTuple_pos_iff_injective u).mpr hu_inj
  have hlog_le : Real.log (pairwiseDistProdTuple u) ≤ Real.log (pairwiseDistProdTuple w) :=
    Real.log_le_log hpos_u (hw u)
  have henergy_le : InnerProductGeometry.sphericalLogEnergy (fun i ↦ (w i : E3)) ≤
      InnerProductGeometry.sphericalLogEnergy (fun i ↦ (u i : E3)) := by
    rw [← neg_two_mul_log_pairwiseDistProdTuple hw_inj,
      ← neg_two_mul_log_pairwiseDistProdTuple hu_inj]
    linarith
  exact henergy_le.trans hu_energy

/-- Equivalence between `Finset` maximizers and ordered-tuple maximizers: if `w : Fin n → S²`
satisfies `IsMaxDistProdTuple w`, then `Finset.univ.image w` has cardinality `n` and satisfies
`IsMaxDistProdFinset n`. -/
theorem IsMaxDistProdTuple.isMaxDistProdFinset {n : ℕ} {w : Fin n → S2}
    (hw : IsMaxDistProdTuple w) :
    IsMaxDistProdFinset n (Finset.univ.image w) := by
  have hcard : (Finset.univ.image w).card = n := by
    rw [Finset.card_image_of_injective _ hw.injective, Finset.card_fin]
  refine ⟨hcard, fun B hB ↦ ?_⟩
  let e : Fin n ≃ B := (Finset.equivFinOfCardEq hB).symm
  let v : Fin n → S2 := fun i ↦ (e i : S2)
  have hv_inj : Function.Injective v := fun i j hij ↦ e.injective (Subtype.ext hij)
  have himg_v : Finset.univ.image v = B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, v]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [← himg_v, pairwiseDistProdFinset_image_eq hv_inj,
    pairwiseDistProdFinset_image_eq hw.injective]
  exact hw v

/-- Global `n`-element `Finset` maximizers of `pairwiseDistProdFinset` exist on `S²` for every
`n : ℕ`. -/
theorem exists_isMaxDistProdFinset (n : ℕ) :
    ∃ A : Finset S2, IsMaxDistProdFinset n A := by
  obtain ⟨w, hw⟩ := exists_isMaxDistProdTuple n
  exact ⟨Finset.univ.image w, hw.isMaxDistProdFinset⟩

/-- Conversely, every `Finset` maximizer `A` (`IsMaxDistProdFinset n A`) arises as
`Finset.univ.image w` for an injective ordered-tuple maximizer `w : Fin n → S²`. -/
theorem IsMaxDistProdFinset.exists_isMaxDistProdTuple {n : ℕ} {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) :
    ∃ w : Fin n → S2, Function.Injective w ∧ Finset.univ.image w = A ∧ IsMaxDistProdTuple w := by
  let e : Fin n ≃ A := (Finset.equivFinOfCardEq hA.1).symm
  let w : Fin n → S2 := fun i ↦ (e i : S2)
  have hw_inj : Function.Injective w := fun i j hij ↦ e.injective (Subtype.ext hij)
  have himg_w : Finset.univ.image w = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, w]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨w, hw_inj, himg_w, fun v ↦ ?_⟩
  by_cases hv_inj : Function.Injective v
  · have hcard_v : (Finset.univ.image v).card = n := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
    have hle := hA.2 (Finset.univ.image v) hcard_v
    rwa [pairwiseDistProdFinset_image_eq hv_inj, ← himg_w,
      pairwiseDistProdFinset_image_eq hw_inj] at hle
  · rw [pairwiseDistProdTuple_eq_zero_of_not_injective hv_inj]
    exact pairwiseDistProdTuple_nonneg w

end JSP000824
