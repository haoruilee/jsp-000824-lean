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

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Geometry.Sphere.CapMeasure
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Conditional Positive Semidefiniteness of the Spherical Logarithmic Energy Form (`JSP-000824`)

For bounded measurable functions `g, h : S² → ℝ`, we study the bilinear logarithmic energy form

`logEnergyForm g h = ∫ x, ∫ y, log (1 / ‖x - y‖) * g x * h y dσ̃(y) dσ̃(x)`.

1. **Product-measure integrability and bilinear symmetry**: `Function.uncurry logChordKernel` is
   integrable on `σ̃ ⊗ σ̃`, so `logEnergyForm` is symmetric and bilinear on bounded measurable
   functions (`IsBoundedMeasurable`).
2. **Positive semidefiniteness on zero-mean functions**: for `r ∈ (0, 1)`, the regularized kernel
   `-(1 / 2) * log (2 * (1 - r * ⟪x, y⟫))` expands on zero-mean functions into the uniformly
   convergent power series `∑_{k ≥ 1} (r^k / (2k)) ⟪x, y⟫^k`
   (`Real.hasSum_pow_div_log_of_abs_lt_one`). Expanding `⟪x, y⟫^k` into coordinate monomial squares
   via `Fintype.sum_pow` yields nonnegativity for every `r ∈ (0, 1)`, and dominated convergence as
   `r_m = 1 - 1 / (m + 2) → 1` proves `0 ≤ logEnergyForm h h`.
3. **Bilinear Cauchy–Schwarz**: `(logEnergyForm g h) ^ 2 ≤ logEnergyForm g g * logEnergyForm h h`
   for all bounded measurable zero-mean functions `g, h : S² → ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace JSP000824

/-! ### 1. Bounded Measurable Functions and Product-Measure Integrability -/

/-- Predicate asserting that `g : S² → ℝ` is Borel measurable and uniformly bounded. -/
def IsBoundedMeasurable (g : S2 → ℝ) : Prop :=
  Measurable g ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : S2, |g x| ≤ M

theorem IsBoundedMeasurable.const (c : ℝ) : IsBoundedMeasurable (fun _ : S2 ↦ c) :=
  ⟨measurable_const, |c|, abs_nonneg c, fun _ ↦ le_rfl⟩

theorem IsBoundedMeasurable.add {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (fun x ↦ g x + h x) := by
  rcases hg with ⟨hgm, Mg, hMg0, hMg⟩
  rcases hh with ⟨hhm, Mh, hMh0, hMh⟩
  exact ⟨hgm.add hhm, Mg + Mh, add_nonneg hMg0 hMh0,
    fun x ↦ (abs_add_le (g x) (h x)).trans (add_le_add (hMg x) (hMh x))⟩

theorem IsBoundedMeasurable.sub {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (fun x ↦ g x - h x) := by
  rcases hg with ⟨hgm, Mg, hMg0, hMg⟩
  rcases hh with ⟨hhm, Mh, hMh0, hMh⟩
  exact ⟨hgm.sub hhm, Mg + Mh, add_nonneg hMg0 hMh0,
    fun x ↦ (abs_sub (g x) (h x)).trans (add_le_add (hMg x) (hMh x))⟩

theorem IsBoundedMeasurable.smul (c : ℝ) {g : S2 → ℝ} (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun x ↦ c * g x) := by
  rcases hg with ⟨hgm, Mg, hMg0, hMg⟩
  exact ⟨measurable_const.mul hgm, |c| * Mg, mul_nonneg (abs_nonneg c) hMg0,
    fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMg x) (abs_nonneg c)⟩

theorem IsBoundedMeasurable.indicator_const {s : Set S2} (hs : MeasurableSet s) (c : ℝ) :
    IsBoundedMeasurable (s.indicator fun _ ↦ c) := by
  refine ⟨measurable_const.indicator hs, |c|, abs_nonneg c, fun x ↦ ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

theorem IsBoundedMeasurable.of_continuous {g : S2 → ℝ} (hg : Continuous g) :
    IsBoundedMeasurable g := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.norm.continuousOn
  refine ⟨hg.measurable, |g x₀|, abs_nonneg _, fun x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hx₀ (Set.mem_univ x)

theorem IsBoundedMeasurable.integrable {g : S2 → ℝ} (hg : IsBoundedMeasurable g) :
    Integrable g uniformSphereProb := by
  rcases hg with ⟨hgm, M, -, hM⟩
  exact Integrable.of_bound hgm.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)

/-- Finite-sum closure of `IsBoundedMeasurable`. -/
theorem IsBoundedMeasurable.finset_sum {ι : Type*} (s : Finset ι) {f : ι → S2 → ℝ}
    (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedMeasurable.const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The `L¹` norm `∫ y, ‖logChordKernel x y‖ dσ̃(y)` is independent of `x ∈ S²`. -/
private lemma integral_norm_logChordKernel_eq (x : S2) :
    ∫ y : S2, ‖logChordKernel x y‖ ∂uniformSphereProb =
      ∫ y : S2, ‖logChordKernel northPoleS2 y‖ ∂uniformSphereProb := by
  let g : ℝ → ℝ := fun u ↦
    ‖if u = 1 then (0 : ℝ) else -(1 / 2) * Real.log (2 * (1 - u))‖
  have hg_meas : Measurable g :=
    (Measurable.ite (measurableSet_singleton 1) measurable_const
      (measurable_const.mul (Real.measurable_log.comp
        (measurable_const.mul (measurable_const.sub measurable_id))))).norm
  have hpoint (z : S2) (y : S2) : ‖logChordKernel z y‖ = g ⟪(z : E3), (y : E3)⟫ := by
    dsimp only [g]
    congr 1
    by_cases hzy : z = y
    · subst hzy
      simp [norm_eq_of_mem_sphere z]
    · have hlt : ⟪(z : E3), (y : E3)⟫ < 1 :=
        InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one
          (fun h ↦ hzy (Subtype.ext h)) (norm_eq_of_mem_sphere z) (norm_eq_of_mem_sphere y)
      simp [hlt.ne, logChordKernel_eq_neg_half_log_of_ne hzy]
  have hmap_eq : Measure.map (fun y : S2 ↦ ⟪(x : E3), (y : E3)⟫) uniformSphereProb =
      Measure.map (fun y : S2 ↦ ⟪(northPoleS2 : E3), (y : E3)⟫) uniformSphereProb := by
    have h1 := TauCeti.Probability.map_inner_uniformSphereMeasure two_le_finrank_E3 (x : E3)
    have h2 := TauCeti.Probability.map_inner_uniformSphereMeasure
      two_le_finrank_E3 (northPoleS2 : E3)
    rw [norm_eq_of_mem_sphere x] at h1
    rw [norm_eq_of_mem_sphere northPoleS2] at h2
    exact h1.trans h2.symm
  simp_rw [hpoint x, hpoint northPoleS2]
  rw [← integral_map (by fun_prop) hg_meas.aestronglyMeasurable, hmap_eq,
    integral_map (by fun_prop) hg_meas.aestronglyMeasurable]

/-- `Function.uncurry logChordKernel` is integrable on the product space `σ̃ ⊗ σ̃`. -/
theorem integrable_uncurry_logChordKernel :
    Integrable (Function.uncurry logChordKernel) (uniformSphereProb.prod uniformSphereProb) := by
  rw [integrable_prod_iff measurable_logChordKernel.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ integrable_logChordKernel x, ?_⟩
  change Integrable (fun x : S2 ↦ ∫ y : S2, ‖logChordKernel x y‖ ∂uniformSphereProb)
    uniformSphereProb
  simp_rw [integral_norm_logChordKernel_eq]
  exact integrable_const _

/-- For bounded measurable `g, h : S² → ℝ`, `(x, y) ↦ logChordKernel x y * g x * h y` is integrable
on `σ̃ ⊗ σ̃`. -/
theorem integrable_prod_logChordKernel_mul {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    Integrable (fun p : S2 × S2 ↦ logChordKernel p.1 p.2 * g p.1 * h p.2)
      (uniformSphereProb.prod uniformSphereProb) := by
  rcases hg with ⟨hgm, Mg, hMg0, hMg⟩
  rcases hh with ⟨hhm, Mh, _, hMh⟩
  refine (integrable_uncurry_logChordKernel.norm.const_mul (Mg * Mh)).mono' ?_ ?_
  · exact ((measurable_logChordKernel.mul (hgm.comp measurable_fst)).mul
      (hhm.comp measurable_snd)).aestronglyMeasurable
  · refine ae_of_all _ fun ⟨x, y⟩ ↦ ?_
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |logChordKernel x y| * |g x| * |h y|
        ≤ |logChordKernel x y| * Mg * Mh := by
          have h1 : |logChordKernel x y| * |g x| ≤ |logChordKernel x y| * Mg :=
            mul_le_mul_of_nonneg_left (hMg x) (abs_nonneg _)
          exact mul_le_mul h1 (hMh y) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMg0)
      _ = Mg * Mh * |logChordKernel x y| := by ring

/-- The diagonal `{p : S² × S² | p.1 = p.2}` has measure `0` under `σ̃ ⊗ σ̃`. -/
theorem prod_measure_diag_eq_zero :
    (uniformSphereProb.prod uniformSphereProb) {p : S2 × S2 | p.1 = p.2} = 0 := by
  have : NullSingletonClass uniformSphereProb :=
    TauCeti.Probability.nullSingletonClass_uniformSphereMeasure two_le_finrank_E3
  have hmeas : MeasurableSet {p : S2 × S2 | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  rw [Measure.prod_apply hmeas]
  simp only [Set.preimage_ofPred_eq]
  have hsing (x : S2) : {y : S2 | x = y} = {x} := by ext y; simp [eq_comm]
  simp_rw [hsing, measure_singleton, lintegral_zero]

/-! ### 2. The Bilinear Logarithmic Energy Form -/

/-- The bilinear logarithmic energy form
`B(g, h) = ∫ x, ∫ y, log (1 / ‖x - y‖) * g x * h y dσ̃(y) dσ̃(x)`. -/
def logEnergyForm (g h : S2 → ℝ) : ℝ :=
  ∫ x : S2, ∫ y : S2, logChordKernel x y * g x * h y ∂uniformSphereProb ∂uniformSphereProb

theorem logEnergyForm_eq_prod_integral {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    logEnergyForm g h =
      ∫ p : S2 × S2, logChordKernel p.1 p.2 * g p.1 * h p.2
        ∂(uniformSphereProb.prod uniformSphereProb) :=
  (integral_prod _ (integrable_prod_logChordKernel_mul hg hh)).symm

theorem logEnergyForm_symm {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    logEnergyForm g h = logEnergyForm h g := by
  unfold logEnergyForm
  rw [integral_integral_swap (integrable_prod_logChordKernel_mul hg hh)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [logChordKernel_symm]; ring

theorem logEnergyForm_add_left {g₁ g₂ h : S2 → ℝ}
    (hg₁ : IsBoundedMeasurable g₁) (hg₂ : IsBoundedMeasurable g₂) (hh : IsBoundedMeasurable h) :
    logEnergyForm (fun x ↦ g₁ x + g₂ x) h = logEnergyForm g₁ h + logEnergyForm g₂ h := by
  rw [logEnergyForm_eq_prod_integral (hg₁.add hg₂) hh,
    logEnergyForm_eq_prod_integral hg₁ hh, logEnergyForm_eq_prod_integral hg₂ hh,
    ← integral_add (integrable_prod_logChordKernel_mul hg₁ hh)
      (integrable_prod_logChordKernel_mul hg₂ hh)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)

theorem logEnergyForm_add_right {g h₁ h₂ : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh₁ : IsBoundedMeasurable h₁) (hh₂ : IsBoundedMeasurable h₂) :
    logEnergyForm g (fun x ↦ h₁ x + h₂ x) = logEnergyForm g h₁ + logEnergyForm g h₂ := by
  rw [logEnergyForm_symm hg (hh₁.add hh₂), logEnergyForm_add_left hh₁ hh₂ hg,
    logEnergyForm_symm hh₁ hg, logEnergyForm_symm hh₂ hg]

theorem logEnergyForm_smul_left (c : ℝ) {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    logEnergyForm (fun x ↦ c * g x) h = c * logEnergyForm g h := by
  rw [logEnergyForm_eq_prod_integral (hg.smul c) hh, logEnergyForm_eq_prod_integral hg hh,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)

theorem logEnergyForm_smul_right (c : ℝ) {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h) :
    logEnergyForm g (fun x ↦ c * h x) = c * logEnergyForm g h := by
  rw [logEnergyForm_symm hg (hh.smul c), logEnergyForm_smul_left c hh hg,
    logEnergyForm_symm hh hg]

/-! ### 3. Coordinate-Power Positivity and Regularized Logarithmic Kernel -/

/-- For every `m : ℕ` and bounded measurable `h : S² → ℝ`,
`∫ p, ⟪p.1, p.2⟫^m * h p.1 * h p.2 d(σ̃ ⊗ σ̃) ≥ 0`. -/
private lemma integral_inner_pow_nonneg (m : ℕ) {h : S2 → ℝ} (hh : IsBoundedMeasurable h) :
    0 ≤ ∫ p : S2 × S2, ⟪(p.1 : E3), (p.2 : E3)⟫ ^ m * h p.1 * h p.2
      ∂(uniformSphereProb.prod uniformSphereProb) := by
  rcases hh with ⟨hhm, M, hM0, hM⟩
  let φ : (Fin m → Fin 3) → S2 → ℝ := fun f x ↦ (∏ j : Fin m, (x : E3) (f j)) * h x
  have hφ_meas (f : Fin m → Fin 3) : Measurable (φ f) := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).mul hhm
    exact (EuclideanSpace.proj (f j)).continuous.measurable.comp continuous_subtype_val.measurable
  have hφ_bound (f : Fin m → Fin 3) (x : S2) : |φ f x| ≤ M := by
    dsimp only [φ]
    rw [abs_mul, Finset.abs_prod]
    have hprod_le : ∏ j : Fin m, |(x : E3) (f j)| ≤ 1 := by
      have hterm (j : Fin m) : |(x : E3) (f j)| ≤ 1 := by
        have hcoord : ‖(x : E3) (f j)‖ ≤ ‖(x : E3)‖ := PiLp.norm_apply_le (x : E3) (f j)
        simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere x] using hcoord
      clear hφ_meas hM hM0 hhm φ
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        simpa using mul_le_mul (hterm a) ih
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
    calc (∏ j : Fin m, |(x : E3) (f j)|) * |h x|
        ≤ 1 * M := mul_le_mul hprod_le (hM x) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hφ_int (f : Fin m → Fin 3) : Integrable (φ f) uniformSphereProb :=
    Integrable.of_bound (hφ_meas f).aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_bound f x)
  have hφ_prod_int (f : Fin m → Fin 3) :
      Integrable (fun p : S2 × S2 ↦ φ f p.1 * φ f p.2)
        (uniformSphereProb.prod uniformSphereProb) :=
    Integrable.of_bound
      (((hφ_meas f).comp measurable_fst).mul ((hφ_meas f).comp measurable_snd)).aestronglyMeasurable
      (M * M) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hφ_bound f p.1) (hφ_bound f p.2) (abs_nonneg _) hM0)
  have hexpand (p : S2 × S2) :
      ⟪(p.1 : E3), (p.2 : E3)⟫ ^ m * h p.1 * h p.2 =
        ∑ f : Fin m → Fin 3, φ f p.1 * φ f p.2 := by
    have hinner : ⟪(p.1 : E3), (p.2 : E3)⟫ = ∑ i : Fin 3, (p.1 : E3) i * (p.2 : E3) i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hinner, Fintype.sum_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp only [φ]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand]
  rw [integral_finset_sum_fn Finset.univ fun f _ ↦ hφ_prod_int f]
  refine Finset.sum_nonneg fun f _ ↦ ?_
  have hsplit : ∫ p : S2 × S2, φ f p.1 * φ f p.2 ∂(uniformSphereProb.prod uniformSphereProb) =
      (∫ x : S2, φ f x ∂uniformSphereProb) ^ 2 := by
    rw [integral_prod _ (hφ_prod_int f)]
    simp_rw [integral_const_mul, integral_mul_const, sq]
  rw [hsplit]
  exact sq_nonneg _

/-- For `r ∈ (0, 1)` and bounded measurable zero-mean `h : S² → ℝ`,
`∫ p, (-(1 / 2) * log (2 * (1 - r * ⟪p.1, p.2⟫))) * h p.1 * h p.2 d(σ̃ ⊗ σ̃) ≥ 0`. -/
private lemma integral_regLogKernel_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {h : S2 → ℝ} (hh : IsBoundedMeasurable h)
    (hmean : ∫ x : S2, h x ∂uniformSphereProb = 0) :
    0 ≤ ∫ p : S2 × S2,
      (-(1 / 2) * Real.log (2 * (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫))) * h p.1 * h p.2
      ∂(uniformSphereProb.prod uniformSphereProb) := by
  rcases hh with ⟨hhm, M, hM0, hM⟩
  have hh_bm : IsBoundedMeasurable h := ⟨hhm, M, hM0, hM⟩
  have hinter_bound (p : S2 × S2) : |r * ⟪(p.1 : E3), (p.2 : E3)⟫| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]
    have hcs := abs_real_inner_le_norm (p.1 : E3) (p.2 : E3)
    rw [norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere p.2, mul_one] at hcs
    exact mul_le_of_le_one_right hr0.le hcs
  have h1mr_pos (p : S2 × S2) : 0 < 1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫ := by
    linarith [(abs_le.mp (hinter_bound p)).2, hr1]
  have hconst_zero :
      ∫ p : S2 × S2, (-(1 / 2) * Real.log 2) * h p.1 * h p.2
        ∂(uniformSphereProb.prod uniformSphereProb) = 0 := by
    have hint_c : Integrable (fun p : S2 × S2 ↦ (-(1 / 2) * Real.log 2) * h p.1 * h p.2)
        (uniformSphereProb.prod uniformSphereProb) :=
      Integrable.of_bound
        (((measurable_const.mul (hhm.comp measurable_fst)).mul
          (hhm.comp measurable_snd)).aestronglyMeasurable)
        (|-(1 / 2) * Real.log 2| * M * M)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |-(1 / 2) * Real.log 2| * |h p.1| ≤ |-(1 / 2) * Real.log 2| * M :=
            mul_le_mul_of_nonneg_left (hM p.1) (abs_nonneg _)
          exact mul_le_mul h1 (hM p.2) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM0))
    rw [integral_prod _ hint_c]
    simp_rw [integral_const_mul, hmean, mul_zero, integral_zero]
  let S : ℕ → S2 × S2 → ℝ := fun N p ↦
    (∑ k ∈ Finset.range N, (r * ⟪(p.1 : E3), (p.2 : E3)⟫) ^ (k + 1) / ((k : ℝ) + 1)) *
      h p.1 * h p.2
  have hS_meas (N : ℕ) : AEStronglyMeasurable (S N) (uniformSphereProb.prod uniformSphereProb) := by
    refine (((Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_).mul
      (hhm.comp measurable_fst)).mul (hhm.comp measurable_snd)).aestronglyMeasurable
    have hcont_inner : Continuous fun p : S2 × S2 ↦ ⟪(p.1 : E3), (p.2 : E3)⟫ :=
      (continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)
    exact ((measurable_const.mul hcont_inner.measurable).pow_const (k + 1)).div measurable_const
  let B : ℝ := (r / (1 - r)) * M * M
  have hS_bound_pt (N : ℕ) (p : S2 × S2) : ‖S N p‖ ≤ B := by
    dsimp only [S, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hsum_le : |∑ k ∈ Finset.range N,
        (r * ⟪(p.1 : E3), (p.2 : E3)⟫) ^ (k + 1) / ((k : ℝ) + 1)| ≤ r / (1 - r) := by
      calc |∑ k ∈ Finset.range N,
              (r * ⟪(p.1 : E3), (p.2 : E3)⟫) ^ (k + 1) / ((k : ℝ) + 1)|
          ≤ ∑ k ∈ Finset.range N,
              |(r * ⟪(p.1 : E3), (p.2 : E3)⟫) ^ (k + 1) / ((k : ℝ) + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, r ^ (k + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
            calc |r * ⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) / ((k : ℝ) + 1)
                ≤ |r * ⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) / 1 :=
                  div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) zero_lt_one hk1
              _ = |r * ⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) := div_one _
              _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) (hinter_bound p) (k + 1)
        _ = r * ∑ k ∈ Finset.range N, r ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
        _ ≤ r * (1 - r)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hr0.le
            have hgeom := geom_sum_eq hr1.ne N
            have h1mr : 0 < 1 - r := sub_pos.mpr hr1
            have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
              rw [← neg_sub (1 : ℝ) (r ^ N), ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
            rw [hgeom, hrew, ← one_div]
            exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0.le N)) h1mr.le
        _ = r / (1 - r) := div_eq_mul_inv r (1 - r)
    have h1 : |∑ k ∈ Finset.range N,
        (r * ⟪(p.1 : E3), (p.2 : E3)⟫) ^ (k + 1) / ((k : ℝ) + 1)| * |h p.1| ≤
        (r / (1 - r)) * M :=
      mul_le_mul hsum_le (hM p.1) (abs_nonneg _) (div_nonneg hr0.le (sub_pos.mpr hr1).le)
    exact mul_le_mul h1 (hM p.2) (abs_nonneg _)
      (mul_nonneg (div_nonneg hr0.le (sub_pos.mpr hr1).le) hM0)
  have hS_bound (N : ℕ) : ∀ᵐ p : S2 × S2 ∂(uniformSphereProb.prod uniformSphereProb),
      ‖S N p‖ ≤ B := ae_of_all _ (hS_bound_pt N)
  have hS_nonneg (N : ℕ) :
      0 ≤ ∫ p : S2 × S2, S N p ∂(uniformSphereProb.prod uniformSphereProb) := by
    have hterm_int (k : ℕ) :
        Integrable (fun p : S2 × S2 ↦
          (r ^ (k + 1) / ((k : ℝ) + 1)) * (⟪(p.1 : E3), (p.2 : E3)⟫ ^ (k + 1) * h p.1 * h p.2))
          (uniformSphereProb.prod uniformSphereProb) := by
      have hcont_inner : Continuous fun p : S2 × S2 ↦ ⟪(p.1 : E3), (p.2 : E3)⟫ :=
        (continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)
      refine Integrable.of_bound
        ((measurable_const.mul (((hcont_inner.measurable.pow_const (k + 1)).mul
          (hhm.comp measurable_fst)).mul (hhm.comp measurable_snd))).aestronglyMeasurable)
        (|r ^ (k + 1) / ((k : ℝ) + 1)| * M * M)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      have hcs := abs_real_inner_le_norm (p.1 : E3) (p.2 : E3)
      rw [norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere p.2, mul_one] at hcs
      have hp1 : |⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) hcs
      have hm1 : |⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) * |h p.1| ≤ M := by
        simpa using mul_le_mul hp1 (hM p.1) (abs_nonneg _) zero_le_one
      have hm2 : |⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) * |h p.1| * |h p.2| ≤ M * M :=
        mul_le_mul hm1 (hM p.2) (abs_nonneg _) hM0
      calc |r ^ (k + 1) / ((k : ℝ) + 1)| *
              (|⟪(p.1 : E3), (p.2 : E3)⟫| ^ (k + 1) * |h p.1| * |h p.2|)
          ≤ |r ^ (k + 1) / ((k : ℝ) + 1)| * (M * M) :=
            mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)
        _ = |r ^ (k + 1) / ((k : ℝ) + 1)| * M * M := by ring
    have hS_eq : S N = fun p : S2 × S2 ↦ ∑ k ∈ Finset.range N,
        (r ^ (k + 1) / ((k : ℝ) + 1)) * (⟪(p.1 : E3), (p.2 : E3)⟫ ^ (k + 1) * h p.1 * h p.2) := by
      ext p
      dsimp only [S]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hS_eq, integral_finset_sum_fn (Finset.range N) fun k _ ↦ hterm_int k]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [integral_const_mul]
    exact mul_nonneg (div_nonneg (pow_nonneg hr0.le _) (by positivity))
      (integral_inner_pow_nonneg (k + 1) hh_bm)
  have hS_tendsto :
      ∀ᵐ p : S2 × S2 ∂(uniformSphereProb.prod uniformSphereProb),
        Tendsto (fun N ↦ S N p) atTop
          (𝓝 ((-Real.log (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫)) * h p.1 * h p.2)) := by
    refine ae_of_all _ fun p ↦ ?_
    have hlt1 : |r * ⟪(p.1 : E3), (p.2 : E3)⟫| < 1 := (hinter_bound p).trans_lt hr1
    have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one hlt1).tendsto_sum_nat
    exact (hsum.mul_const (h p.1)).mul_const (h p.2)
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hS_meas
    (integrable_const B) hS_bound hS_tendsto
  have hlog_nonneg :
      0 ≤ ∫ p : S2 × S2, (-Real.log (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫)) * h p.1 * h p.2
        ∂(uniformSphereProb.prod uniformSphereProb) :=
    ge_of_tendsto' hdct hS_nonneg
  have hint_log :
      Integrable (fun p : S2 × S2 ↦ (-Real.log (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫)) * h p.1 * h p.2)
        (uniformSphereProb.prod uniformSphereProb) := by
    refine Integrable.of_bound ?_ B ?_
    · have hcont_inner : Continuous fun p : S2 × S2 ↦ ⟪(p.1 : E3), (p.2 : E3)⟫ :=
        (continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)
      exact ((((Real.measurable_log.comp (measurable_const.sub
        (measurable_const.mul hcont_inner.measurable))).neg).mul
        (hhm.comp measurable_fst)).mul (hhm.comp measurable_snd)).aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      have hlim : Tendsto (fun N ↦ ‖S N p‖) atTop
          (𝓝 ‖(-Real.log (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫)) * h p.1 * h p.2‖) := by
        have hlt1 : |r * ⟪(p.1 : E3), (p.2 : E3)⟫| < 1 := (hinter_bound p).trans_lt hr1
        exact (((Real.hasSum_pow_div_log_of_abs_lt_one hlt1).tendsto_sum_nat.mul_const
          (h p.1)).mul_const (h p.2)).norm
      exact le_of_tendsto' hlim fun N ↦ hS_bound_pt N p
  have hsplit_ker (p : S2 × S2) :
      (-(1 / 2) * Real.log (2 * (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫))) * h p.1 * h p.2 =
        (-(1 / 2) * Real.log 2) * h p.1 * h p.2 +
          (1 / 2) * ((-Real.log (1 - r * ⟪(p.1 : E3), (p.2 : E3)⟫)) * h p.1 * h p.2) := by
    rw [Real.log_mul two_ne_zero (h1mr_pos p).ne']
    ring
  have hint_c : Integrable (fun p : S2 × S2 ↦ (-(1 / 2) * Real.log 2) * h p.1 * h p.2)
      (uniformSphereProb.prod uniformSphereProb) :=
    Integrable.of_bound
      (((measurable_const.mul (hhm.comp measurable_fst)).mul
        (hhm.comp measurable_snd)).aestronglyMeasurable)
      (|-(1 / 2) * Real.log 2| * M * M)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |-(1 / 2) * Real.log 2| * |h p.1| ≤ |-(1 / 2) * Real.log 2| * M :=
          mul_le_mul_of_nonneg_left (hM p.1) (abs_nonneg _)
        exact mul_le_mul h1 (hM p.2) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM0))
  simp_rw [hsplit_ker]
  rw [integral_add hint_c (hint_log.const_mul (1 / 2)), hconst_zero, zero_add,
    integral_const_mul]
  exact mul_nonneg (by norm_num) hlog_nonneg

/-! ### 4. Conditional Positive Semidefiniteness and Cauchy–Schwarz -/

/-- **Conditional positive semidefiniteness of `logEnergyForm`**: for every bounded measurable
function `h : S² → ℝ` with `∫ x, h x dσ̃(x) = 0`, `0 ≤ logEnergyForm h h`. -/
theorem logEnergyForm_self_nonneg {h : S2 → ℝ} (hh : IsBoundedMeasurable h)
    (hmean : ∫ x : S2, h x ∂uniformSphereProb = 0) :
    0 ≤ logEnergyForm h h := by
  rw [logEnergyForm_eq_prod_integral hh hh]
  rcases hh with ⟨hhm, M, hM0, hM⟩
  have hh_bm : IsBoundedMeasurable h := ⟨hhm, M, hM0, hM⟩
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hr_pos (m : ℕ) : 0 < r m := by
    dsimp only [r]
    have hm2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2) |>.mpr hm2]
  have hr_lt_one (m : ℕ) : r m < 1 := by
    dsimp only [r]
    linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  let F : ℕ → S2 × S2 → ℝ := fun m p ↦
    (-(1 / 2) * Real.log (2 * (1 - r m * ⟪(p.1 : E3), (p.2 : E3)⟫))) * h p.1 * h p.2
  have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) (uniformSphereProb.prod uniformSphereProb) := by
    have hcont_inner : Continuous fun p : S2 × S2 ↦ ⟪(p.1 : E3), (p.2 : E3)⟫ :=
      (continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)
    exact (((measurable_const.mul (Real.measurable_log.comp (measurable_const.mul
      (measurable_const.sub (measurable_const.mul hcont_inner.measurable))))).mul
      (hhm.comp measurable_fst)).mul (hhm.comp measurable_snd)).aestronglyMeasurable
  let bound : S2 × S2 → ℝ := fun p ↦ (Real.log 2 + |logChordKernel p.1 p.2|) * M * M
  have hbound_int : Integrable bound (uniformSphereProb.prod uniformSphereProb) := by
    have h1 : Integrable (fun _ : S2 × S2 ↦ Real.log 2)
        (uniformSphereProb.prod uniformSphereProb) := integrable_const _
    have h2 : Integrable (fun p : S2 × S2 ↦ |logChordKernel p.1 p.2|)
        (uniformSphereProb.prod uniformSphereProb) := integrable_uncurry_logChordKernel.norm
    simpa [bound, mul_assoc] using (h1.add h2).mul_const (M * M)
  have hae_ne : ∀ᵐ p : S2 × S2 ∂(uniformSphereProb.prod uniformSphereProb), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa using prod_measure_diag_eq_zero
  have hF_bound (m : ℕ) : ∀ᵐ p : S2 × S2 ∂(uniformSphereProb.prod uniformSphereProb),
      ‖F m p‖ ≤ bound p := by
    filter_upwards [hae_ne] with p hp_ne
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    set u : ℝ := ⟪(p.1 : E3), (p.2 : E3)⟫
    have hu_lt : u < 1 := InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one
      (fun hval ↦ hp_ne (Subtype.ext hval))
      (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2)
    have hu_ge : -1 ≤ u := by
      have hcs := abs_real_inner_le_norm (p.1 : E3) (p.2 : E3)
      rw [norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere p.2, mul_one] at hcs
      exact (abs_le.mp hcs).1
    have hrm0 : 0 ≤ r m := (hr_pos m).le
    have hrm1 : r m ≤ 1 := (hr_lt_one m).le
    have hlo : 1 - u ≤ 2 * (1 - r m * u) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · have hru : r m * u ≤ u := mul_le_of_le_one_left hu0 hrm1
        linarith
      · have hru : r m * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrm0 hu0.le
        linarith
    have hhi : 2 * (1 - r m * u) ≤ 4 := by
      have hru : -1 ≤ r m * u := by nlinarith
      linarith
    have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu_lt
    have harg_pos : 0 < 2 * (1 - r m * u) := lt_of_lt_of_le h1mu_pos hlo
    have hlog_hi : Real.log (2 * (1 - r m * u)) ≤ 2 * Real.log 2 := by
      calc Real.log (2 * (1 - r m * u))
          ≤ Real.log 4 := Real.log_le_log harg_pos hhi
        _ = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog_lo : -2 * logChordKernel p.1 p.2 - Real.log 2 ≤ Real.log (2 * (1 - r m * u)) := by
      have hker := logChordKernel_eq_neg_half_log_of_ne hp_ne
      have hlog1mu : Real.log (1 - u) = -2 * logChordKernel p.1 p.2 - Real.log 2 := by
        have hmul : Real.log (2 * (1 - u)) = Real.log 2 + Real.log (1 - u) :=
          Real.log_mul two_ne_zero h1mu_pos.ne'
        change logChordKernel p.1 p.2 = -(1 / 2) * Real.log (2 * (1 - u)) at hker
        linarith
      rw [← hlog1mu]
      exact Real.log_le_log h1mu_pos hlo
    have hker_abs : |-(1 / 2) * Real.log (2 * (1 - r m * u))| ≤
        Real.log 2 + |logChordKernel p.1 p.2| := by
      have habs : |Real.log (2 * (1 - r m * u))| ≤
          2 * (Real.log 2 + |logChordKernel p.1 p.2|) := by
        refine abs_le.mpr ⟨?_, ?_⟩ <;>
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
            neg_abs_le (logChordKernel p.1 p.2), le_abs_self (logChordKernel p.1 p.2)]
      rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      linarith
    have hm1 : |-(1 / 2) * Real.log (2 * (1 - r m * u))| * |h p.1| ≤
        (Real.log 2 + |logChordKernel p.1 p.2|) * M :=
      mul_le_mul hker_abs (hM p.1) (abs_nonneg _)
        (add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _))
    exact mul_le_mul hm1 (hM p.2) (abs_nonneg _)
      (mul_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _)) hM0)
  have hF_tendsto : ∀ᵐ p : S2 × S2 ∂(uniformSphereProb.prod uniformSphereProb),
      Tendsto (fun m ↦ F m p) atTop (𝓝 (logChordKernel p.1 p.2 * h p.1 * h p.2)) := by
    filter_upwards [hae_ne] with p hp_ne
    rw [logChordKernel_eq_neg_half_log_of_ne hp_ne]
    have hu_lt : ⟪(p.1 : E3), (p.2 : E3)⟫ < 1 :=
      InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one
        (fun hval ↦ hp_ne (Subtype.ext hval))
        (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2)
    have hpos : 2 * (1 - 1 * ⟪(p.1 : E3), (p.2 : E3)⟫) ≠ 0 := by linarith
    have hinner_lim : Tendsto (fun m ↦ 2 * (1 - r m * ⟪(p.1 : E3), (p.2 : E3)⟫)) atTop
        (𝓝 (2 * (1 - 1 * ⟪(p.1 : E3), (p.2 : E3)⟫))) :=
      (tendsto_const_nhds.sub (hr_tendsto.mul_const _)).const_mul 2
    have hlog_lim := ((Real.continuousAt_log hpos).tendsto.comp hinner_lim).const_mul (-(1 / 2))
    simpa [F, one_mul] using (hlog_lim.mul_const (h p.1)).mul_const (h p.2)
  have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
    hF_bound hF_tendsto
  exact ge_of_tendsto' hdct fun m ↦
    integral_regLogKernel_nonneg (hr_pos m) (hr_lt_one m) hh_bm hmean

/-- **Bilinear Cauchy–Schwarz inequality for `logEnergyForm`**: for any bounded measurable
zero-mean functions `g, h : S² → ℝ`,
`(logEnergyForm g h) ^ 2 ≤ logEnergyForm g g * logEnergyForm h h`. -/
theorem logEnergyForm_sq_le {g h : S2 → ℝ}
    (hg : IsBoundedMeasurable g) (hh : IsBoundedMeasurable h)
    (hg_mean : ∫ x : S2, g x ∂uniformSphereProb = 0)
    (hh_mean : ∫ x : S2, h x ∂uniformSphereProb = 0) :
    (logEnergyForm g h) ^ 2 ≤ logEnergyForm g g * logEnergyForm h h := by
  have hquad (t : ℝ) :
      0 ≤ logEnergyForm h h * t ^ 2 + 2 * logEnergyForm g h * t + logEnergyForm g g := by
    have hcomb_bm : IsBoundedMeasurable (fun x ↦ g x + t * h x) := hg.add (hh.smul t)
    have hcomb_mean : ∫ x : S2, (g x + t * h x) ∂uniformSphereProb = 0 := by
      rw [integral_add hg.integrable (hh.smul t).integrable, hg_mean, integral_const_mul,
        hh_mean, mul_zero, add_zero]
    have h0 := logEnergyForm_self_nonneg hcomb_bm hcomb_mean
    rw [logEnergyForm_add_left hg (hh.smul t) hcomb_bm,
      logEnergyForm_add_right hg hg (hh.smul t),
      logEnergyForm_add_right (hh.smul t) hg (hh.smul t),
      logEnergyForm_smul_right t hg hh,
      logEnergyForm_smul_left t hh hg,
      logEnergyForm_smul_left t hh (hh.smul t),
      logEnergyForm_smul_right t hh hh,
      logEnergyForm_symm hh hg] at h0
    linarith
  have hh_nn : 0 ≤ logEnergyForm h h := logEnergyForm_self_nonneg hh hh_mean
  rcases hh_nn.eq_or_lt with hh_zero | hh_pos
  · rw [← hh_zero, mul_zero]
    have hgh_zero : logEnergyForm g h = 0 := by
      by_contra hne
      have hq := hquad (-(logEnergyForm g g + 1) / (2 * logEnergyForm g h))
      rw [← hh_zero, zero_mul, zero_add] at hq
      have hcancel : 2 * logEnergyForm g h *
          (-(logEnergyForm g g + 1) / (2 * logEnergyForm g h)) = -(logEnergyForm g g + 1) :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
      linarith
    simp [hgh_zero]
  · have hq := hquad (-logEnergyForm g h / logEnergyForm h h)
    have hmul := mul_le_mul_of_nonneg_left hq hh_pos.le
    have hne : logEnergyForm h h ≠ 0 := hh_pos.ne'
    have hsimp : logEnergyForm h h *
        (logEnergyForm h h * (-logEnergyForm g h / logEnergyForm h h) ^ 2 +
          2 * logEnergyForm g h * (-logEnergyForm g h / logEnergyForm h h) +
          logEnergyForm g g) =
        logEnergyForm g g * logEnergyForm h h - (logEnergyForm g h) ^ 2 := by
      field_simp [hne]
      ring
    linarith

end JSP000824
