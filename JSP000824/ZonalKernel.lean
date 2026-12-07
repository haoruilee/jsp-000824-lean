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

public import JSP000824.PositiveDefinite

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import PaperLib.Geometry.Sphere.CapMeasure
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Azimuthal Zonal Kernel Identity and Cap-Smoothing Energy Bound (`JSP-000824`)

This module computes the exact 1D reduction of the spherical logarithmic potential against any
bounded measurable zonal test function around an arbitrary pole `a ∈ S²` and deduces the
`O((log n) / n)` energy bound for the cap-smoothed empirical zero-mean density of any Fekete point
configuration:

1. **Azimuthal zonal kernel identity (`integral_logChordKernel_zonal`)**: defining
   `zonalLogKernel v u = -(1 / 2) * log (1 + max v u) - (1 / 2) * log (1 - min v u)`,
   spherical polar integration (`Metric.integral_toSphere_eq_integral_polar`) combined with the
   half-angle complex chord identity and Mathlib's
   `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` yields, for every `x, a ∈ S²` and
   bounded measurable `ψ : ℝ → ℝ`,
   `∫ y, logChordKernel x y * ψ ⟪y, a⟫ dσ̃(y) = (1 / 2) * ∫ u in -1..1, zonalLogKernel ⟪x, a⟫ u * ψ u`.
2. **Cap-averaging inequalities**: on small caps `smallCap a η = closedSphericalCap a (1 - 2η)`
   (`0 < η ≤ 1 / 4`, normalized area `η`, chordal radius `≤ 2√η`), off-diagonal cap averages
   satisfy `≤ logChordKernel a b + 2η` for all `a ≠ b` (without any disjointness assumption), while
   diagonal self-energy satisfies `≤ (1 / 2) * (1 - log (2η))`.
3. **Smoothed Fekete empirical energy bound (`logEnergyForm_smoothedEmpiricalDensity_le`)**: at
   scale `η = 1 / (16n)` (`n ≥ 2`), every `IsMaxDistProdTuple w` satisfies
   `logEnergyForm h_η h_η ≤ 4 * log (n + 2) / n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace JSP000824

/-! ### 1. The 1D Azimuthal Zonal Logarithmic Kernel -/

/-- The 1D azimuthal average of `log (1 / ‖x - y‖)` at heights `v = ⟪x, a⟫` and `u = ⟪y, a⟫`:
`K_zonal(v, u) = -(1 / 2) * log (1 + max v u) - (1 / 2) * log (1 - min v u)`. -/
def zonalLogKernel (v u : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 + max v u) - (1 / 2) * Real.log (1 - min v u)

theorem zonalLogKernel_symm (v u : ℝ) : zonalLogKernel v u = zonalLogKernel u v := by
  simp only [zonalLogKernel, max_comm, min_comm]

theorem measurable_zonalLogKernel_right (v : ℝ) : Measurable (zonalLogKernel v) := by
  unfold zonalLogKernel
  fun_prop

theorem zonalLogKernel_eq_neg_half_log_mul {v u : ℝ}
    (h1 : 0 < 1 + max v u) (h2 : 0 < 1 - min v u) :
    zonalLogKernel v u = -(1 / 2) * Real.log ((1 + max v u) * (1 - min v u)) := by
  rw [zonalLogKernel, Real.log_mul h1.ne' h2.ne']
  ring

/-! ### 2. Unit Circle Surface Measure on `ℂ` and 2D Orthogonal Subspaces -/

private def unitCirclePt (θ : ℝ) : sphere (0 : ℂ) 1 :=
  ⟨circleMap 0 1 θ, by simp [norm_circleMap_zero]⟩

private lemma continuous_unitCirclePt : Continuous unitCirclePt :=
  Continuous.subtype_mk (continuous_circleMap 0 1) _

private lemma measurePreserving_unitCirclePt_Ioo_neg_pi_pi :
    MeasurePreserving unitCirclePt (volume.restrict (Ioo (-Real.pi) Real.pi))
      (volume : Measure ℂ).toSphere := by
  refine ⟨continuous_unitCirclePt.measurable, ?_⟩
  have hfinrank_C : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  let u0 : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let proj : ℂ → sphere (0 : ℂ) 1 := fun z ↦
    if hz : z = 0 then u0 else ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
  have hproj_meas : Measurable proj := Measurable.subtype_mk <|
    (show (fun z : ℂ ↦ (proj z : ℂ)) = fun z : ℂ ↦ if z = 0 then (1 : ℂ) else ‖z‖⁻¹ • z from
      funext fun z ↦ by by_cases hz : z = 0 <;> simp [proj, u0, hz]) ▸
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (continuous_norm.measurable.inv.smul measurable_id)
  have hproj_smul (r : ℝ) (hr : 0 < r) (u : sphere (0 : ℂ) 1) : proj (r • (u : ℂ)) = u := by
    have hne : r • (u : ℂ) ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_mem_sphere one_ne_zero u)
    simp only [proj, dite_eq_right hne]
    apply Subtype.ext
    change ‖r • (u : ℂ)‖⁻¹ • (r • (u : ℂ)) = (u : ℂ)
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le,
      inv_smul_smul₀ hr.ne']
  have hrad_half : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = (2 : ℝ≥0∞)⁻¹ := by
    have h1 := TauCeti.lintegral_ofReal_pow_Ioo 1 zero_le_one
    norm_num at h1
    simpa [ENNReal.ofReal_ofNat] using h1
  ext s hs
  let f : sphere (0 : ℂ) 1 → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  let F : ℂ → ℝ≥0∞ := fun z ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) ‖z‖ * f (proj z)
  have hF : Measurable F :=
    ((measurable_const.indicator measurableSet_Ioo).comp continuous_norm.measurable).mul
      (hf.comp hproj_meas)
  have hRHS : ∫⁻ z : ℂ, F z = (2 : ℝ≥0∞)⁻¹ * (volume : Measure ℂ).toSphere s := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hF, hfinrank_C]
    norm_num only [Nat.reduceSub, pow_one]
    rw [← lintegral_indicator_one hs, ← lintegral_const_mul _ hf]
    refine lintegral_congr fun u ↦ ?_
    rw [← hrad_half, ← lintegral_mul_const _ (by fun_prop), ← Ioi_inter_Iio, inter_comm (Ioi _),
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [F, f]
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le, hproj_smul r hr u]
    by_cases hr1 : r < 1
    · simp [mem_Ioo.mpr ⟨hr, hr1⟩, hr1]
    · simp [hr1]
  have hLHS : ∫⁻ z : ℂ, F z =
      (2 : ℝ≥0∞)⁻¹ * (volume.restrict (Ioo (-Real.pi) Real.pi)) (unitCirclePt ⁻¹' s) := by
    rw [← Complex.lintegral_comp_polarCoord_symm F]
    have htarget :
        ∫⁻ p in _root_.polarCoord.target, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
          ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
            (ENNReal.ofReal p.1 * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) p.1) *
              f (unitCirclePt p.2) := by
      rw [_root_.polarCoord_target]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ hp ↦ ?_
      have hr : 0 < r := hp.1
      dsimp only [F]
      have hsymm : Complex.polarCoord.symm (r, θ) = r • (unitCirclePt θ : ℂ) := by
        have h0 := TauCeti.add_polarCoord_symm_eq_circleMap 0 (r, θ)
        rw [zero_add] at h0
        rw [h0]
        simp [unitCirclePt, circleMap, Complex.real_smul]
      rw [hsymm, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le,
        hproj_smul r hr, smul_eq_mul, mul_assoc]
    have hm1 : Measurable fun r : ℝ ↦
        ENNReal.ofReal r * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) r :=
      measurable_id.ennreal_ofReal.mul (measurable_const.indicator measurableSet_Ioo)
    have hm2 : Measurable fun θ : ℝ ↦ f (unitCirclePt θ) :=
      hf.comp continuous_unitCirclePt.measurable
    rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    congr 1
    · rw [← hrad_half, ← Ioi_inter_Iio, inter_comm (Ioi _),
        ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
      exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        by_cases hr1 : r < 1 <;> simp [hr, hr1]
    · have hpre : (fun θ : ℝ ↦ f (unitCirclePt θ)) = (unitCirclePt ⁻¹' s).indicator 1 := by
        ext θ; by_cases hθ : unitCirclePt θ ∈ s <;> simp [f, hθ]
      rw [hpre, lintegral_indicator_one (continuous_unitCirclePt.measurable hs)]
  rw [Measure.map_apply continuous_unitCirclePt.measurable hs]
  have hmul := congrArg (fun x ↦ (2 : ℝ≥0∞) * x) (hLHS.symm.trans hRHS)
  rwa [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul, one_mul] at hmul

private lemma integrable_and_integral_toSphere_complex
    {g : sphere (0 : ℂ) 1 → ℝ} (hg_meas : Measurable g)
    (hg_int : IntervalIntegrable (fun θ ↦ g (unitCirclePt θ)) volume 0 (2 * Real.pi)) :
    Integrable g (volume : Measure ℂ).toSphere ∧
      ∫ u : sphere (0 : ℂ) 1, g u ∂(volume : Measure ℂ).toSphere =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (unitCirclePt θ) := by
  have hper : Function.Periodic (fun θ ↦ g (unitCirclePt θ)) (2 * Real.pi) := fun θ ↦ by
    show g ⟨circleMap 0 1 (θ + 2 * Real.pi), _⟩ = g ⟨circleMap 0 1 θ, _⟩
    congr 1
    exact Subtype.ext ((periodic_circleMap 0 1) θ)
  have hII_neg : IntervalIntegrable (fun θ ↦ g (unitCirclePt θ)) volume (-Real.pi) Real.pi :=
    hper.intervalIntegrable₀ (by positivity) hg_int (-Real.pi) Real.pi
  have hint_Ioo : Integrable (fun θ ↦ g (unitCirclePt θ))
      (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp hII_neg
  have hmp := measurePreserving_unitCirclePt_Ioo_neg_pi_pi
  have hint_sph : Integrable g (volume : Measure ℂ).toSphere := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      hint_Ioo
  refine ⟨hint_sph, ?_⟩
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hshift_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hshift_eq

/-- Real linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] W` attached to an `OrthonormalBasis (Fin 2) ℝ W`. -/
private def complexEquivOfBasis {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis (Fin 2) ℝ W) : ℂ ≃ₗᵢ[ℝ] W where
  toFun z := z.re • b 0 + z.im • b 1
  map_add' z₁ z₂ := by simp [add_smul]; abel
  map_smul' c z := by simp [smul_add, mul_smul]
  invFun w := ⟨⟪b 0, w⟫, ⟪b 1, w⟫⟩
  left_inv z := by
    apply Complex.ext <;> simp [inner_add_right, real_inner_smul_right]
  right_inv w := by
    have hsum := b.sum_repr' w
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  norm_map' z := by
    change ‖z.re • b 0 + z.im • b 1‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq (z.re • b 0),
      ← real_inner_self_eq_norm_sq (z.im • b 1),
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [b.inner_eq_one, b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
    ring

private def sphereMapOfEquiv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Φ : ℂ ≃ₗᵢ[ℝ] W) : sphere (0 : ℂ) 1 → sphere (0 : W) 1 :=
  Subtype.map Φ fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [Φ.norm_map, hz]

private lemma coe_sphereMapOfEquiv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Φ : ℂ ≃ₗᵢ[ℝ] W) (z : sphere (0 : ℂ) 1) :
    (sphereMapOfEquiv Φ z : W) = Φ (z : ℂ) := rfl

private lemma measurable_sphereMapOfEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Φ : ℂ ≃ₗᵢ[ℝ] W) : Measurable (sphereMapOfEquiv Φ) :=
  Φ.continuous.measurable.subtype_map _

private lemma map_toSphere_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) (Φ : ℂ ≃ₗᵢ[ℝ] W) :
    ((volume : Measure ℂ).toSphere).map (sphereMapOfEquiv Φ) =
      (volume : Measure W).toSphere := by
  have hfs_meas : Measurable (sphereMapOfEquiv Φ) := measurable_sphereMapOfEquiv Φ
  have hmap_unif : (TauCeti.Probability.uniformSphereMeasure ℂ).map (sphereMapOfEquiv Φ) =
      TauCeti.Probability.uniformSphereMeasure W :=
    Φ.map_uniformSphereMeasure
  have huniv_C : (volume : Measure ℂ).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [← measurePreserving_unitCirclePt_Ioo_neg_pi_pi.map_eq,
      Measure.map_apply continuous_unitCirclePt.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    ring_nf
  have huniv_W : (volume : Measure W).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [TauCeti.toSphere_volume_apply_univ, hW]
    norm_num [Real.Gamma_one]
  rw [TauCeti.Probability.uniformSphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
    huniv_C, huniv_W] at hmap_unif
  ext s hs
  have hs' := congrArg (fun μ : Measure (sphere (0 : W) 1) ↦
    ENNReal.ofReal (2 * Real.pi) * μ s) hmap_unif
  rw [Measure.map_apply hfs_meas hs, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_mul, one_mul] at hs'
  rwa [Measure.map_apply hfs_meas hs]

/-! ### 3. Half-Angle Complex Chord Identity and Azimuthal Circle Average -/

/-- Pure half-angle complex chord identity: for `0 < R = 2 * sin (t / 2) * cos (α / 2)` (`cos (α / 2) > 0`)
and `z_x : ℂ` with `‖z_x‖ = sin α`, setting `ζ = (cos (t / 2) / cos (α / 2)) • z_x` satisfies
`‖circleMap 0 R θ - ζ‖ ^ 2 = 2 - 2 * cos α * cos t - 2 * sin t * ⟪z_x, circleMap 0 1 θ⟫`,
`R ^ 2 = (1 - cos t) * (1 + cos α)`, and `‖ζ‖ ^ 2 = (1 + cos t) * (1 - cos α)`. -/
private lemma halfAngle_circleMap_chord_sq {t α : ℝ} {zx : ℂ}
    (hsin_t2 : 0 < Real.sin (t / 2)) (hcos_t2 : 0 ≤ Real.cos (t / 2))
    (hcos_α2 : 0 < Real.cos (α / 2)) (hzx : ‖zx‖ = Real.sin α) (θ : ℝ) :
    let R := 2 * Real.sin (t / 2) * Real.cos (α / 2)
    let ζ := (Real.cos (t / 2) / Real.cos (α / 2)) • zx
    R ^ 2 = (1 - Real.cos t) * (1 + Real.cos α) ∧
      ‖ζ‖ ^ 2 = (1 + Real.cos t) * (1 - Real.cos α) ∧
      ‖circleMap 0 R θ - ζ‖ ^ 2 =
        2 - 2 * Real.cos α * Real.cos t - 2 * Real.sin t * ⟪zx, (unitCirclePt θ : ℂ)⟫ := by
  intro R ζ
  have hR_pos : 0 < R := mul_pos (mul_pos two_pos hsin_t2) hcos_α2
  have hc1 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at h
  have hs1 : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hc2 : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at h
  have hs2 : Real.sin (α / 2) ^ 2 = 1 - Real.cos (α / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hR_sq : R ^ 2 = (1 - Real.cos t) * (1 + Real.cos α) := by
    dsimp only [R]
    nlinarith [hc1, hs1, hc2]
  have hnorm_zx : ‖zx‖ = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [hzx]
    have h2 := Real.sin_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at h2
  have hζ_sq : ‖ζ‖ ^ 2 = (1 + Real.cos t) * (1 - Real.cos α) := by
    have hnorm_ζ : ‖ζ‖ ^ 2 = ((Real.cos (t / 2) / Real.cos (α / 2)) * ‖zx‖) ^ 2 := by
      dsimp only [ζ]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hcos_t2 hcos_α2.le)]
    rw [hnorm_ζ, hnorm_zx]
    have hcancel : (Real.cos (t / 2) / Real.cos (α / 2) *
        (2 * Real.sin (α / 2) * Real.cos (α / 2))) =
        2 * Real.cos (t / 2) * Real.sin (α / 2) := by
      field_simp [hcos_α2.ne']
    rw [hcancel]
    nlinarith [hc1, hc2, hs2]
  refine ⟨hR_sq, hζ_sq, ?_⟩
  rw [norm_sub_sq_real]
  have hcm_R : circleMap 0 R θ = R • (unitCirclePt θ : ℂ) := by
    simp [unitCirclePt, circleMap, Complex.real_smul]
  have hcm_norm : ‖circleMap 0 R θ‖ = R := by
    simp [norm_circleMap_zero, abs_of_pos hR_pos]
  have hinner_cm : 2 * ⟪circleMap 0 R θ, ζ⟫ =
      2 * Real.sin t * ⟪zx, (unitCirclePt θ : ℂ)⟫ := by
    rw [hcm_R]
    dsimp only [ζ]
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (unitCirclePt θ : ℂ) zx]
    have hsin_t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have h2 := Real.sin_two_mul (t / 2)
      rwa [show 2 * (t / 2) = t by ring] at h2
    rw [hsin_t]
    dsimp only [R]
    field_simp [hcos_α2.ne']
  rw [hcm_norm, hinner_cm, hR_sq, hζ_sq]
  ring

private lemma circleIntegrable_log_norm_sub_const (ζ : ℂ) (R : ℝ) :
    CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - ζ‖) 0 R :=
  (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm

/-- Evaluation of `-(Real.log R + Real.posLog (R⁻¹ * ‖ζ‖))` from `R ^ 2 = (1 - u) * (1 + v)` and
`‖ζ‖ ^ 2 = (1 + u) * (1 - v)` for `R > 0`, `u ∈ (-1, 1)`, and `v ∈ (-1, 1]`. -/
private lemma neg_log_add_posLog_eq_zonalLogKernel {R ρ v u : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (_hu1 : -1 < u) (hu2 : u < 1) (hv1 : -1 < v)
    (hR_sq : R ^ 2 = (1 - u) * (1 + v)) (hρ_sq : ρ ^ 2 = (1 + u) * (1 - v)) :
    -(Real.log R + Real.posLog (R⁻¹ * ρ)) = zonalLogKernel v u := by
  have hdiff : R ^ 2 - ρ ^ 2 = 2 * (v - u) := by linarith [hR_sq, hρ_sq]
  rcases le_or_gt u v with huv | hvu
  · have hρ_le_R : ρ ≤ R := by nlinarith [hdiff, hR, hρ]
    have hposLog_zero : Real.posLog (R⁻¹ * ρ) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hR.le) hρ)]
      exact (inv_mul_le_one₀ hR).mpr hρ_le_R
    have hlogR : Real.log R = (1 / 2) * Real.log ((1 + v) * (1 - u)) := by
      have h1 : Real.log (R ^ 2) = 2 * Real.log R := by rw [Real.log_pow]; norm_num
      rw [hR_sq, mul_comm] at h1
      linarith
    rw [hposLog_zero, add_zero, hlogR,
      zonalLogKernel_eq_neg_half_log_mul
        (by rw [max_eq_left huv]; linarith) (by rw [min_eq_right huv]; linarith),
      max_eq_left huv, min_eq_right huv]
    ring
  · have hR_lt_ρ : R < ρ := by
      by_contra! hle
      have hle_sq : ρ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hρ hR.le).mpr hle
      linarith [hdiff, hle_sq, hvu]
    have hρ_pos : 0 < ρ := lt_trans hR hR_lt_ρ
    have hgt1 : 1 ≤ |R⁻¹ * ρ| := by
      rw [abs_of_nonneg (by positivity)]
      exact (one_le_inv_mul₀ hR).mpr hR_lt_ρ.le
    rw [Real.posLog_eq_log hgt1, Real.log_mul (inv_ne_zero hR.ne') hρ_pos.ne', Real.log_inv]
    have hlogρ : Real.log ρ = (1 / 2) * Real.log ((1 + u) * (1 - v)) := by
      have h1 : Real.log (ρ ^ 2) = 2 * Real.log ρ := by rw [Real.log_pow]; norm_num
      rw [hρ_sq] at h1
      linarith
    have hv_lt1 : v < 1 := lt_trans hvu hu2
    rw [show Real.log R + (-Real.log R + Real.log ρ) = Real.log ρ by ring, hlogρ,
      zonalLogKernel_eq_neg_half_log_mul
        (by rw [max_eq_right hvu.le]; linarith) (by rw [min_eq_left hvu.le]; linarith),
      max_eq_right hvu.le, min_eq_left hvu.le]
    ring

/-- Orthogonal decomposition of `x ∈ S²` perpendicular to `a ∈ S²`. -/
private def orthProjSphere (x a : S2) : (ℝ ∙ (a : E3))ᗮ :=
  ⟨(x : E3) - ⟪(x : E3), (a : E3)⟫ • (a : E3),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| by
      rw [inner_sub_right, real_inner_comm (x : E3) (a : E3), real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, one_pow, mul_one, sub_self]⟩

private lemma norm_orthProjSphere_sq (x a : S2) :
    ‖orthProjSphere x a‖ ^ 2 = 1 - ⟪(x : E3), (a : E3)⟫ ^ 2 := by
  change ‖(x : E3) - ⟪(x : E3), (a : E3)⟫ • (a : E3)‖ ^ 2 = 1 - ⟪(x : E3), (a : E3)⟫ ^ 2
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow, real_inner_smul_right,
    norm_smul, norm_eq_of_mem_sphere a, mul_one, Real.norm_eq_abs, sq_abs]
  set v : ℝ := ⟪(x : E3), (a : E3)⟫
  change 1 - 2 * (v * v) + v ^ 2 = 1 - v ^ 2
  ring

private lemma norm_sub_polarSphere_sq_eq (x a : S2) (t : ℝ)
    (Φ : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (a : E3))ᗮ) (z : sphere (0 : ℂ) 1) :
    ‖(x : E3) - (Metric.polarSphere a (sphereMapOfEquiv Φ z, t) : E3)‖ ^ 2 =
      2 - 2 * ⟪(x : E3), (a : E3)⟫ * Real.cos t -
        2 * Real.sin t * ⟪Φ.symm (orthProjSphere x a), (z : ℂ)⟫ := by
  set v : ℝ := ⟪(x : E3), (a : E3)⟫
  let wx := orthProjSphere x a
  have hdecomp : (x : E3) = v • (a : E3) + (wx : E3) := by simp [wx, orthProjSphere, v]
  have horth_wx_a : ⟪(wx : E3), (a : E3)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp wx.2
  have horth_a_fs : ⟪(a : E3), ((sphereMapOfEquiv Φ z : (ℝ ∙ (a : E3))ᗮ) : E3)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (sphereMapOfEquiv Φ z).1.2
  have hinner_W :
      ⟪(wx : E3), ((sphereMapOfEquiv Φ z : (ℝ ∙ (a : E3))ᗮ) : E3)⟫ = ⟪Φ.symm wx, (z : ℂ)⟫ := by
    have hsub : ⟪(wx : E3), ((sphereMapOfEquiv Φ z : (ℝ ∙ (a : E3))ᗮ) : E3)⟫ =
        ⟪wx, (sphereMapOfEquiv Φ z : (ℝ ∙ (a : E3))ᗮ)⟫ := rfl
    rw [hsub, coe_sphereMapOfEquiv, ← Φ.inner_map_map (Φ.symm wx) (z : ℂ), Φ.apply_symm_apply]
  rw [InnerProductGeometry.norm_sub_sq_eq_two_mul_one_sub_inner
    (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere _)]
  rw [Metric.coe_polarSphere, hdecomp, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere a, one_pow, horth_a_fs, horth_wx_a, hinner_W]
  ring

private lemma intervalIntegral_equatorial_neg_one
    (x a : S2) {t : ℝ} (Φ : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (a : E3))ᗮ)
    (hcos_u_gt_neg1 : -1 < Real.cos t) (hv_eq : -1 = ⟪(x : E3), (a : E3)⟫) :
    IntervalIntegrable
      (fun θ ↦ logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)))
      volume 0 (2 * Real.pi) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)) =
      2 * Real.pi * zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) := by
  set v : ℝ := ⟪(x : E3), (a : E3)⟫
  have hwx_zero : orthProjSphere x a = 0 := by
    apply norm_eq_zero.mp
    have hns := norm_orthProjSphere_sq x a
    nlinarith [hns, hv_eq, norm_nonneg (orthProjSphere x a)]
  have hconst_θ (θ : ℝ) :
      logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)) =
        zonalLogKernel v (Real.cos t) := by
    unfold logChordKernel
    have hsq := norm_sub_polarSphere_sq_eq x a t Φ (unitCirclePt θ)
    rw [hwx_zero, map_zero, inner_zero_left, mul_zero, sub_zero] at hsq
    change _ = 2 - 2 * v * Real.cos t at hsq
    rw [← hv_eq] at hsq
    have hpos : 0 < 2 * (1 + Real.cos t) := by linarith
    have hnorm :
        ‖(x : E3) - (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t) : E3)‖ =
          Real.sqrt (2 * (1 + Real.cos t)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      congr 1; ring
    rw [hnorm, one_div, Real.log_inv, Real.log_sqrt hpos.le,
      zonalLogKernel, ← hv_eq, max_eq_right hcos_u_gt_neg1.le, min_eq_left hcos_u_gt_neg1.le,
      show (1 : ℝ) - -1 = 2 by norm_num, Real.log_mul two_ne_zero (by linarith)]
    ring
  simp_rw [hconst_θ]
  refine ⟨intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma intervalIntegral_equatorial_gt_neg_one
    (x a : S2) {t : ℝ} (Φ : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (a : E3))ᗮ)
    (hsin_t2 : 0 < Real.sin (t / 2)) (hcos_t2 : 0 < Real.cos (t / 2))
    (hcos_u_gt_neg1 : -1 < Real.cos t) (hcos_u_lt1 : Real.cos t < 1)
    (hv_le1 : ⟪(x : E3), (a : E3)⟫ ≤ 1) (hv_gt : -1 < ⟪(x : E3), (a : E3)⟫) :
    IntervalIntegrable
      (fun θ ↦ logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)))
      volume 0 (2 * Real.pi) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)) =
      2 * Real.pi * zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) := by
  set v : ℝ := ⟪(x : E3), (a : E3)⟫
  set α : ℝ := Real.arccos v
  have hα0 : 0 ≤ α := Real.arccos_nonneg v
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi v
  have hcos_α : Real.cos α = v := Real.cos_arccos hv_gt.le hv_le1
  have hsin_α : Real.sin α = ‖orthProjSphere x a‖ := by
    rw [show α = Real.arccos v from rfl, Real.sin_arccos, ← norm_orthProjSphere_sq x a,
      Real.sqrt_sq (norm_nonneg _)]
  have hα_lt_pi : α < Real.pi := by
    refine lt_of_le_of_ne hαpi fun h_eq ↦ ?_
    have hc : Real.cos α = -1 := by rw [h_eq, Real.cos_pi]
    linarith [hcos_α]
  have hcos_α2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  let R : ℝ := 2 * Real.sin (t / 2) * Real.cos (α / 2)
  have hR_pos : 0 < R := mul_pos (mul_pos two_pos hsin_t2) hcos_α2
  let ζ : ℂ := (Real.cos (t / 2) / Real.cos (α / 2)) • Φ.symm (orthProjSphere x a)
  have hzx_norm : ‖Φ.symm (orthProjSphere x a)‖ = Real.sin α := by
    rw [LinearIsometryEquiv.norm_map, hsin_α]
  obtain ⟨hR_sq, hζ_sq, -⟩ := halfAngle_circleMap_chord_sq hsin_t2 hcos_t2.le hcos_α2 hzx_norm 0
  have hpt (θ : ℝ) :
      logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)) =
        -Real.log ‖circleMap 0 R θ - ζ‖ := by
    unfold logChordKernel
    have h3 := (halfAngle_circleMap_chord_sq hsin_t2 hcos_t2.le hcos_α2 hzx_norm θ).2.2
    rw [hcos_α] at h3
    have hnorm_eq :
        ‖(x : E3) - (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t) : E3)‖ =
          ‖circleMap 0 R θ - ζ‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((norm_sub_polarSphere_sq_eq x a t Φ (unitCirclePt θ)).trans h3.symm)
    rw [hnorm_eq, one_div, Real.log_inv]
  simp_rw [hpt]
  refine ⟨(circleIntegrable_log_norm_sub_const ζ R).neg, ?_⟩
  rw [intervalIntegral.integral_neg]
  have hca := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
    (a := ζ) (c := 0) hR_pos.ne'
  rw [Real.circleAverage_def, smul_eq_mul, zero_sub, norm_neg] at hca
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hint_val : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 R θ - ζ‖ =
      2 * Real.pi * (Real.log R + Real.posLog (R⁻¹ * ‖ζ‖)) := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 R θ - ζ‖
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 R θ - ζ‖) := by
          field_simp [h2pi]
      _ = 2 * Real.pi * (Real.log R + Real.posLog (R⁻¹ * ‖ζ‖)) := by rw [hca]
  rw [hcos_α] at hR_sq hζ_sq
  rw [hint_val, ← mul_neg,
    neg_log_add_posLog_eq_zonalLogKernel hR_pos (norm_nonneg ζ) hcos_u_gt_neg1 hcos_u_lt1
      hv_gt hR_sq hζ_sq]

private lemma intervalIntegral_equatorial_pullback
    (x a : S2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi)
    (Φ : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (a : E3))ᗮ) :
    IntervalIntegrable
      (fun θ ↦ logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)))
      volume 0 (2 * Real.pi) ∧
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        logChordKernel x (Metric.polarSphere a (sphereMapOfEquiv Φ (unitCirclePt θ), t)) =
      2 * Real.pi * zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) := by
  have hv_mem : ⟪(x : E3), (a : E3)⟫ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]
    simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere a] using
      abs_real_inner_le_norm (x : E3) (a : E3)
  have ht2_pos : 0 < t / 2 := by linarith [ht.1]
  have ht2_lt : t / 2 < Real.pi / 2 := by linarith [ht.2]
  have hsin_t2 : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi ht2_pos (by linarith [Real.pi_pos])
  have hcos_t2 : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht2_lt⟩
  have hcos_u_lt1 : Real.cos t < 1 := by
    have hc := Real.cos_two_mul (t / 2)
    have hs := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hc
    linarith [sq_pos_of_pos hsin_t2]
  have hcos_u_gt_neg1 : -1 < Real.cos t := by
    have hc := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hc
    linarith [sq_pos_of_pos hcos_t2]
  rcases eq_or_lt_of_le hv_mem.1 with hv_eq | hv_gt
  · exact intervalIntegral_equatorial_neg_one x a Φ hcos_u_gt_neg1 hv_eq
  · exact intervalIntegral_equatorial_gt_neg_one x a Φ hsin_t2 hcos_t2 hcos_u_gt_neg1 hcos_u_lt1
      hv_mem.2 hv_gt

private lemma integrable_and_integral_toSphere_of_complex_equiv
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) (Φ : ℂ ≃ₗᵢ[ℝ] W)
    {gW : sphere (0 : W) 1 → ℝ} (hgW_meas : Measurable gW)
    (hII : IntervalIntegrable (fun θ ↦ gW (sphereMapOfEquiv Φ (unitCirclePt θ)))
      volume 0 (2 * Real.pi)) :
    Integrable gW (volume : Measure W).toSphere ∧
      ∫ θ : sphere (0 : W) 1, gW θ ∂(volume : Measure W).toSphere =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), gW (sphereMapOfEquiv Φ (unitCirclePt θ)) := by
  have hfs_meas : Measurable (sphereMapOfEquiv Φ) := measurable_sphereMapOfEquiv Φ
  have hmap_W : ((volume : Measure ℂ).toSphere).map (sphereMapOfEquiv Φ) =
      (volume : Measure W).toSphere := map_toSphere_linearIsometryEquiv hW Φ
  obtain ⟨hint_C, heq_C⟩ := integrable_and_integral_toSphere_complex (hgW_meas.comp hfs_meas) hII
  refine ⟨by rw [← hmap_W]; exact (integrable_map_measure hgW_meas.aestronglyMeasurable
    hfs_meas.aemeasurable).mpr hint_C, ?_⟩
  rw [← hmap_W, integral_map hfs_meas.aemeasurable hgW_meas.aestronglyMeasurable]
  exact heq_C

/-- Helper evaluating the equatorial integral once an isometric equivalence `Φ : ℂ ≃ₗᵢ[ℝ] W` is
given. -/
private lemma integrable_and_integral_equatorial_of_equiv
    (x a : S2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi)
    (hW_dim : Module.finrank ℝ (ℝ ∙ (a : E3))ᗮ = 2)
    (Φ : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (a : E3))ᗮ) :
    Integrable (fun θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1 ↦
        logChordKernel x (Metric.polarSphere a (θ, t)))
      (volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere ∧
    ∫ θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1,
        logChordKernel x (Metric.polarSphere a (θ, t))
      ∂(volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere =
      2 * Real.pi * zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) := by
  let gW : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1 → ℝ :=
    fun θ ↦ logChordKernel x (Metric.polarSphere a (θ, t))
  have hpol_t_cont :
      Continuous (fun θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1 ↦ Metric.polarSphere a (θ, t)) :=
    (Metric.continuous_polarSphere a).comp (continuous_id.prodMk continuous_const)
  have hgW_meas : Measurable gW :=
    Real.measurable_log.comp (measurable_const.div
      ((continuous_const.sub (continuous_subtype_val.comp hpol_t_cont)).norm.measurable))
  obtain ⟨hII, hval⟩ := intervalIntegral_equatorial_pullback x a ht Φ
  obtain ⟨hint_W, heq_W⟩ := integrable_and_integral_toSphere_of_complex_equiv hW_dim Φ hgW_meas hII
  exact ⟨hint_W, heq_W.trans hval⟩

/-- For every `x, a ∈ S²` and `t ∈ (0, π)`, `θ ↦ logChordKernel x (polarSphere a (θ, t))` is
integrable over the equatorial sphere `sphere (0 : (ℝ ∙ a)ᗮ) 1` and integrates to
`2 * π * zonalLogKernel ⟪x, a⟫ (cos t)`. -/
private lemma integrable_and_integral_equatorial_logChordKernel
    (x a : S2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    Integrable (fun θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1 ↦
        logChordKernel x (Metric.polarSphere a (θ, t)))
      (volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere ∧
    ∫ θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1,
        logChordKernel x (Metric.polarSphere a (θ, t))
      ∂(volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere =
      2 * Real.pi * zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) := by
  have ha_ne : (a : E3) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero a
  have hW_dim : Module.finrank ℝ (ℝ ∙ (a : E3))ᗮ = 2 := by
    have h := (ℝ ∙ (a : E3)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton ha_ne, finrank_E3] at h
    omega
  exact integrable_and_integral_equatorial_of_equiv x a ht hW_dim
    (complexEquivOfBasis ((stdOrthonormalBasis ℝ (ℝ ∙ (a : E3))ᗮ).reindex
      (Fintype.equivOfCardEq (by simp [hW_dim]))))

/-! ### 4. Full Azimuthal Zonal Integration Theorem on `S²` -/

private lemma toSphere_E3_univ : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  have huniv : μHE[Module.finrank ℝ E3 - 1] (Metric.sphere (0 : E3) 1) =
      (volume : Measure E3).toSphere univ := by
    rw [Measure.toSphere_apply_univ, ← TauCeti.euclideanHausdorffMeasure_sphere_zero_one]
  rw [finrank_E3] at huniv
  norm_num only [Nat.reduceSub] at huniv
  rw [← huniv]
  simpa using Metric.euclideanHausdorffMeasure_sphere_fin_three (0 : E3) zero_le_one

/-- **Azimuthal Zonal Kernel Formula on `S²`**: for every `x, a ∈ S²` and every bounded Borel
measurable function `ψ : ℝ → ℝ`,
`∫ y, logChordKernel x y * ψ ⟪y, a⟫ dσ̃(y) = (1 / 2) * ∫ u in -1..1, zonalLogKernel ⟪x, a⟫ u * ψ u`,
and the 1D integrand is interval integrable on `-1..1`. -/
theorem integrable_and_integral_logChordKernel_zonal (x a : S2) {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |ψ u| ≤ M) :
    IntervalIntegrable (fun u ↦ zonalLogKernel ⟪(x : E3), (a : E3)⟫ u * ψ u) volume (-1) 1 ∧
      ∫ y : S2, logChordKernel x y * ψ ⟪(y : E3), (a : E3)⟫ ∂uniformSphereProb =
        (1 / 2) * ∫ u in (-1 : ℝ)..1, zonalLogKernel ⟪(x : E3), (a : E3)⟫ u * ψ u := by
  rcases hψ_bdd with ⟨M, _, hM⟩
  let f : S2 → ℝ := fun y ↦ logChordKernel x y * ψ ⟪(y : E3), (a : E3)⟫
  have hf_meas : Measurable f :=
    (measurable_logChordKernel.comp (measurable_const.prodMk measurable_id)).mul
      (hψ_meas.comp ((continuous_subtype_val.inner continuous_const).measurable))
  have hf_int_prob : Integrable f uniformSphereProb := by
    refine ((integrable_logChordKernel x).norm.mul_const M).mono' hf_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun y ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hprob_eq : uniformSphereProb =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure E3).toSphere := by
    rw [uniformSphereProb, TauCeti.Probability.uniformSphereMeasure_def, toSphere_E3_univ]
  have htoSph_eq : (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • uniformSphereProb := by
    rw [hprob_eq, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hf_int_toSph : Integrable f (volume : Measure E3).toSphere := by
    rw [htoSph_eq]
    exact hf_int_prob.smul_measure ENNReal.ofReal_ne_top
  have hmp := Metric.measurePreserving_polarSphere two_le_finrank_E3 a
  have hprod_int : Integrable (fun p ↦ f (Metric.polarSphere a p)) (Metric.polarMeasure a) :=
    hmp.integrable_comp_of_integrable hf_int_toSph
  -- Swap the polar product integral so the equatorial `θ` integral is inner and `t ∈ (0, π)` is outer.
  let νt : Measure ℝ :=
    (volume.restrict (Ioo (0 : ℝ) Real.pi)).withDensity fun t ↦ ENNReal.ofReal (Real.sin t)
  have hpolar_eq : Metric.polarMeasure a =
      (volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere.prod νt := by
    rw [Metric.polarMeasure_def, finrank_E3]
    norm_num only [Nat.reduceSub, pow_one]
    rfl
  rw [hpolar_eq] at hprod_int
  have hprod_uncurry : Integrable
      (Function.uncurry fun θ t ↦ f (Metric.polarSphere a (θ, t)))
      ((volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere.prod νt) := hprod_int
  have hswap := integral_integral_swap hprod_uncurry
  have hpol := Metric.integral_toSphere_eq_integral_polar two_le_finrank_E3 a hf_int_toSph
  rw [finrank_E3] at hpol
  norm_num only [Nat.reduceSub, pow_one] at hpol
  have hpol_swap : ∫ y : S2, f y ∂(volume : Measure E3).toSphere =
      ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t * (2 * Real.pi *
          (zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) * ψ (Real.cos t))) := by
    have h1 : ∫ y : S2, f y ∂(volume : Measure E3).toSphere =
        ∫ p, f (Metric.polarSphere a p)
          ∂((volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere.prod νt) := by
      rw [← hpolar_eq, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf_int_toSph.aestronglyMeasurable)]
    rw [h1, integral_prod _ hprod_int, hswap]
    dsimp only [νt]
    rw [integral_withDensity_eq_integral_toReal_smul
      (Real.continuous_sin.measurable.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [ENNReal.toReal_ofReal (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le, smul_eq_mul]
    congr 1
    have hinner_t : (fun θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1 ↦ f (Metric.polarSphere a (θ, t))) =
        fun θ ↦ logChordKernel x (Metric.polarSphere a (θ, t)) * ψ (Real.cos t) := by
      ext θ
      dsimp only [f]
      rw [Metric.inner_polarSphere_self]
    rw [hinner_t, integral_mul_const,
      (integrable_and_integral_equatorial_logChordKernel x a ht).2, mul_assoc]
  -- Change variables `u = cos t` on `t ∈ Ioo 0 π` (`cos '' Ioo 0 π = Ioo (-1) 1`).
  have hcos_img : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, htpi⟩, rfl⟩
      have hlo : -1 < Real.cos t := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨ht0.le, htpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ htpi
      have hhi : Real.cos t < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, htpi.le⟩ ht0
      exact ⟨hlo, hhi⟩
    · intro ⟨hu1, hu2⟩
      refine ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu2, ?_⟩, Real.cos_arccos hu1.le hu2.le⟩
      refine lt_of_le_of_ne (Real.arccos_le_pi u) fun h ↦ hu1.ne ?_
      rw [← Real.cos_arccos hu1.le hu2.le, h, Real.cos_pi]
  have hcos_inj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    (Real.strictAntiOn_cos.mono Ioo_subset_Icc_self).injOn
  have hcos_deriv : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt Real.cos (-Real.sin t) (Ioo (0 : ℝ) Real.pi) t :=
    fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt
  -- Integrability of `t ↦ sin t * |zonalLogKernel v (cos t) * ψ (cos t)|` on `Ioo 0 π`:
  have ht_int : IntegrableOn
      (fun t ↦ |-Real.sin t| • (zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) * ψ (Real.cos t)))
      (Ioo (0 : ℝ) Real.pi) volume := by
    have hright : Integrable
        (fun t ↦ ∫ θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1, f (Metric.polarSphere a (θ, t))
          ∂(volume : Measure (ℝ ∙ (a : E3))ᗮ).toSphere) νt := hprod_int.integral_prod_right
    dsimp only [νt] at hright
    rw [integrable_withDensity_iff (Real.continuous_sin.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hright
    have hmul_int : Integrable
        (fun t ↦ |-Real.sin t| •
          (zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) * ψ (Real.cos t)))
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      refine (hright.const_mul (2 * Real.pi)⁻¹).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
      dsimp only
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      rw [ENNReal.toReal_ofReal hsin_pos.le, abs_neg, abs_of_pos hsin_pos, smul_eq_mul]
      have hinner_t : (fun θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1 ↦ f (Metric.polarSphere a (θ, t))) =
          fun θ ↦ logChordKernel x (Metric.polarSphere a (θ, t)) * ψ (Real.cos t) := by
        ext θ; dsimp only [f]; rw [Metric.inner_polarSphere_self]
      rw [hinner_t, integral_mul_const,
        (integrable_and_integral_equatorial_logChordKernel x a ht).2]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    exact hmul_int
  have hu_int_Ioo : IntegrableOn
      (fun u ↦ zonalLogKernel ⟪(x : E3), (a : E3)⟫ u * ψ u) (Ioo (-1 : ℝ) 1) volume := by
    rw [← hcos_img]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hcos_deriv
      hcos_inj _).mpr ht_int
  have hu_II : IntervalIntegrable
      (fun u ↦ zonalLogKernel ⟪(x : E3), (a : E3)⟫ u * ψ u) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hu_int_Ioo
  refine ⟨hu_II, ?_⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hcos_deriv hcos_inj
    (fun u ↦ zonalLogKernel ⟪(x : E3), (a : E3)⟫ u * ψ u)
  rw [hcos_img] at hjac
  have hprob_int : ∫ y : S2, f y ∂uniformSphereProb =
      (4 * Real.pi)⁻¹ * ∫ y : S2, f y ∂(volume : Measure E3).toSphere := by
    rw [hprob_eq, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hprob_int, hpol_swap]
  have hpull : ∫ t in Ioo (0 : ℝ) Real.pi,
      Real.sin t * (2 * Real.pi *
        (zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) * ψ (Real.cos t))) =
      (2 * Real.pi) * ∫ t in Ioo (0 : ℝ) Real.pi,
        |-Real.sin t| • (zonalLogKernel ⟪(x : E3), (a : E3)⟫ (Real.cos t) * ψ (Real.cos t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [abs_neg, abs_of_pos hsin_pos, smul_eq_mul]
    ring
  rw [hpull, ← hjac, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

theorem integral_logChordKernel_zonal (x a : S2) {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |ψ u| ≤ M) :
    ∫ y : S2, logChordKernel x y * ψ ⟪(y : E3), (a : E3)⟫ ∂uniformSphereProb =
      (1 / 2) * ∫ u in (-1 : ℝ)..1, zonalLogKernel ⟪(x : E3), (a : E3)⟫ u * ψ u :=
  (integrable_and_integral_logChordKernel_zonal x a hψ_meas hψ_bdd).2

/-! ### 5. Small-Cap Smoothing Inequalities (Off-Diagonal and Diagonal) -/

/-- The closed spherical cap `C_a(η) = {x ∈ S² | 1 - 2η ≤ ⟪x, a⟫}` of normalized surface area `η`
around `a ∈ S²`. -/
def smallCap (a : S2) (η : ℝ) : Set S2 :=
  Metric.closedSphericalCap (a : E3) (1 - 2 * η)

theorem measurableSet_smallCap (a : S2) (η : ℝ) : MeasurableSet (smallCap a η) :=
  (Metric.isClosed_closedSphericalCap (a : E3) (1 - 2 * η)).measurableSet

theorem uniformSphereProb_smallCap (a : S2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (uniformSphereProb (smallCap a η)).toReal = η := by
  have ht : 1 - 2 * η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [smallCap, PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_fin3 a ht]
  ring

theorem norm_sub_le_two_mul_sqrt_of_mem_smallCap {a x : S2} {η : ℝ} (hη : 0 ≤ η)
    (hx : x ∈ smallCap a η) :
    ‖(x : E3) - (a : E3)‖ ≤ 2 * Real.sqrt η := by
  have hinner : 1 - 2 * η ≤ ⟪(x : E3), (a : E3)⟫ := Metric.mem_closedSphericalCap.mp hx
  have hsq : ‖(x : E3) - (a : E3)‖ ^ 2 ≤ (2 * Real.sqrt η) ^ 2 := by
    rw [InnerProductGeometry.norm_sub_sq_eq_two_mul_one_sub_inner
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere a), mul_pow, Real.sq_sqrt hη]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Pointwise upper bound on `zonalLogKernel v u` for `u ∈ [1 - 2η, 1)` and `v ∈ [-1, 1)` when
`0 < η ≤ 1 / 4`. -/
private lemma zonalLogKernel_le_of_mem_smallCap_height {η v u : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hv : v ∈ Ico (-1 : ℝ) 1) (hu : u ∈ Ico (1 - 2 * η) 1) :
    zonalLogKernel v u ≤ -(1 / 2) * Real.log (2 * (1 - v)) + η := by
  have h1mv : 0 < 1 - v := sub_pos.mpr hv.2
  have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
  have hmax_pos : 0 < 1 + max v u := by
    have : 1 - 2 * η ≤ max v u := le_trans hu.1 (le_max_right v u)
    linarith
  have hmin_pos : 0 < 1 - min v u := by
    rcases le_total v u with hvu | huv
    · rwa [min_eq_left hvu]
    · rwa [min_eq_right huv]
  have hprod_ge : 2 * (1 - v) * (1 - η) ≤ (1 + max v u) * (1 - min v u) := by
    rcases le_total v u with hvu | huv
    · rw [max_eq_right hvu, min_eq_left hvu]
      nlinarith [hu.1, h1mv]
    · rw [max_eq_left huv, min_eq_right huv]
      have hv_ge : 1 - 2 * η ≤ v := le_trans hu.1 huv
      nlinarith [hv_ge, h1mv, h1mu, huv]
  have h1mη_pos : 0 < 1 - η := by linarith
  have hlog_ge : Real.log (2 * (1 - v)) + Real.log (1 - η) ≤
      Real.log ((1 + max v u) * (1 - min v u)) := by
    rw [← Real.log_mul (by positivity) h1mη_pos.ne']
    exact Real.log_le_log (by positivity) hprod_ge
  have hlog_η : -(1 / 2) * Real.log (1 - η) ≤ η := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mη_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 - η)⁻¹ ≤ 1 + 2 * η :=
      (inv_le_iff_one_le_mul₀ h1mη_pos).mpr (by nlinarith)
    linarith
  rw [zonalLogKernel_eq_neg_half_log_mul hmax_pos hmin_pos]
  linarith

/-- One-variable small-cap averaging upper bound: for `0 < η ≤ 1 / 4` and `x ≠ b`,
`∫ y, logChordKernel x y * (smallCap b η).indicator (fun _ ↦ η⁻¹) y dσ̃(y) ≤ logChordKernel x b + η`. -/
private lemma single_smallCap_logChordKernel_le {a b : S2} {η : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hab : a ≠ b) :
    ∫ y : S2, logChordKernel a y * (smallCap b η).indicator (fun _ ↦ η⁻¹) y
        ∂uniformSphereProb ≤
      logChordKernel a b + η := by
  let ψ : ℝ → ℝ := (Ici (1 - 2 * η)).indicator fun _ ↦ η⁻¹
  have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Ici
  have hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |ψ u| ≤ M :=
    ⟨η⁻¹, by positivity, fun u ↦ by
      dsimp only [ψ]
      by_cases hu : u ∈ Ici (1 - 2 * η)
      · rw [indicator_of_mem hu, abs_of_pos (inv_pos.mpr hη0)]
      · rw [indicator_of_notMem hu, abs_zero]; positivity⟩
  have hind_eq (y : S2) :
      (smallCap b η).indicator (fun _ ↦ η⁻¹) y = ψ ⟪(y : E3), (b : E3)⟫ := by
    by_cases hy : 1 - 2 * η ≤ ⟪(y : E3), (b : E3)⟫
    · simp [smallCap, Metric.mem_closedSphericalCap, ψ, hy]
    · simp [smallCap, Metric.mem_closedSphericalCap, ψ, hy]
  simp_rw [hind_eq]
  obtain ⟨hII, hzonal⟩ := integrable_and_integral_logChordKernel_zonal a b hψ_meas hψ_bdd
  rw [hzonal]
  set v : ℝ := ⟪(a : E3), (b : E3)⟫
  have hv_lt1 : v < 1 := InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one
    (fun h ↦ hab (Subtype.ext h)) (norm_eq_of_mem_sphere a) (norm_eq_of_mem_sphere b)
  have hv_ge : -1 ≤ v := by
    have hcs := abs_real_inner_le_norm (a : E3) (b : E3)
    rw [norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b, mul_one] at hcs
    exact (abs_le.mp hcs).1
  let Cval : ℝ := -(1 / 2) * Real.log (2 * (1 - v)) + η
  have hconst_eq : Cval = logChordKernel a b + η := by
    dsimp only [Cval]
    rw [logChordKernel_eq_neg_half_log_of_ne hab]
  rw [← hconst_eq]
  have hg_II : IntervalIntegrable (fun u ↦ Cval * ψ u) volume (-1) 1 := by
    have hg_meas : Measurable fun u ↦ Cval * ψ u := measurable_const.mul hψ_meas
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr ?_
    refine IntegrableOn.of_bound measure_Ioo_lt_top hg_meas.aestronglyMeasurable
      (|Cval| * η⁻¹) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [ψ]
    by_cases hu : u ∈ Ici (1 - 2 * η)
    · rw [indicator_of_mem hu, abs_of_pos (inv_pos.mpr hη0)]
    · rw [indicator_of_notMem hu, abs_zero, mul_zero]; positivity
  have hmono : ∫ u in (-1 : ℝ)..1, zonalLogKernel v u * ψ u ≤
      ∫ u in (-1 : ℝ)..1, Cval * ψ u := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hII)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hg_II)
      measurableSet_Ioo fun u hu ↦ ?_
    by_cases hcap : 1 - 2 * η ≤ u
    · have hψ_val : ψ u = η⁻¹ := indicator_of_mem hcap _
      rw [hψ_val]
      exact mul_le_mul_of_nonneg_right
        (zonalLogKernel_le_of_mem_smallCap_height hη0 hη4 ⟨hv_ge, hv_lt1⟩ ⟨hcap, hu.2⟩)
        (inv_nonneg.mpr hη0.le)
    · have hψ_val : ψ u = 0 := indicator_of_notMem hcap _
      simp [hψ_val]
  have hrhs_eval : (1 / 2) * ∫ u in (-1 : ℝ)..1, Cval * ψ u = Cval := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_indicator measurableSet_Ici]
    have hinter : Ioc (-1 : ℝ) 1 ∩ Ici (1 - 2 * η) = Icc (1 - 2 * η) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
    rw [hinter, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    field_simp [hη0.ne']
    ring
  linarith

/-- **Off-diagonal cap-averaging inequality**: for `0 < η ≤ 1 / 4` and any `a ≠ b ∈ S²` (even if
`smallCap a η` and `smallCap b η` overlap),
`∬ logChordKernel x y * 1_{C_a(η)}(x)/η * 1_{C_b(η)}(y)/η dσ̃(y) dσ̃(x) ≤ logChordKernel a b + 2η`. -/
theorem offDiag_smallCap_logChordKernel_le {a b : S2} {η : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hab : a ≠ b) :
    logEnergyForm ((smallCap a η).indicator fun _ ↦ η⁻¹)
      ((smallCap b η).indicator fun _ ↦ η⁻¹) ≤ logChordKernel a b + 2 * η := by
  let fa : S2 → ℝ := (smallCap a η).indicator fun _ ↦ η⁻¹
  let fb : S2 → ℝ := (smallCap b η).indicator fun _ ↦ η⁻¹
  have hfa_bm : IsBoundedMeasurable fa :=
    IsBoundedMeasurable.indicator_const (measurableSet_smallCap a η) η⁻¹
  have hfb_bm : IsBoundedMeasurable fb :=
    IsBoundedMeasurable.indicator_const (measurableSet_smallCap b η) η⁻¹
  have hprod_int := integrable_prod_logChordKernel_mul hfa_bm hfb_bm
  have hfa_nonneg (x : S2) : 0 ≤ fa x := by
    by_cases hx : x ∈ smallCap a η <;> simp [fa, hx, inv_nonneg.mpr hη0.le]
  have hfa_int_one : ∫ x : S2, fa x ∂uniformSphereProb = 1 := by
    dsimp only [fa]
    rw [integral_indicator (measurableSet_smallCap a η), setIntegral_const, Measure.real,
      uniformSphereProb_smallCap a hη0.le (by linarith), smul_eq_mul, mul_inv_cancel₀ hη0.ne']
  have : NullSingletonClass uniformSphereProb :=
    TauCeti.Probability.nullSingletonClass_uniformSphereMeasure two_le_finrank_E3
  have hae_ne_b : ∀ᵐ x : S2 ∂uniformSphereProb, x ≠ b := by
    rw [ae_iff]
    have hset : {x : S2 | ¬ x ≠ b} = {b} := by ext x; simp
    rw [hset, measure_singleton]
  have hstep1 : ∀ᵐ x : S2 ∂uniformSphereProb,
      ∫ y : S2, logChordKernel x y * fa x * fb y ∂uniformSphereProb ≤
        (logChordKernel b x + η) * fa x := by
    filter_upwards [hae_ne_b] with x hxb
    have hpull : (fun y : S2 ↦ logChordKernel x y * fa x * fb y) =
        fun y ↦ fa x * (logChordKernel x y * fb y) := by ext y; ring
    rw [hpull, integral_const_mul]
    have hle := single_smallCap_logChordKernel_le hη0 hη4 hxb
    calc fa x * ∫ y : S2, logChordKernel x y * fb y ∂uniformSphereProb
        ≤ fa x * (logChordKernel x b + η) := mul_le_mul_of_nonneg_left hle (hfa_nonneg x)
      _ = (logChordKernel b x + η) * fa x := by rw [logChordKernel_symm x b, mul_comm]
  have h1_int : Integrable (fun x : S2 ↦ logChordKernel b x * fa x) uniformSphereProb := by
    refine ((integrable_logChordKernel b).norm.mul_const η⁻¹).mono'
      ((integrable_logChordKernel b).aestronglyMeasurable.mul hfa_bm.1.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hfa_le : |fa x| ≤ η⁻¹ := by
      dsimp only [fa]
      by_cases hx : x ∈ smallCap a η
      · rw [indicator_of_mem hx, abs_of_pos (inv_pos.mpr hη0)]
      · rw [indicator_of_notMem hx, abs_zero]; positivity
    exact mul_le_mul_of_nonneg_left hfa_le (abs_nonneg _)
  have hrhs_int : Integrable (fun x : S2 ↦ (logChordKernel b x + η) * fa x) uniformSphereProb := by
    have hrew : (fun x : S2 ↦ (logChordKernel b x + η) * fa x) =
        fun x ↦ logChordKernel b x * fa x + η * fa x := by ext x; ring
    rw [hrew]
    exact h1_int.add (hfa_bm.integrable.const_mul η)
  unfold logEnergyForm
  calc ∫ x : S2, ∫ y : S2, logChordKernel x y * fa x * fb y ∂uniformSphereProb ∂uniformSphereProb
      ≤ ∫ x : S2, (logChordKernel b x + η) * fa x ∂uniformSphereProb :=
        integral_mono_ae hprod_int.integral_prod_left hrhs_int hstep1
    _ = (∫ x : S2, logChordKernel b x * fa x ∂uniformSphereProb) +
          η * ∫ x : S2, fa x ∂uniformSphereProb := by
        simp_rw [add_mul]
        rw [integral_add h1_int (hfa_bm.integrable.const_mul η), integral_const_mul]
    _ ≤ (logChordKernel b a + η) + η * 1 := by
        rw [hfa_int_one]
        linarith [single_smallCap_logChordKernel_le hη0 hη4 hab.symm]
    _ = logChordKernel a b + 2 * η := by rw [logChordKernel_symm]; ring

/-- **Diagonal cap self-energy inequality**: for `0 < η ≤ 1 / 4` and any `a ∈ S²`,
`logEnergyForm (1_{C_a(η)} / η) (1_{C_a(η)} / η) ≤ (1 / 2) * (1 - log (2 * η))`. -/
theorem diag_smallCap_logChordKernel_le (a : S2) {η : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    logEnergyForm ((smallCap a η).indicator fun _ ↦ η⁻¹)
      ((smallCap a η).indicator fun _ ↦ η⁻¹) ≤ (1 / 2) * (1 - Real.log (2 * η)) := by
  let fa : S2 → ℝ := (smallCap a η).indicator fun _ ↦ η⁻¹
  let ψ : ℝ → ℝ := (Ici (1 - 2 * η)).indicator fun _ ↦ η⁻¹
  have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Ici
  have hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |ψ u| ≤ M :=
    ⟨η⁻¹, by positivity, fun u ↦ by
      dsimp only [ψ]
      by_cases hu : u ∈ Ici (1 - 2 * η)
      · rw [indicator_of_mem hu, abs_of_pos (inv_pos.mpr hη0)]
      · rw [indicator_of_notMem hu, abs_zero]; positivity⟩
  have hind_eq (y : S2) : fa y = ψ ⟪(y : E3), (a : E3)⟫ := by
    by_cases hy : 1 - 2 * η ≤ ⟪(y : E3), (a : E3)⟫ <;>
      simp [fa, smallCap, Metric.mem_closedSphericalCap, ψ, hy]
  -- Evaluate `∫_{1 - 2η}^1 (-log (1 - u)) du = 2η * (1 - log (2η))`.
  have h1d_log_int : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (1 - 2 * η) 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_log'
      (a := 0) (b := 2 * η)).comp_sub_left 1).symm
  have h1d_eval : ∫ u in (1 - 2 * η)..1, (-Real.log (1 - u)) =
      2 * η * (1 - Real.log (2 * η)) := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left Real.log 1, sub_self,
      show (1 : ℝ) - (1 - 2 * η) = 2 * η by ring, integral_log]
    simp only [Real.log_zero]
    ring
  -- Pointwise separation bound for `v, u ∈ Ioo (1 - 2η) 1`:
  -- `zonalLogKernel v u ≤ -(1 / 4) * log (1 - v) - (1 / 4) * log (1 - u)`.
  have hsep {v u : ℝ} (hv : v ∈ Ioo (1 - 2 * η) 1) (hu : u ∈ Ioo (1 - 2 * η) 1) :
      zonalLogKernel v u ≤ -(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u) := by
    have hmax_ge1 : 1 ≤ 1 + max v u := by
      have : 1 - 2 * η ≤ max v u := le_trans hv.1.le (le_max_left v u)
      linarith
    have hlog_max : 0 ≤ Real.log (1 + max v u) := Real.log_nonneg hmax_ge1
    have h1mv : 0 < 1 - v := sub_pos.mpr hv.2
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hmin_pos : 0 < 1 - min v u := by
      rcases le_total v u with hvu | huv
      · rwa [min_eq_left hvu]
      · rwa [min_eq_right huv]
    have hsq_ge : (1 - v) * (1 - u) ≤ (1 - min v u) ^ 2 := by
      rcases le_total v u with hvu | huv
      · rw [min_eq_left hvu]; nlinarith
      · rw [min_eq_right huv]; nlinarith
    have hlog_min : Real.log (1 - v) + Real.log (1 - u) ≤ 2 * Real.log (1 - min v u) := by
      rw [← Real.log_mul h1mv.ne' h1mu.ne']
      have hpow : 2 * Real.log (1 - min v u) = Real.log ((1 - min v u) ^ 2) := by
        rw [Real.log_pow]; norm_num
      rw [hpow]
      exact Real.log_le_log (mul_pos h1mv h1mu) hsq_ge
    unfold zonalLogKernel
    linarith
  -- Bound the inner `y`-integral for every `x` with `⟪x, a⟫ ∈ Ioo (1 - 2η) 1`.
  have hinner_bound {x : S2} (hx : ⟪(x : E3), (a : E3)⟫ ∈ Ioo (1 - 2 * η) 1) :
      ∫ y : S2, logChordKernel x y * fa y ∂uniformSphereProb ≤
        -(1 / 4) * Real.log (1 - ⟪(x : E3), (a : E3)⟫) +
          (1 / 4) * (1 - Real.log (2 * η)) := by
    simp_rw [hind_eq]
    obtain ⟨hII, hzonal⟩ := integrable_and_integral_logChordKernel_zonal x a hψ_meas hψ_bdd
    rw [hzonal]
    set v : ℝ := ⟪(x : E3), (a : E3)⟫
    let rhs1d : ℝ → ℝ := fun u ↦ (-(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u)) * ψ u
    -- Convert `-1..1` against `ψ` to `(1 - 2η)..1` * `η⁻¹`.
    have hrestr_lhs : ∫ u in (-1 : ℝ)..1, zonalLogKernel v u * ψ u =
        η⁻¹ * ∫ u in (1 - 2 * η)..1, zonalLogKernel v u := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by linarith : 1 - 2 * η ≤ 1)]
      have heq_ind : (fun u ↦ zonalLogKernel v u * ψ u) =
          (Ici (1 - 2 * η)).indicator (fun u ↦ η⁻¹ * zonalLogKernel v u) := by
        ext u
        by_cases hu : u ∈ Ici (1 - 2 * η)
        · dsimp only [ψ]; rw [indicator_of_mem hu, indicator_of_mem hu, mul_comm]
        · dsimp only [ψ]; rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
      rw [heq_ind, setIntegral_indicator measurableSet_Ici]
      have hinter : Ioc (-1 : ℝ) 1 ∩ Ici (1 - 2 * η) = Icc (1 - 2 * η) 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc]
    have hz_Ioo_int : IntegrableOn (zonalLogKernel v) (Ioo (1 - 2 * η) 1) volume := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hII
      have hsub : Ioo (1 - 2 * η) 1 ⊆ Ioo (-1 : ℝ) 1 :=
        fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
      have h2 : Integrable (fun u ↦ η * (zonalLogKernel v u * ψ u))
          (volume.restrict (Ioo (1 - 2 * η) 1)) := (h1.mono_set hsub).const_mul η
      refine h2.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
      have hcap : u ∈ Ici (1 - 2 * η) := hu.1.le
      dsimp only [ψ]
      rw [indicator_of_mem hcap]
      field_simp [hη0.ne']
    have hrhs_Ioo_int : IntegrableOn
        (fun u ↦ -(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u))
        (Ioo (1 - 2 * η) 1) volume := by
      have hII_rhs : IntervalIntegrable
          (fun u ↦ -(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u))
          volume (1 - 2 * η) 1 :=
        intervalIntegrable_const.sub (h1d_log_int.const_mul (1 / 4))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hII_rhs
    have h1d_mono : ∫ u in (1 - 2 * η)..1, zonalLogKernel v u ≤
        ∫ u in (1 - 2 * η)..1, (-(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u)) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on hz_Ioo_int hrhs_Ioo_int measurableSet_Ioo fun u hu ↦ hsep hx hu
    have hrhs_eval : ∫ u in (1 - 2 * η)..1,
        (-(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u)) =
        2 * η * (-(1 / 4) * Real.log (1 - v)) +
          (1 / 4) * (2 * η * (1 - Real.log (2 * η))) := by
      have hII_term2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 4) * (-Real.log (1 - u)))
          volume (1 - 2 * η) 1 := h1d_log_int.neg.const_mul (1 / 4)
      have hsub_eq : (fun u : ℝ ↦ -(1 / 4) * Real.log (1 - v) - (1 / 4) * Real.log (1 - u)) =
          fun u ↦ -(1 / 4) * Real.log (1 - v) + (1 / 4) * (-Real.log (1 - u)) := by
        ext u; ring
      rw [hsub_eq, intervalIntegral.integral_add intervalIntegrable_const hII_term2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1d_eval,
        smul_eq_mul, show (1 : ℝ) - (1 - 2 * η) = 2 * η by ring]
    rw [hrestr_lhs]
    have hmul_le := mul_le_mul_of_nonneg_left (h1d_mono.trans_eq hrhs_eval)
      (by positivity : (0 : ℝ) ≤ (1 / 2) * η⁻¹)
    calc (1 / 2) * (η⁻¹ * ∫ u in (1 - 2 * η)..1, zonalLogKernel v u)
        = ((1 / 2) * η⁻¹) * ∫ u in (1 - 2 * η)..1, zonalLogKernel v u := by ring
      _ ≤ ((1 / 2) * η⁻¹) * (2 * η * (-(1 / 4) * Real.log (1 - v)) +
            (1 / 4) * (2 * η * (1 - Real.log (2 * η)))) := hmul_le
      _ = -(1 / 4) * Real.log (1 - v) + (1 / 4) * (1 - Real.log (2 * η)) := by
          field_simp [hη0.ne']
  -- Now integrate over `x ∈ S²` against `fa x`, noting that the boundary `{⟪x, a⟫ = 1 - 2η}` and
  -- `{x = a}` (`⟪x, a⟫ = 1`) both have `uniformSphereProb` measure `0`!
  have hfa_bm : IsBoundedMeasurable fa :=
    IsBoundedMeasurable.indicator_const (measurableSet_smallCap a η) η⁻¹
  have hprod_int := integrable_prod_logChordKernel_mul hfa_bm hfa_bm
  have : NullSingletonClass uniformSphereProb :=
    TauCeti.Probability.nullSingletonClass_uniformSphereMeasure two_le_finrank_E3
  have ha_ne : (a : E3) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero a
  have hslice_null : uniformSphereProb {x : S2 | ⟪(x : E3), (a : E3)⟫ = 1 - 2 * η} = 0 := by
    have heq : {x : S2 | ⟪(x : E3), (a : E3)⟫ = 1 - 2 * η} =
        {x : S2 | ⟪(a : E3), (x : E3)⟫ = 1 - 2 * η} := by
      ext x; simp [real_inner_comm]
    rw [heq]
    exact PaperLib.Metric.uniformSphereMeasure_inner_eq_const two_le_finrank_E3 ha_ne (1 - 2 * η)
  have htop_null : uniformSphereProb {a} = 0 := measure_singleton a
  have hae_x : ∀ᵐ x : S2 ∂uniformSphereProb,
      ⟪(x : E3), (a : E3)⟫ ≠ 1 - 2 * η ∧ x ≠ a := by
    refine Eventually.and ?_ ?_
    · rw [ae_iff]; simpa using hslice_null
    · rw [ae_iff]; have hs : {x : S2 | ¬ x ≠ a} = {a} := by ext x; simp
      rw [hs]; exact htop_null
  -- Note `-log (1 - ⟪x, a⟫) = 2 * logChordKernel a x + log 2` for `x ≠ a`!
  let maj : S2 → ℝ := fun x ↦
    ((1 / 2) * logChordKernel a x + (1 / 4) * Real.log 2 +
      (1 / 4) * (1 - Real.log (2 * η))) * fa x
  have hmaj_int : Integrable maj uniformSphereProb := by
    have h1 : Integrable (fun x : S2 ↦ logChordKernel a x * fa x) uniformSphereProb := by
      refine ((integrable_logChordKernel a).norm.mul_const η⁻¹).mono'
        ((integrable_logChordKernel a).aestronglyMeasurable.mul hfa_bm.1.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hfa_le : |fa x| ≤ η⁻¹ := by
        dsimp only [fa]
        by_cases hx : x ∈ smallCap a η
        · rw [indicator_of_mem hx, abs_of_pos (inv_pos.mpr hη0)]
        · rw [indicator_of_notMem hx, abs_zero]; positivity
      exact mul_le_mul_of_nonneg_left hfa_le (abs_nonneg _)
    have hrew : maj = fun x ↦ (1 / 2) * (logChordKernel a x * fa x) +
        ((1 / 4) * Real.log 2 + (1 / 4) * (1 - Real.log (2 * η))) * fa x := by
      ext x; dsimp only [maj]; ring
    rw [hrew]
    exact (h1.const_mul (1 / 2)).add
      (hfa_bm.integrable.const_mul ((1 / 4) * Real.log 2 + (1 / 4) * (1 - Real.log (2 * η))))
  have hstep_x : ∀ᵐ x : S2 ∂uniformSphereProb,
      (∫ y : S2, logChordKernel x y * fa x * fa y ∂uniformSphereProb) ≤ maj x := by
    filter_upwards [hae_x] with x ⟨hx_ne_thr, hx_ne_a⟩
    by_cases hx_cap : x ∈ smallCap a η
    · have hfa_val : fa x = η⁻¹ := indicator_of_mem hx_cap _
      have hv_lt1 : ⟪(x : E3), (a : E3)⟫ < 1 :=
        InnerProductGeometry.inner_lt_one_of_ne_of_norm_eq_one
          (fun h ↦ hx_ne_a (Subtype.ext h)) (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere a)
      have hv_gt : 1 - 2 * η < ⟪(x : E3), (a : E3)⟫ :=
        lt_of_le_of_ne (Metric.mem_closedSphericalCap.mp hx_cap) hx_ne_thr.symm
      have hpull : (fun y : S2 ↦ logChordKernel x y * fa x * fa y) =
          fun y ↦ fa x * (logChordKernel x y * fa y) := by ext y; ring
      rw [hpull, integral_const_mul]
      have hib := hinner_bound ⟨hv_gt, hv_lt1⟩
      have hker_ax : -(1 / 4) * Real.log (1 - ⟪(x : E3), (a : E3)⟫) =
          (1 / 2) * logChordKernel a x + (1 / 4) * Real.log 2 := by
        have hk := logChordKernel_eq_neg_half_log_of_ne hx_ne_a.symm
        rw [real_inner_comm (x : E3) (a : E3),
          Real.log_mul two_ne_zero (sub_pos.mpr hv_lt1).ne'] at hk
        linarith
      rw [hker_ax] at hib
      dsimp only [maj]
      rw [hfa_val]
      linarith [mul_le_mul_of_nonneg_left hib (inv_nonneg.mpr hη0.le)]
    · have hfa_val : fa x = 0 := indicator_of_notMem hx_cap _
      simp [maj, hfa_val]
  -- Evaluate `∫ x, maj x dσ̃(x)`:
  have hfa_int_one : ∫ x : S2, fa x ∂uniformSphereProb = 1 := by
    dsimp only [fa]
    rw [integral_indicator (measurableSet_smallCap a η), setIntegral_const, Measure.real,
      uniformSphereProb_smallCap a hη0.le (by linarith), smul_eq_mul, mul_inv_cancel₀ hη0.ne']
  have hker_fa_eval : ∫ x : S2, logChordKernel a x * fa x ∂uniformSphereProb =
      -(1 / 2) * Real.log 2 + (1 / 2) * (1 - Real.log (2 * η)) := by
    simp_rw [hind_eq]
    rw [integral_logChordKernel_zonal a a hψ_meas hψ_bdd]
    have hnorm_a : ⟪(a : E3), (a : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, one_pow]
    rw [hnorm_a]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have heq_ind : (fun u : ℝ ↦ zonalLogKernel 1 u * ψ u) =
        (Ici (1 - 2 * η)).indicator (fun u ↦ η⁻¹ * zonalLogKernel 1 u) := by
      ext u
      by_cases hu : u ∈ Ici (1 - 2 * η)
      · dsimp only [ψ]; rw [indicator_of_mem hu, indicator_of_mem hu, mul_comm]
      · dsimp only [ψ]; rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
    rw [heq_ind, setIntegral_indicator measurableSet_Ici]
    have hinter : Ioc (-1 : ℝ) 1 ∩ Ici (1 - 2 * η) = Icc (1 - 2 * η) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
    rw [hinter, integral_Icc_eq_integral_Ioo]
    have hcongr : EqOn (fun u : ℝ ↦ η⁻¹ * zonalLogKernel 1 u)
        (fun u : ℝ ↦ η⁻¹ * (-(1 / 2) * Real.log 2 + (1 / 2) * (-Real.log (1 - u))))
        (Ioo (1 - 2 * η) 1) := by
      intro u hu
      dsimp only
      unfold zonalLogKernel
      rw [max_eq_left hu.2.le, min_eq_right hu.2.le, show (1 : ℝ) + 1 = 2 by norm_num]
      ring
    have hII_term2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2) * (-Real.log (1 - u)))
        volume (1 - 2 * η) 1 := h1d_log_int.neg.const_mul (1 / 2)
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : 1 - 2 * η ≤ 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hII_term2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1d_eval,
      smul_eq_mul, show (1 : ℝ) - (1 - 2 * η) = 2 * η by ring]
    field_simp [hη0.ne']
  have hmaj_eval : ∫ x : S2, maj x ∂uniformSphereProb = (1 / 2) * (1 - Real.log (2 * η)) := by
    have h1 : Integrable (fun x : S2 ↦ logChordKernel a x * fa x) uniformSphereProb := by
      refine ((integrable_logChordKernel a).norm.mul_const η⁻¹).mono'
        ((integrable_logChordKernel a).aestronglyMeasurable.mul hfa_bm.1.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hfa_le : |fa x| ≤ η⁻¹ := by
        dsimp only [fa]
        by_cases hx : x ∈ smallCap a η
        · rw [indicator_of_mem hx, abs_of_pos (inv_pos.mpr hη0)]
        · rw [indicator_of_notMem hx, abs_zero]; positivity
      exact mul_le_mul_of_nonneg_left hfa_le (abs_nonneg _)
    have hrew : maj = fun x ↦ (1 / 2) * (logChordKernel a x * fa x) +
        ((1 / 4) * Real.log 2 + (1 / 4) * (1 - Real.log (2 * η))) * fa x := by
      ext x; dsimp only [maj]; ring
    rw [hrew, integral_add (h1.const_mul (1 / 2))
        (hfa_bm.integrable.const_mul ((1 / 4) * Real.log 2 + (1 / 4) * (1 - Real.log (2 * η)))),
      integral_const_mul, integral_const_mul, hker_fa_eval, hfa_int_one]
    ring
  unfold logEnergyForm
  exact (integral_mono_ae hprod_int.integral_prod_left hmaj_int hstep_x).trans_eq hmaj_eval

/-! ### 6. Smoothed Empirical Zero-Mean Density and `O((log n) / n)` Energy Bound -/

/-- Centered small-cap bump `1_{C_a(η)} / η - 1` around `a ∈ S²`. -/
def centeredCapBump (a : S2) (η : ℝ) (x : S2) : ℝ :=
  (smallCap a η).indicator (fun _ ↦ η⁻¹) x - 1

theorem isBoundedMeasurable_centeredCapBump (a : S2) (η : ℝ) :
    IsBoundedMeasurable (centeredCapBump a η) :=
  (IsBoundedMeasurable.indicator_const (measurableSet_smallCap a η) η⁻¹).sub
    (IsBoundedMeasurable.const 1)

theorem integral_centeredCapBump_eq_zero (a : S2) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ x : S2, centeredCapBump a η x ∂uniformSphereProb = 0 := by
  unfold centeredCapBump
  rw [integral_sub
    (IsBoundedMeasurable.indicator_const (measurableSet_smallCap a η) η⁻¹).integrable
    (integrable_const 1),
    integral_indicator (measurableSet_smallCap a η), setIntegral_const, Measure.real,
    uniformSphereProb_smallCap a hη0.le hη1, smul_eq_mul, mul_inv_cancel₀ hη0.ne',
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]

/-- Exact relationship between `logEnergyForm (centeredCapBump a η) (centeredCapBump b η)` and
`logEnergyForm (1_{C_a(η)} / η) (1_{C_b(η)} / η) - (1 / 2 - log 2)`. -/
private lemma logEnergyForm_centeredCapBump_eq (a b : S2) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    logEnergyForm (centeredCapBump a η) (centeredCapBump b η) =
      logEnergyForm ((smallCap a η).indicator fun _ ↦ η⁻¹)
        ((smallCap b η).indicator fun _ ↦ η⁻¹) - (1 / 2 - Real.log 2) := by
  let fa : S2 → ℝ := (smallCap a η).indicator fun _ ↦ η⁻¹
  let fb : S2 → ℝ := (smallCap b η).indicator fun _ ↦ η⁻¹
  let c1 : S2 → ℝ := fun _ ↦ (-1 : ℝ)
  have hfa : IsBoundedMeasurable fa :=
    IsBoundedMeasurable.indicator_const (measurableSet_smallCap a η) η⁻¹
  have hfb : IsBoundedMeasurable fb :=
    IsBoundedMeasurable.indicator_const (measurableSet_smallCap b η) η⁻¹
  have hc1 : IsBoundedMeasurable c1 := IsBoundedMeasurable.const (-1)
  have hca_eq : centeredCapBump a η = fun x ↦ fa x + c1 x := by
    ext x; simp [centeredCapBump, fa, c1, sub_eq_add_neg]
  have hcb_eq : centeredCapBump b η = fun x ↦ fb x + c1 x := by
    ext x; simp [centeredCapBump, fb, c1, sub_eq_add_neg]
  have hfa_one : ∫ x : S2, fa x ∂uniformSphereProb = 1 := by
    dsimp only [fa]
    rw [integral_indicator (measurableSet_smallCap a η), setIntegral_const, Measure.real,
      uniformSphereProb_smallCap a hη0.le hη1, smul_eq_mul, mul_inv_cancel₀ hη0.ne']
  have hfb_one : ∫ x : S2, fb x ∂uniformSphereProb = 1 := by
    dsimp only [fb]
    rw [integral_indicator (measurableSet_smallCap b η), setIntegral_const, Measure.real,
      uniformSphereProb_smallCap b hη0.le hη1, smul_eq_mul, mul_inv_cancel₀ hη0.ne']
  have hright_c1 {g : S2 → ℝ} (hg : IsBoundedMeasurable g) :
      logEnergyForm g c1 = -(1 / 2 - Real.log 2) * ∫ x : S2, g x ∂uniformSphereProb := by
    unfold logEnergyForm
    have hinner (x : S2) :
        ∫ y : S2, logChordKernel x y * g x * c1 y ∂uniformSphereProb =
          (-(1 / 2 - Real.log 2)) * g x := by
      have hp : (fun y : S2 ↦ logChordKernel x y * g x * c1 y) =
          fun y ↦ (-g x) * logChordKernel x y := by ext y; simp [c1]; ring
      rw [hp, integral_const_mul, integral_logChordKernel x]
      ring
    simp_rw [hinner]
    exact integral_const_mul _ _
  rw [hca_eq, hcb_eq,
    logEnergyForm_add_left hfa hc1 (hfb.add hc1),
    logEnergyForm_add_right hfa hfb hc1,
    logEnergyForm_add_right hc1 hfb hc1,
    hright_c1 hfa, hright_c1 hc1, logEnergyForm_symm hc1 hfb, hright_c1 hfb,
    hfa_one, hfb_one]
  have hc1_int : ∫ _x : S2, c1 _x ∂uniformSphereProb = -1 := by
    simp [c1, Measure.real]
  rw [hc1_int]
  ring

/-- The cap-smoothed empirical zero-mean density
`h_η(x) = (1 / n) * ∑_{i : Fin n} (1_{C_{w_i}(η)}(x) / η - 1)`. -/
def smoothedEmpiricalDensity {n : ℕ} (w : Fin n → S2) (η : ℝ) (x : S2) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, centeredCapBump (w i) η x

theorem isBoundedMeasurable_smoothedEmpiricalDensity {n : ℕ} (w : Fin n → S2) (η : ℝ) :
    IsBoundedMeasurable (smoothedEmpiricalDensity w η) :=
  (IsBoundedMeasurable.finset_sum Finset.univ fun i _ ↦
    isBoundedMeasurable_centeredCapBump (w i) η).smul (n : ℝ)⁻¹

theorem integral_smoothedEmpiricalDensity_eq_zero {n : ℕ} (w : Fin n → S2) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ x : S2, smoothedEmpiricalDensity w η x ∂uniformSphereProb = 0 := by
  unfold smoothedEmpiricalDensity
  rw [integral_const_mul,
    integral_finset_sum_fn Finset.univ fun i _ ↦
      (isBoundedMeasurable_centeredCapBump (w i) η).integrable]
  simp [integral_centeredCapBump_eq_zero _ hη0 hη1]

/-- Finite-sum bilinearity expansion of `logEnergyForm`. -/
private lemma logEnergyForm_finset_sum_self {ι : Type*} (s : Finset ι) {f : ι → S2 → ℝ}
    (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    logEnergyForm (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ j ∈ s, f j x) =
      ∑ i ∈ s, ∑ j ∈ s, logEnergyForm (f i) (f j) := by
  classical
  have hleft : ∀ (t : Finset ι) (ht : ∀ i ∈ t, IsBoundedMeasurable (f i))
      {h : S2 → ℝ} (hh : IsBoundedMeasurable h),
      logEnergyForm (fun x ↦ ∑ i ∈ t, f i x) h = ∑ i ∈ t, logEnergyForm (f i) h := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ h hh
      simp only [Finset.sum_empty]
      simpa using logEnergyForm_smul_left 0 (IsBoundedMeasurable.const 1) hh
    | insert a t ha ih =>
      intro ht h hh
      simp_rw [Finset.sum_insert ha]
      rw [logEnergyForm_add_left (ht a (Finset.mem_insert_self a t))
        (IsBoundedMeasurable.finset_sum t fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)) hh,
        ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)) hh]
  rw [hleft s hf (IsBoundedMeasurable.finset_sum s hf)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [logEnergyForm_symm (hf i hi) (IsBoundedMeasurable.finset_sum s hf),
    hleft s hf (hf i hi)]
  exact Finset.sum_congr rfl fun j hj ↦ logEnergyForm_symm (hf j hj) (hf i hi)

/-- **Smoothed Fekete Empirical Energy Bound**: for `n ≥ 2`, every Fekete configuration
`w : Fin n → S²` (`IsMaxDistProdTuple w`) at cap scale `η = 1 / (16 * n)` satisfies
`logEnergyForm h_η h_η ≤ 4 * log (n + 2) / n`. -/
theorem logEnergyForm_smoothedEmpiricalDensity_le {n : ℕ} (hn : 2 ≤ n) {w : Fin n → S2}
    (hw : IsMaxDistProdTuple w) :
    let η : ℝ := 1 / (16 * (n : ℝ))
    logEnergyForm (smoothedEmpiricalDensity w η) (smoothedEmpiricalDensity w η) ≤
      4 * Real.log ((n : ℝ) + 2) / (n : ℝ) := by
  intro η
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le4 : η ≤ 1 / 4 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hη_le1 : η ≤ 1 := hη_le4.trans (by norm_num)
  have hw_inj : Function.Injective w := hw.injective
  let φ : Fin n → S2 → ℝ := fun i ↦ centeredCapBump (w i) η
  have hφ_bm (i : Fin n) : IsBoundedMeasurable (φ i) :=
    isBoundedMeasurable_centeredCapBump (w i) η
  have hsum_bm : IsBoundedMeasurable (fun x ↦ ∑ i : Fin n, φ i x) :=
    IsBoundedMeasurable.finset_sum Finset.univ fun i _ ↦ hφ_bm i
  unfold smoothedEmpiricalDensity
  rw [logEnergyForm_smul_left (n : ℝ)⁻¹ hsum_bm (hsum_bm.smul (n : ℝ)⁻¹),
    logEnergyForm_smul_right (n : ℝ)⁻¹ hsum_bm hsum_bm,
    logEnergyForm_finset_sum_self Finset.univ fun i _ ↦ hφ_bm i]
  -- Split `∑ i, ∑ j, B(φ i, φ j)` into diagonal `∑ i, B(φ i, φ i)` + off-diagonal `∑ p ∈ offDiag, B(φ p.1, φ p.2)`.
  have hsplit_sum : ∑ i : Fin n, ∑ j : Fin n, logEnergyForm (φ i) (φ j) =
      (∑ i : Fin n, logEnergyForm (φ i) (φ i)) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, logEnergyForm (φ p.1) (φ p.2) := by
    have hrow (i : Fin n) : ∑ j : Fin n, logEnergyForm (φ i) (φ j) =
        logEnergyForm (φ i) (φ i) +
          ∑ j ∈ Finset.univ.erase i, logEnergyForm (φ i) (φ j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ logEnergyForm (φ i) (φ j))
        (Finset.mem_univ i)).symm
    simp_rw [hrow, Finset.sum_add_distrib]
    congr 1
    rw [show (Finset.univ : Finset (Fin n)).offDiag =
        (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2 by
          ext p; simp [Finset.mem_offDiag],
      Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  -- Bound the diagonal sum:
  have hdiag_le : ∑ i : Fin n, logEnergyForm (φ i) (φ i) ≤
      (n : ℝ) * (Real.log 2 - (1 / 2) * Real.log (2 * η)) := by
    have hterm (i : Fin n) : logEnergyForm (φ i) (φ i) ≤
        Real.log 2 - (1 / 2) * Real.log (2 * η) := by
      dsimp only [φ]
      rw [logEnergyForm_centeredCapBump_eq (w i) (w i) hη_pos hη_le1]
      linarith [diag_smallCap_logChordKernel_le (w i) hη_pos hη_le4]
    calc ∑ i : Fin n, logEnergyForm (φ i) (φ i)
        ≤ ∑ _i : Fin n, (Real.log 2 - (1 / 2) * Real.log (2 * η)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * (Real.log 2 - (1 / 2) * Real.log (2 * η)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Bound the off-diagonal sum using `hw.sphericalLogEnergy_le`!
  have hoff_le : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, logEnergyForm (φ p.1) (φ p.2) ≤
      (n : ℝ) * ((n : ℝ) - 1) * (2 * η) := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        logEnergyForm (φ p.1) (φ p.2) ≤
          logChordKernel (w p.1) (w p.2) + 2 * η - (1 / 2 - Real.log 2) := by
      intro p hp
      simp only [Finset.mem_offDiag] at hp
      dsimp only [φ]
      rw [logEnergyForm_centeredCapBump_eq (w p.1) (w p.2) hη_pos hη_le1]
      linarith [offDiag_smallCap_logChordKernel_le hη_pos hη_le4
        (fun h ↦ hp.2.2 (hw_inj h))]
    have hcard_off : ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have hsub : (n * n - n : ℕ) = n * (n - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hsub, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, logEnergyForm (φ p.1) (φ p.2)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (logChordKernel (w p.1) (w p.2) + (2 * η - (1 / 2 - Real.log 2))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          linarith [hterm p hp]
      _ = InnerProductGeometry.sphericalLogEnergy (fun i ↦ (w i : E3)) +
            ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) *
              (2 * η - (1 / 2 - Real.log 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rfl
      _ ≤ (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - Real.log 2) +
            ((n : ℝ) * ((n : ℝ) - 1)) * (2 * η - (1 / 2 - Real.log 2)) := by
          rw [hcard_off]
          linarith [hw.sphericalLogEnergy_le]
      _ = (n : ℝ) * ((n : ℝ) - 1) * (2 * η) := by ring
  -- Combine and simplify at `η = 1 / (16 * n)`:
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog_2η : -Real.log (2 * η) = 3 * Real.log 2 + Real.log (n : ℝ) := by
    have h2η : 2 * η = ((2 : ℝ) ^ 3 * (n : ℝ))⁻¹ := by
      dsimp only [η]; field_simp [hn_pos.ne']; ring
    rw [h2η, Real.log_inv, Real.log_mul (by positivity) hn_pos.ne', Real.log_pow]
    push_cast; ring
  have hlog2_le_np2 : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogn_le_np2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log hn_pos (by linarith)
  have htotal : ∑ i : Fin n, ∑ j : Fin n, logEnergyForm (φ i) (φ j) ≤
      4 * (n : ℝ) * Real.log ((n : ℝ) + 2) := by
    have h2η_val : (n : ℝ) * ((n : ℝ) - 1) * (2 * η) ≤ (n : ℝ) * (1 / 8) := by
      have h1 : 2 * η = 1 / (8 * (n : ℝ)) := by dsimp only [η]; ring
      rw [h1]
      have h2 : (n : ℝ) * ((n : ℝ) - 1) * (1 / (8 * (n : ℝ))) = ((n : ℝ) - 1) / 8 := by
        field_simp [hn_pos.ne']
      rw [h2]
      linarith
    rw [hsplit_sum]
    calc (∑ i : Fin n, logEnergyForm (φ i) (φ i)) +
            ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, logEnergyForm (φ p.1) (φ p.2)
        ≤ (n : ℝ) * (Real.log 2 + (1 / 2) * (-Real.log (2 * η))) + (n : ℝ) * (1 / 8) := by
          linarith [hdiag_le, hoff_le, h2η_val]
      _ = (n : ℝ) * ((5 / 2) * Real.log 2 + (1 / 2) * Real.log (n : ℝ) + 1 / 8) := by
          rw [hlog_2η]; ring
      _ ≤ (n : ℝ) * (4 * Real.log ((n : ℝ) + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
          linarith [hlog2_ge, hlog2_le_np2, hlogn_le_np2]
      _ = 4 * (n : ℝ) * Real.log ((n : ℝ) + 2) := by ring
  calc (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, logEnergyForm (φ i) (φ j))
      ≤ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (4 * (n : ℝ) * Real.log ((n : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hn_pos.le))
          (inv_nonneg.mpr hn_pos.le)
    _ = 4 * Real.log ((n : ℝ) + 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']

end JSP000824
