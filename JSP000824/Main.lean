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

public import JSP000824.ZonalKernel
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Geometry.Sphere.CapMeasure
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Quantitative Spherical Cap Discrepancy and Solution of Erdős Problem #991 (`JSP-000824`)

This module completes the formal resolution of Erdős Problem #991 (`JSP-000824`), originally solved
qualitatively and quantitatively with bound `O(n^{3/4})` by Johann S. Brauchart (`[Br08]`) and
strengthened to `O(n^{2/3})` by Thomas Wolff (unpublished) and Jordi Marzo & Albert Mas (`[MaMa21]`):

1. **1D Sturm–Liouville inversion of `zonalLogKernel`**: for any `C²` profile `Φ : ℝ → ℝ`,
   setting `q(u) = -2 * ((1 - u²) * Φ''(u) - 2 * u * Φ'(u))` and `g(y) = q ⟪y, z⟫` yields a
   zero-mean test density on `S²` satisfying
   `∫ y, logChordKernel x y * g y dσ̃(y) = Φ ⟪x, z⟫ - ∫ w, Φ ⟪w, z⟫ dσ̃(w)` for all `⟪x, z⟫ ∈ (-1, 1)`
   and `logEnergyForm g g = ∫ u in -1..1, (1 - u²) * (Φ'(u))²`.
2. **Quintic `C²` ramp `quinticRamp` and cap sandwiching**: shifting and scaling
   `H₅(s) = 10s³ - 15s⁴ + 6s⁵` (`s ∈ [0, 1]`, clamped to `0` and `1` outside) produces upper and
   lower `C²` cap majorants/minorants of transition width `L > 0` with `logEnergyForm g g ≤ 4 / L`.
3. **Explicit quantitative discrepancy bounds and `=o[atTop]` equidistribution**: balancing at
   `L = (log(n + 2) / n)^{1/3}` with the `O((log n) / n)` smoothed empirical energy bound from
   `JSP000824.ZonalKernel` and Cauchy–Schwarz from `JSP000824.PositiveDefinite` proves, for every
   `n : ℕ`, every Fekete maximizer `A ⊆ S²` (`IsMaxDistProdFinset n A`), and every closed or open
   spherical cap `C ⊆ S²` (`IsSphericalCap C`):
   `||A ∩ C| - α_C * n| ≤ 6 * n^{2/3} * (log(n + 2))^{1/3} ≤ 12 * n^{3/4}`,
   whence `max_C ||A ∩ C| - α_C * n| = o(n)` as `n → ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

namespace JSP000824

/-! ### 1. 1D Zonal Integration on `S²` and Cap-Measure Lipschitz Difference -/

private lemma betaMeasure_one_one_eq_restrict_Ioo :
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

/-- For any `z ∈ S²` and any bounded Borel measurable `f : ℝ → ℝ`,
`∫ x : S², f ⟪x, z⟫ dσ̃(x) = (1 / 2) * ∫ u in -1..1, f u`. -/
theorem integral_zonal_height (z : S2) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |f u| ≤ M) :
    ∫ x : S2, f ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb =
      (1 / 2) * ∫ u in (-1 : ℝ)..1, f u := by
  have hmap : Measure.map (fun x : S2 ↦ ⟪(x : E3), (z : E3)⟫) uniformSphereProb =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun s : ℝ ↦ -1 + 2 * s) := by
    have hcomm : (fun x : S2 ↦ ⟪(x : E3), (z : E3)⟫) = fun x : S2 ↦ ⟪(z : E3), (x : E3)⟫ := by
      ext x; exact real_inner_comm (z : E3) (x : E3)
    rw [hcomm]
    have h1 := TauCeti.Probability.map_inner_uniformSphereMeasure two_le_finrank_E3 (z : E3)
    rw [finrank_E3, norm_eq_of_mem_sphere z] at h1
    norm_num at h1
    simpa [uniformSphereProb, betaMeasure_one_one_eq_restrict_Ioo] using h1
  rcases hf_bdd with ⟨_, -, _⟩
  rw [← integral_map (by fun_prop) hf_meas.aestronglyMeasurable, hmap,
    integral_map (by fun_prop) hf_meas.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_mul_add (f := f) (a := 0) (b := 1)
    (c := (2 : ℝ)) (d := (-1 : ℝ)) two_ne_zero
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hcomp
  rw [show (2 : ℝ) + -1 = 1 by ring] at hcomp
  have harg : (fun s : ℝ ↦ f (-1 + 2 * s)) = fun s : ℝ ↦ f (2 * s + -1) := by
    ext s; congr 1; ring
  rw [harg, hcomp]
  ring

/-- Universal Lipschitz cap-measure bound on `S²`: for every `z ∈ S²` and `t₁ ≤ t₂ ∈ ℝ`
(with no restriction on `t₁, t₂ ∈ [-1, 1]`),
`(uniformSphereProb (closedSphericalCap z t₁)).toReal -
  (uniformSphereProb (closedSphericalCap z t₂)).toReal ≤ (t₂ - t₁) / 2`. -/
theorem closedSphericalCap_measure_sub_le (z : S2) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (uniformSphereProb (Metric.closedSphericalCap (z : E3) t₁)).toReal -
      (uniformSphereProb (Metric.closedSphericalCap (z : E3) t₂)).toReal ≤ (t₂ - t₁) / 2 := by
  let f₁ : ℝ → ℝ := (Ici t₁).indicator fun _ ↦ 1
  let f₂ : ℝ → ℝ := (Ici t₂).indicator fun _ ↦ 1
  have hf₁_meas : Measurable f₁ := measurable_const.indicator measurableSet_Ici
  have hf₂_meas : Measurable f₂ := measurable_const.indicator measurableSet_Ici
  have hf₁_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |f₁ u| ≤ M :=
    ⟨1, zero_le_one, fun u ↦ by by_cases hu : u ∈ Ici t₁ <;> simp [f₁, hu]⟩
  have hf₂_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |f₂ u| ≤ M :=
    ⟨1, zero_le_one, fun u ↦ by by_cases hu : u ∈ Ici t₂ <;> simp [f₂, hu]⟩
  have heval (s : ℝ) : (uniformSphereProb (Metric.closedSphericalCap (z : E3) s)).toReal =
      ∫ x : S2, (Ici s).indicator (fun _ ↦ (1 : ℝ)) ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb := by
    have hind : (fun x : S2 ↦ (Ici s).indicator (fun _ ↦ (1 : ℝ)) ⟪(x : E3), (z : E3)⟫) =
        (Metric.closedSphericalCap (z : E3) s).indicator fun _ ↦ (1 : ℝ) := by
      ext x
      by_cases hx : s ≤ ⟪(x : E3), (z : E3)⟫
      · have hx' : x ∈ Metric.closedSphericalCap (z : E3) s := Metric.mem_closedSphericalCap.mpr hx
        rw [indicator_of_mem hx, indicator_of_mem hx']
      · have hx' : x ∉ Metric.closedSphericalCap (z : E3) s :=
          fun h ↦ hx (Metric.mem_closedSphericalCap.mp h)
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    rw [hind, integral_indicator (Metric.isClosed_closedSphericalCap (z : E3) s).measurableSet,
      setIntegral_const, Measure.real, smul_eq_mul, mul_one]
  rw [heval t₁, heval t₂, integral_zonal_height z hf₁_meas hf₁_bdd,
    integral_zonal_height z hf₂_meas hf₂_bdd]
  have hf₁_II : IntervalIntegrable f₁ volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr ?_
    exact IntegrableOn.of_bound measure_Ioo_lt_top hf₁_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; by_cases hu : u ∈ Ici t₁ <;> simp [f₁, hu])
  have hf₂_II : IntervalIntegrable f₂ volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr ?_
    exact IntegrableOn.of_bound measure_Ioo_lt_top hf₂_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; by_cases hu : u ∈ Ici t₂ <;> simp [f₂, hu])
  have hdiff_le : (∫ u in (-1 : ℝ)..1, f₁ u) - ∫ u in (-1 : ℝ)..1, f₂ u ≤ t₂ - t₁ := by
    rw [← intervalIntegral.integral_sub hf₁_II hf₂_II,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpt (u : ℝ) : f₁ u - f₂ u ≤ (Ico t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) u := by
      dsimp only [f₁, f₂]
      by_cases h1 : t₁ ≤ u
      · by_cases h2 : t₂ ≤ u
        · have hn : u ∉ Ico t₁ t₂ := fun h ↦ not_lt_of_ge h2 h.2
          rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem hn]; norm_num
        · have hm : u ∈ Ico t₁ t₂ := ⟨h1, not_le.mp h2⟩
          rw [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem hm]; norm_num
      · by_cases h2 : t₂ ≤ u
        · exfalso; exact h1 (ht.trans h2)
        · have hn : u ∉ Ico t₁ t₂ := fun h ↦ h1 h.1
          rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem hn]; norm_num
    have hind_int : IntegrableOn ((Ico t₁ t₂).indicator fun _ ↦ (1 : ℝ)) (Ioc (-1 : ℝ) 1) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs]; by_cases hu : u ∈ Ico t₁ t₂ <;> simp [hu])
    have hsub_int : IntegrableOn (fun u ↦ f₁ u - f₂ u) (Ioc (-1 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hf₁_II.sub hf₂_II)
    calc ∫ u in Ioc (-1 : ℝ) 1, (f₁ u - f₂ u)
        ≤ ∫ u in Ioc (-1 : ℝ) 1, (Ico t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) u :=
          setIntegral_mono_on hsub_int hind_int measurableSet_Ioc fun u _ ↦ hpt u
      _ ≤ ∫ u : ℝ, (Ico t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) u := by
          refine setIntegral_le_integral ?_ (ae_of_all _ fun u ↦ ?_)
          · rw [integrable_indicator_iff measurableSet_Ico]
            exact integrableOn_const measure_Ico_lt_top.ne
          · by_cases hu : u ∈ Ico t₁ t₂ <;> simp [hu]
      _ = t₂ - t₁ := by
          rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real,
            Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ht), smul_eq_mul, mul_one]
  linarith

/-! ### 2. 1D Sturm–Liouville Potential Inversion and Energy Identity -/

/-- The 1D Sturm–Liouville density `q(u) = -2 * ((1 - u²) * Φ''(u) - 2 * u * Φ'(u))` inverting
`zonalLogKernel`. -/
def sturmLiouvilleDensity (Φ' Φ'' : ℝ → ℝ) (u : ℝ) : ℝ :=
  -2 * ((1 - u ^ 2) * Φ'' u - 2 * u * Φ' u)

/-- Bundled `C²` regularity data for a 1D test profile `Φ : ℝ → ℝ`. -/
structure IsC2Profile (Φ Φ' Φ'' : ℝ → ℝ) : Prop where
  cont_deriv : Continuous Φ'
  cont_deriv2 : Continuous Φ''
  hasDerivAt_Φ : ∀ u : ℝ, HasDerivAt Φ (Φ' u) u
  hasDerivAt_Φ' : ∀ u : ℝ, HasDerivAt Φ' (Φ'' u) u

theorem IsC2Profile.continuous_Φ {Φ Φ' Φ'' : ℝ → ℝ} (h : IsC2Profile Φ Φ' Φ'') :
    Continuous Φ :=
  continuous_iff_continuousAt.mpr fun u ↦ (h.hasDerivAt_Φ u).continuousAt

theorem IsC2Profile.continuous_sturmLiouvilleDensity {Φ Φ' Φ'' : ℝ → ℝ}
    (h : IsC2Profile Φ Φ' Φ'') : Continuous (sturmLiouvilleDensity Φ' Φ'') := by
  unfold sturmLiouvilleDensity
  have h1 := h.cont_deriv
  have h2 := h.cont_deriv2
  fun_prop

private lemma hasDerivAt_one_sub_sq_mul {Φ Φ' Φ'' : ℝ → ℝ} (h : IsC2Profile Φ Φ' Φ'') (u : ℝ) :
    HasDerivAt (fun t ↦ (1 - t ^ 2) * Φ' t)
      ((1 - u ^ 2) * Φ'' u - 2 * u * Φ' u) u := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2) using 1
    · ext t; simp
    · simp only [id_eq]; ring
  have hd := hd1.mul (h.hasDerivAt_Φ' u)
  convert hd using 1
  ring

/-- The zonal spherical density `y ↦ sturmLiouvilleDensity Φ' Φ'' ⟪y, z⟫` has mean `0` under
`uniformSphereProb`. -/
theorem IsC2Profile.integral_sturmLiouvilleDensity_eq_zero {Φ Φ' Φ'' : ℝ → ℝ}
    (h : IsC2Profile Φ Φ' Φ'') (z : S2) :
    ∫ y : S2, sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫ ∂uniformSphereProb = 0 := by
  have hcont_z : Continuous fun y : S2 ↦ sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫ :=
    h.continuous_sturmLiouvilleDensity.comp (continuous_subtype_val.inner continuous_const)
  have hcont_1d := h.continuous_sturmLiouvilleDensity
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hcont_1d.norm.continuousOn
  -- Clamp outside `[-1, 1]` to apply `integral_zonal_height` without global boundedness of `q`:
  let qClamp : ℝ → ℝ := fun u ↦ sturmLiouvilleDensity Φ' Φ'' (max (-1) (min 1 u))
  have hqC_cont : Continuous qClamp :=
    hcont_1d.comp (continuous_const.max (continuous_const.min continuous_id))
  have hqC_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |qClamp u| ≤ M := by
    refine ⟨‖sturmLiouvilleDensity Φ' Φ'' u₀‖, norm_nonneg _, fun u ↦ ?_⟩
    have hmem : max (-1 : ℝ) (min 1 u) ∈ Icc (-1 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    simpa [qClamp, Real.norm_eq_abs] using hu₀ hmem
  have heq_S2 (y : S2) :
      sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫ = qClamp ⟪(y : E3), (z : E3)⟫ := by
    have hcs := abs_real_inner_le_norm (y : E3) (z : E3)
    rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere z, mul_one] at hcs
    rcases abs_le.mp hcs with ⟨h1, h2⟩
    simp [qClamp, min_eq_right h2, max_eq_right h1]
  simp_rw [heq_S2]
  rw [integral_zonal_height z hqC_cont.measurable hqC_bdd]
  have hcongr_1d : ∫ u in (-1 : ℝ)..1, qClamp u =
      ∫ u in (-1 : ℝ)..1, sturmLiouvilleDensity Φ' Φ'' u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    simp [qClamp, min_eq_right hu.2, max_eq_right hu.1]
  rw [hcongr_1d]
  have hderiv (u : ℝ) (_ : u ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun t ↦ -2 * ((1 - t ^ 2) * Φ' t)) (sturmLiouvilleDensity Φ' Φ'' u) u := by
    simpa [sturmLiouvilleDensity] using (hasDerivAt_one_sub_sq_mul h u).const_mul (-2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_1d.intervalIntegrable (-1) 1)]
  norm_num

/-- **Exact Sturm–Liouville potential inversion on `S²`**: for every `C²` profile `Φ` and every
`x, z ∈ S²` with `⟪x, z⟫ ∈ (-1, 1)`,
`∫ y, logChordKernel x y * q ⟪y, z⟫ dσ̃(y) = Φ ⟪x, z⟫ - ∫ w, Φ ⟪w, z⟫ dσ̃(w)`. -/
theorem IsC2Profile.integral_logChordKernel_sturmLiouville {Φ Φ' Φ'' : ℝ → ℝ}
    (h : IsC2Profile Φ Φ' Φ'') (z : S2) {x : S2}
    (hx : ⟪(x : E3), (z : E3)⟫ ∈ Ioo (-1 : ℝ) 1) :
    ∫ y : S2, logChordKernel x y * sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫
        ∂uniformSphereProb =
      Φ ⟪(x : E3), (z : E3)⟫ - ∫ w : S2, Φ ⟪(w : E3), (z : E3)⟫ ∂uniformSphereProb := by
  set v : ℝ := ⟪(x : E3), (z : E3)⟫
  have h1pv : 0 < 1 + v := by linarith [hx.1]
  have h1mv : 0 < 1 - v := by linarith [hx.2]
  have hq_cont := h.continuous_sturmLiouvilleDensity
  have hΦ_cont := h.continuous_Φ
  -- Clamp `q` and `Φ` to `[-1, 1]` to apply `integral_logChordKernel_zonal` and `integral_zonal_height`:
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hq_cont.norm.continuousOn
  let qClamp : ℝ → ℝ := fun u ↦ sturmLiouvilleDensity Φ' Φ'' (max (-1) (min 1 u))
  have hqC_cont : Continuous qClamp :=
    hq_cont.comp (continuous_const.max (continuous_const.min continuous_id))
  have hqC_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |qClamp u| ≤ M :=
    ⟨‖sturmLiouvilleDensity Φ' Φ'' u₀‖, norm_nonneg _, fun u ↦ by
      have hm : max (-1 : ℝ) (min 1 u) ∈ Icc (-1 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      simpa [qClamp, Real.norm_eq_abs] using hu₀ hm⟩
  obtain ⟨w₀, -, hw₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hΦ_cont.norm.continuousOn
  let ΦClamp : ℝ → ℝ := fun u ↦ Φ (max (-1) (min 1 u))
  have hΦC_cont : Continuous ΦClamp :=
    hΦ_cont.comp (continuous_const.max (continuous_const.min continuous_id))
  have hΦC_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |ΦClamp u| ≤ M :=
    ⟨‖Φ w₀‖, norm_nonneg _, fun u ↦ by
      have hm : max (-1 : ℝ) (min 1 u) ∈ Icc (-1 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      simpa [ΦClamp, Real.norm_eq_abs] using hw₀ hm⟩
  have hq_S2 (y : S2) :
      sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫ = qClamp ⟪(y : E3), (z : E3)⟫ := by
    have hcs := abs_real_inner_le_norm (y : E3) (z : E3)
    rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere z, mul_one] at hcs
    rcases abs_le.mp hcs with ⟨h1, h2⟩
    simp [qClamp, min_eq_right h2, max_eq_right h1]
  have hΦ_S2 (w : S2) : Φ ⟪(w : E3), (z : E3)⟫ = ΦClamp ⟪(w : E3), (z : E3)⟫ := by
    have hcs := abs_real_inner_le_norm (w : E3) (z : E3)
    rw [norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere z, mul_one] at hcs
    rcases abs_le.mp hcs with ⟨h1, h2⟩
    simp [ΦClamp, min_eq_right h2, max_eq_right h1]
  simp_rw [hq_S2, hΦ_S2]
  rw [integral_logChordKernel_zonal x z hqC_cont.measurable hqC_bdd,
    integral_zonal_height z hΦC_cont.measurable hΦC_bdd]
  have h1d_q : ∫ u in (-1 : ℝ)..1, zonalLogKernel v u * qClamp u =
      ∫ u in (-1 : ℝ)..1, zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    simp [qClamp, min_eq_right hu.2, max_eq_right hu.1]
  have h1d_Φ : ∫ u in (-1 : ℝ)..1, ΦClamp u = ∫ u in (-1 : ℝ)..1, Φ u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    simp [ΦClamp, min_eq_right hu.2, max_eq_right hu.1]
  rw [h1d_q, h1d_Φ]
  -- For fixed `v ∈ (-1, 1)`, `u ↦ zonalLogKernel v u` is continuous on `[-1, 1]`!
  have hK_contOn : ContinuousOn (zonalLogKernel v) (Icc (-1 : ℝ) 1) := by
    unfold zonalLogKernel
    have hmax_ne : ∀ u ∈ Icc (-1 : ℝ) 1, 1 + max v u ≠ 0 := fun u _ ↦ by
      have : v ≤ max v u := le_max_left v u; linarith
    have hmin_ne : ∀ u ∈ Icc (-1 : ℝ) 1, 1 - min v u ≠ 0 := fun u _ ↦ by
      have : min v u ≤ v := min_le_left v u; linarith
    exact (continuousOn_const.mul
      ((continuous_const.add (continuous_const.max continuous_id)).continuousOn.log hmax_ne)).sub
      (continuousOn_const.mul
        ((continuous_const.sub (continuous_const.min continuous_id)).continuousOn.log hmin_ne))
  have hKq_contOn : ContinuousOn (fun u ↦ zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u)
      (Icc (-1 : ℝ) 1) := hK_contOn.mul hq_cont.continuousOn
  -- Split `-1..1` into `-1..v` and `v..1`:
  have hII_L : IntervalIntegrable (fun u ↦ zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u)
      volume (-1) v :=
    (hKq_contOn.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hII_R : IntervalIntegrable (fun u ↦ zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u)
      volume v 1 :=
    (hKq_contOn.mono (by rw [uIcc_of_le hx.2.le]; exact Icc_subset_Icc_left hx.1.le)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hII_L hII_R,
    ← intervalIntegral.integral_add_adjacent_intervals (hΦ_cont.intervalIntegrable (-1) v)
      (hΦ_cont.intervalIntegrable v 1)]
  -- Antiderivative on `[-1, v]` of `(1 / 2) * K_zonal(v, u) * q(u) + (1 / 2) * Φ(u)`:
  let gLeft : ℝ → ℝ := fun u ↦
    ((1 / 2) * Real.log (1 + v) + (1 / 2) * Real.log (1 - u)) * ((1 - u ^ 2) * Φ' u) +
      (1 / 2) * (1 + u) * Φ u
  have hGL_deriv : ∀ u ∈ uIcc (-1 : ℝ) v,
      HasDerivAt gLeft
        ((1 / 2) * (zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) + (1 / 2) * Φ u) u := by
    intro u hu
    rw [uIcc_of_le hx.1.le] at hu
    have h1mu : 0 < 1 - u := by linarith [hu.2, hx.2]
    have hd_log : HasDerivAt (fun t ↦ (1 / 2) * Real.log (1 + v) + (1 / 2) * Real.log (1 - t))
        (-(1 / (2 * (1 - u)))) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1mu.ne'
      have h2 := (hasDerivAt_const u ((1 / 2) * Real.log (1 + v))).add (h1.const_mul (1 / 2))
      convert h2 using 1
      · ext t; simp
      · simp only [Pi.sub_apply, id_eq]
        field_simp [h1mu.ne']
        ring
    have hd_prod1 := hd_log.mul (hasDerivAt_one_sub_sq_mul h u)
    have hd_prod2 : HasDerivAt (fun t ↦ (1 / 2) * (1 + t) * Φ t)
        ((1 / 2) * Φ u + (1 / 2) * (1 + u) * Φ' u) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (1 + t)) (1 / 2) u := by
        convert ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).const_mul (1 / 2) using 1
        · ext t; simp
        · ring
      exact hlin.mul (h.hasDerivAt_Φ u)
    convert hd_prod1.add hd_prod2 using 1
    unfold zonalLogKernel sturmLiouvilleDensity
    rw [max_eq_left hu.2, min_eq_right hu.2]
    have hcancel : -(1 / (2 * (1 - u))) * ((1 - u ^ 2) * Φ' u) = -(1 / 2) * (1 + u) * Φ' u := by
      have hdiff : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [hdiff]
      field_simp [h1mu.ne']
    linarith [hcancel]
  have hGL_int : ∫ u in (-1 : ℝ)..v,
      ((1 / 2) * (zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) + (1 / 2) * Φ u) =
      gLeft v - gLeft (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGL_deriv
      ((hII_L.const_mul (1 / 2)).add ((hΦ_cont.intervalIntegrable (-1) v).const_mul (1 / 2)))
  have hL_split : ∫ u in (-1 : ℝ)..v,
      ((1 / 2) * (zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) + (1 / 2) * Φ u) =
      (1 / 2) * (∫ u in (-1 : ℝ)..v, zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) +
        (1 / 2) * ∫ u in (-1 : ℝ)..v, Φ u := by
    rw [intervalIntegral.integral_add (hII_L.const_mul (1 / 2))
      ((hΦ_cont.intervalIntegrable (-1) v).const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Antiderivative on `[v, 1]` of `(1 / 2) * K_zonal(v, u) * q(u) + (1 / 2) * Φ(u)`:
  let gRight : ℝ → ℝ := fun u ↦
    ((1 / 2) * Real.log (1 + u) + (1 / 2) * Real.log (1 - v)) * ((1 - u ^ 2) * Φ' u) -
      (1 / 2) * (1 - u) * Φ u
  have hGR_deriv : ∀ u ∈ uIcc v 1,
      HasDerivAt gRight
        ((1 / 2) * (zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) + (1 / 2) * Φ u) u := by
    intro u hu
    rw [uIcc_of_le hx.2.le] at hu
    have h1pu : 0 < 1 + u := by linarith [hu.1, hx.1]
    have hd_log : HasDerivAt (fun t ↦ (1 / 2) * Real.log (1 + t) + (1 / 2) * Real.log (1 - v))
        (1 / (2 * (1 + u))) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1pu.ne'
      have h2 := (h1.const_mul (1 / 2)).add (hasDerivAt_const u ((1 / 2) * Real.log (1 - v)))
      convert h2 using 1
      · ext t; simp
      · simp only [Pi.add_apply, id_eq]
        field_simp [h1pu.ne']
        ring
    have hd_prod1 := hd_log.mul (hasDerivAt_one_sub_sq_mul h u)
    have hd_prod2 : HasDerivAt (fun t ↦ (1 / 2) * (1 - t) * Φ t)
        (-(1 / 2) * Φ u + (1 / 2) * (1 - u) * Φ' u) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (1 - t)) (-(1 / 2)) u := by
        convert ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (1 / 2) using 1
        · ext t; simp
        · ring
      exact hlin.mul (h.hasDerivAt_Φ u)
    convert hd_prod1.sub hd_prod2 using 1
    unfold zonalLogKernel sturmLiouvilleDensity
    rw [max_eq_right hu.1, min_eq_left hu.1]
    have hcancel : (1 / (2 * (1 + u))) * ((1 - u ^ 2) * Φ' u) = (1 / 2) * (1 - u) * Φ' u := by
      have hdiff : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
      rw [hdiff]
      field_simp [h1pu.ne']
    linarith [hcancel]
  have hGR_int : ∫ u in v..1,
      ((1 / 2) * (zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) + (1 / 2) * Φ u) =
      gRight 1 - gRight v :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGR_deriv
      ((hII_R.const_mul (1 / 2)).add ((hΦ_cont.intervalIntegrable v 1).const_mul (1 / 2)))
  have hR_split : ∫ u in v..1,
      ((1 / 2) * (zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) + (1 / 2) * Φ u) =
      (1 / 2) * (∫ u in v..1, zonalLogKernel v u * sturmLiouvilleDensity Φ' Φ'' u) +
        (1 / 2) * ∫ u in v..1, Φ u := by
    rw [intervalIntegral.integral_add (hII_R.const_mul (1 / 2))
      ((hΦ_cont.intervalIntegrable v 1).const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hGL_neg1 : gLeft (-1) = 0 := by simp [gLeft]
  have hGR_pos1 : gRight 1 = 0 := by simp [gRight]
  have hdiff_v : gLeft v - gRight v = Φ v := by dsimp only [gLeft, gRight]; ring
  linarith [hGL_int, hL_split, hGR_int, hR_split, hGL_neg1, hGR_pos1, hdiff_v]

/-- Almost every `x ∈ S²` satisfies `⟪x, z⟫ ∈ (-1, 1)`. -/
private lemma ae_inner_mem_Ioo_neg_one_one (z : S2) :
    ∀ᵐ x : S2 ∂uniformSphereProb, ⟪(x : E3), (z : E3)⟫ ∈ Ioo (-1 : ℝ) 1 := by
  have hz_ne : (z : E3) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero z
  have h1 : uniformSphereProb {x : S2 | ⟪(x : E3), (z : E3)⟫ = 1} = 0 := by
    have heq : {x : S2 | ⟪(x : E3), (z : E3)⟫ = 1} = {x : S2 | ⟪(z : E3), (x : E3)⟫ = 1} := by
      ext x; simp [real_inner_comm]
    rw [heq]
    exact PaperLib.Metric.uniformSphereMeasure_inner_eq_const two_le_finrank_E3 hz_ne 1
  have hm1 : uniformSphereProb {x : S2 | ⟪(x : E3), (z : E3)⟫ = -1} = 0 := by
    have heq : {x : S2 | ⟪(x : E3), (z : E3)⟫ = -1} = {x : S2 | ⟪(z : E3), (x : E3)⟫ = -1} := by
      ext x; simp [real_inner_comm]
    rw [heq]
    exact PaperLib.Metric.uniformSphereMeasure_inner_eq_const two_le_finrank_E3 hz_ne (-1)
  have hae1 : ∀ᵐ x : S2 ∂uniformSphereProb, ⟪(x : E3), (z : E3)⟫ ≠ 1 := by
    rw [ae_iff]; simpa using h1
  have haem1 : ∀ᵐ x : S2 ∂uniformSphereProb, ⟪(x : E3), (z : E3)⟫ ≠ -1 := by
    rw [ae_iff]; simpa using hm1
  filter_upwards [hae1, haem1] with x hx1 hxm1
  have hcs := abs_real_inner_le_norm (x : E3) (z : E3)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere z, mul_one] at hcs
  rcases abs_le.mp hcs with ⟨hlo, hhi⟩
  exact ⟨lt_of_le_of_ne hlo hxm1.symm, lt_of_le_of_ne hhi hx1⟩

/-- **Exact pairing formula** between a Sturm–Liouville test density `g(y) = q ⟪y, z⟫` and any
bounded measurable zero-mean function `f : S² → ℝ`:
`logEnergyForm g f = ∫ x : S², Φ ⟪x, z⟫ * f x dσ̃(x)`. -/
theorem IsC2Profile.logEnergyForm_sturmLiouville_left {Φ Φ' Φ'' : ℝ → ℝ}
    (h : IsC2Profile Φ Φ' Φ'') (z : S2) {f : S2 → ℝ}
    (hf : IsBoundedMeasurable f) (hf_mean : ∫ x : S2, f x ∂uniformSphereProb = 0) :
    logEnergyForm (fun y : S2 ↦ sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫) f =
      ∫ x : S2, Φ ⟪(x : E3), (z : E3)⟫ * f x ∂uniformSphereProb := by
  let g : S2 → ℝ := fun y ↦ sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫
  have hg_bm : IsBoundedMeasurable g := IsBoundedMeasurable.of_continuous
    (h.continuous_sturmLiouvilleDensity.comp (continuous_subtype_val.inner continuous_const))
  have hΦ_bm : IsBoundedMeasurable (fun x : S2 ↦ Φ ⟪(x : E3), (z : E3)⟫) :=
    IsBoundedMeasurable.of_continuous
      (h.continuous_Φ.comp (continuous_subtype_val.inner continuous_const))
  rw [logEnergyForm_symm hg_bm hf]
  unfold logEnergyForm
  let cΦ : ℝ := ∫ w : S2, Φ ⟪(w : E3), (z : E3)⟫ ∂uniformSphereProb
  have hae : ∀ᵐ x : S2 ∂uniformSphereProb,
      (∫ y : S2, logChordKernel x y * f x * g y ∂uniformSphereProb) =
        (Φ ⟪(x : E3), (z : E3)⟫ - cΦ) * f x := by
    filter_upwards [ae_inner_mem_Ioo_neg_one_one z] with x hx
    have hpull : (fun y : S2 ↦ logChordKernel x y * f x * g y) =
        fun y ↦ f x * (logChordKernel x y * g y) := by ext y; ring
    rw [hpull, integral_const_mul, h.integral_logChordKernel_sturmLiouville z hx]
    ring
  rw [integral_congr_ae hae]
  have hΦf_int : Integrable (fun x : S2 ↦ Φ ⟪(x : E3), (z : E3)⟫ * f x) uniformSphereProb := by
    rcases hΦ_bm with ⟨hΦm, MΦ, _, hMΦ⟩
    rcases hf with ⟨hfm, Mf, _, hMf⟩
    refine Integrable.of_bound (hΦm.mul hfm).aestronglyMeasurable (MΦ * Mf)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMΦ x) (hMf x) (abs_nonneg _) (le_trans (abs_nonneg _) (hMΦ x))
  have hsub_eq : (fun x : S2 ↦ (Φ ⟪(x : E3), (z : E3)⟫ - cΦ) * f x) =
      fun x : S2 ↦ Φ ⟪(x : E3), (z : E3)⟫ * f x - cΦ * f x := by ext x; ring
  rw [hsub_eq, integral_sub hΦf_int (hf.integrable.const_mul cΦ), integral_const_mul,
    hf_mean, mul_zero, sub_zero]

/-- **Exact Dirichlet energy formula** for `g(y) = sturmLiouvilleDensity Φ' Φ'' ⟪y, z⟫`:
`logEnergyForm g g = ∫ u in -1..1, (1 - u ^ 2) * (Φ' u) ^ 2`. -/
theorem IsC2Profile.logEnergyForm_sturmLiouville_self {Φ Φ' Φ'' : ℝ → ℝ}
    (h : IsC2Profile Φ Φ' Φ'') (z : S2) :
    logEnergyForm (fun y : S2 ↦ sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫)
      (fun y : S2 ↦ sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫) =
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * (Φ' u) ^ 2 := by
  let g : S2 → ℝ := fun y ↦ sturmLiouvilleDensity Φ' Φ'' ⟪(y : E3), (z : E3)⟫
  have hg_bm : IsBoundedMeasurable g := IsBoundedMeasurable.of_continuous
    (h.continuous_sturmLiouvilleDensity.comp (continuous_subtype_val.inner continuous_const))
  have hg_mean := h.integral_sturmLiouvilleDensity_eq_zero z
  rw [h.logEnergyForm_sturmLiouville_left z hg_bm hg_mean]
  let P : ℝ → ℝ := fun u ↦ Φ u * sturmLiouvilleDensity Φ' Φ'' u
  have hP_cont : Continuous P := h.continuous_Φ.mul h.continuous_sturmLiouvilleDensity
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hP_cont.norm.continuousOn
  let PClamp : ℝ → ℝ := fun u ↦ P (max (-1) (min 1 u))
  have hPC_cont : Continuous PClamp :=
    hP_cont.comp (continuous_const.max (continuous_const.min continuous_id))
  have hPC_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |PClamp u| ≤ M :=
    ⟨‖P u₀‖, norm_nonneg _, fun u ↦ by
      have hm : max (-1 : ℝ) (min 1 u) ∈ Icc (-1 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      simpa [PClamp, Real.norm_eq_abs] using hu₀ hm⟩
  have hP_S2 (x : S2) : Φ ⟪(x : E3), (z : E3)⟫ * g x = PClamp ⟪(x : E3), (z : E3)⟫ := by
    have hcs := abs_real_inner_le_norm (x : E3) (z : E3)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere z, mul_one] at hcs
    rcases abs_le.mp hcs with ⟨h1, h2⟩
    simp [g, PClamp, P, min_eq_right h2, max_eq_right h1]
  simp_rw [hP_S2]
  rw [integral_zonal_height z hPC_cont.measurable hPC_bdd]
  have h1d : ∫ u in (-1 : ℝ)..1, PClamp u = ∫ u in (-1 : ℝ)..1, P u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    simp [PClamp, min_eq_right hu.2, max_eq_right hu.1]
  rw [h1d]
  -- Integrate by parts: `d/du [-Φ(u) * (1 - u²) * Φ'(u)] = (1 / 2) * P(u) - (1 - u²) * (Φ'(u))²`.
  let H : ℝ → ℝ := fun u ↦ -Φ u * ((1 - u ^ 2) * Φ' u)
  have hH_deriv : ∀ u ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt H ((1 / 2) * P u - (1 - u ^ 2) * (Φ' u) ^ 2) u := by
    intro u _
    have hd := ((h.hasDerivAt_Φ u).neg).mul (hasDerivAt_one_sub_sq_mul h u)
    convert hd using 1
    simp only [Pi.neg_apply, P, sturmLiouvilleDensity]
    ring
  have hdir_cont : Continuous fun u : ℝ ↦ (1 - u ^ 2) * (Φ' u) ^ 2 := by
    have hc1 := h.cont_deriv
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    (((hP_cont.intervalIntegrable (-1) 1).const_mul (1 / 2)).sub
      (hdir_cont.intervalIntegrable (-1) 1))
  rw [intervalIntegral.integral_sub ((hP_cont.intervalIntegrable (-1) 1).const_mul (1 / 2))
    (hdir_cont.intervalIntegrable (-1) 1), intervalIntegral.integral_const_mul] at hftc
  have hH1 : H 1 = 0 := by simp [H]
  have hHm1 : H (-1) = 0 := by simp [H]
  linarith

/-! ### 3. Quintic `C²` Ramp `quinticRamp` and Scaled Cap Majorants / Minorants -/

/-- The standard `C²` quintic transition function `H₅ : ℝ → ℝ`: `0` on `(-∞, 0]`,
`10s³ - 15s⁴ + 6s⁵` on `(0, 1)`, and `1` on `[1, ∞)`. -/
def quinticRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

/-- First derivative `H₅'(s) = 30 s² (1 - s)²` on `(0, 1)` (`0` outside). -/
def quinticRampDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 * (1 - s) ^ 2

/-- Second derivative `H₅''(s) = 60 s - 180 s² + 120 s³` on `(0, 1)` (`0` outside). -/
def quinticRampDeriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s - 180 * s ^ 2 + 120 * s ^ 3

theorem quinticRamp_of_nonpos {s : ℝ} (hs : s ≤ 0) : quinticRamp s = 0 := by
  simp [quinticRamp, hs]

theorem quinticRamp_of_one_le {s : ℝ} (hs : 1 ≤ s) : quinticRamp s = 1 := by
  have hnot : ¬ s ≤ 0 := by linarith
  simp [quinticRamp, hnot, hs]

theorem quinticRamp_nonneg (s : ℝ) : 0 ≤ quinticRamp s := by
  unfold quinticRamp
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · have h1' : 0 < s := not_le.mp h1
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg h1'.le 3
    have hpoly : 0 ≤ 10 - 15 * s + 6 * s ^ 2 := by
      have : 10 - 15 * s + 6 * s ^ 2 = 6 * (s - 5 / 4) ^ 2 + 5 / 8 := by ring
      rw [this]; positivity
    nlinarith

theorem quinticRamp_le_one (s : ℝ) : quinticRamp s ≤ 1 := by
  unfold quinticRamp
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · have h2' : s < 1 := not_le.mp h2
    have hdiff : 1 - (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) =
        (1 - s) ^ 3 * (6 * (s + 1 / 4) ^ 2 + 5 / 8) := by ring
    have h1ms : 0 ≤ (1 - s) ^ 3 := pow_nonneg (by linarith) 3
    have hquad : 0 ≤ 6 * (s + 1 / 4) ^ 2 + 5 / 8 := by positivity
    linarith [mul_nonneg h1ms hquad]

theorem quinticRampDeriv_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : quinticRampDeriv s = 0 := by
  simp [quinticRampDeriv, hs]

theorem quinticRampDeriv_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : quinticRampDeriv s = 0 := by
  have hnot : ¬ s ≤ 0 := by linarith
  simp [quinticRampDeriv, hnot, hs]

theorem quinticRampDeriv_nonneg (s : ℝ) : 0 ≤ quinticRampDeriv s := by
  unfold quinticRampDeriv
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · positivity

theorem quinticRampDeriv_le_two (s : ℝ) : quinticRampDeriv s ≤ 2 := by
  unfold quinticRampDeriv
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have h1' : 0 < s := not_le.mp h1
    have h2' : s < 1 := not_le.mp h2
    have hprod : s * (1 - s) ≤ 1 / 4 := by
      have : 1 / 4 - s * (1 - s) = (s - 1 / 2) ^ 2 := by ring
      linarith [sq_nonneg (s - 1 / 2)]
    have hnn : 0 ≤ s * (1 - s) := mul_nonneg h1'.le (by linarith)
    have hsq : (s * (1 - s)) ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq₀ hnn (by norm_num) |>.mpr hprod
    have hrew : 30 * s ^ 2 * (1 - s) ^ 2 = 30 * (s * (1 - s)) ^ 2 := by ring
    linarith

private lemma isC2Profile_quinticRamp :
    IsC2Profile quinticRamp quinticRampDeriv quinticRampDeriv2 := by
  -- Auxiliary piecewise equality on `[0, 1]`:
  let P0 : ℝ → ℝ := fun s ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5
  let P1 : ℝ → ℝ := fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2
  let P2 : ℝ → ℝ := fun s ↦ 60 * s - 180 * s ^ 2 + 120 * s ^ 3
  have hP0_eq : EqOn quinticRamp P0 (Icc 0 1) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [quinticRamp, P0]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · norm_num [quinticRamp, P0]
      · have h1 : ¬ s ≤ 0 := not_le.mpr hs0
        have h2 : ¬ 1 ≤ s := not_le.mpr hs1
        simp [quinticRamp, P0, h1, h2]
  have hP1_eq : EqOn quinticRampDeriv P1 (Icc 0 1) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [quinticRampDeriv, P1]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · norm_num [quinticRampDeriv, P1]
      · have h1 : ¬ s ≤ 0 := not_le.mpr hs0
        have h2 : ¬ 1 ≤ s := not_le.mpr hs1
        simp [quinticRampDeriv, P1, h1, h2]
  have hP2_eq : EqOn quinticRampDeriv2 P2 (Icc 0 1) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [quinticRampDeriv2, P2]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · norm_num [quinticRampDeriv2, P2]
      · have h1 : ¬ s ≤ 0 := not_le.mpr hs0
        have h2 : ¬ 1 ≤ s := not_le.mpr hs1
        simp [quinticRampDeriv2, P2, h1, h2]
  have hP0_deriv (s : ℝ) : HasDerivAt P0 (P1 s) s := by
    have hd3 := ((hasDerivAt_id s).pow 3).const_mul 10
    have hd4 := ((hasDerivAt_id s).pow 4).const_mul 15
    have hd5 := ((hasDerivAt_id s).pow 5).const_mul 6
    convert (hd3.sub hd4).add hd5 using 1
    · ext t; simp [P0]
    · simp [P1]; ring
  have hP1_deriv (s : ℝ) : HasDerivAt P1 (P2 s) s := by
    have hP1_exp : P1 = fun t ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 := by
      ext t; dsimp only [P1]; ring
    rw [hP1_exp]
    have hd2 := ((hasDerivAt_id s).pow 2).const_mul 30
    have hd3 := ((hasDerivAt_id s).pow 3).const_mul 60
    have hd4 := ((hasDerivAt_id s).pow 4).const_mul 30
    convert (hd2.sub hd3).add hd4 using 1
    · ext t; simp
    · simp [P2]; ring
  -- Continuity of `quinticRampDeriv` and `quinticRampDeriv2` via `ContinuousOn` gluing:
  have hcont1 : Continuous quinticRampDeriv := by
    have hL : ContinuousOn quinticRampDeriv (Iic 0) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ quinticRampDeriv_eq_zero_of_nonpos hs
    have hMR : ContinuousOn quinticRampDeriv (Ici 0) := by
      have hM : ContinuousOn quinticRampDeriv (Icc 0 1) :=
        (by dsimp only [P1]; fun_prop : Continuous P1).continuousOn.congr hP1_eq
      have hR : ContinuousOn quinticRampDeriv (Ici 1) :=
        (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ quinticRampDeriv_eq_zero_of_one_le hs
      have hunion : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := Icc_union_Ici_eq_Ici zero_le_one
      rw [← hunion]
      exact hM.union_of_isClosed hR isClosed_Icc isClosed_Ici
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union_of_isClosed hMR isClosed_Iic isClosed_Ici
  have hcont2 : Continuous quinticRampDeriv2 := by
    have hL : ContinuousOn quinticRampDeriv2 (Iic 0) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun s (hs : s ≤ 0) ↦ by simp [quinticRampDeriv2, hs]
    have hMR : ContinuousOn quinticRampDeriv2 (Ici 0) := by
      have hM : ContinuousOn quinticRampDeriv2 (Icc 0 1) :=
        (by dsimp only [P2]; fun_prop : Continuous P2).continuousOn.congr hP2_eq
      have hR : ContinuousOn quinticRampDeriv2 (Ici 1) :=
        (continuousOn_const (c := (0 : ℝ))).congr fun s (hs : 1 ≤ s) ↦ by
          have hn : ¬ s ≤ 0 := by linarith
          simp [quinticRampDeriv2, hn, hs]
      have hunion : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := Icc_union_Ici_eq_Ici zero_le_one
      rw [← hunion]
      exact hM.union_of_isClosed hR isClosed_Icc isClosed_Ici
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union_of_isClosed hMR isClosed_Iic isClosed_Ici
  have hnhds_Ici0 : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨h1, h0⟩ ↦ ⟨h0, le_of_lt h1⟩⟩
  have hnhds_Iic1 : Icc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun _ ⟨h0, h1⟩ ↦ ⟨le_of_lt h0, h1⟩⟩
  -- `HasDerivAt` for `quinticRamp`:
  have hd0 (s : ℝ) : HasDerivAt quinticRamp (quinticRampDeriv s) s := by
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hev : quinticRamp =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs_neg] with t ht
        exact quinticRamp_of_nonpos (le_of_lt ht)
      rw [quinticRampDeriv_eq_zero_of_nonpos hs_neg.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt quinticRamp 0 (Iic 0) 0 :=
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
          (fun t ht ↦ quinticRamp_of_nonpos ht) (quinticRamp_of_nonpos le_rfl)
      have hright_Icc : HasDerivWithinAt quinticRamp 0 (Icc 0 1) 0 := by
        have hp : P1 0 = 0 := by simp [P1]
        exact (hp ▸ (hP0_deriv 0).hasDerivWithinAt).congr hP0_eq
          (hP0_eq ⟨le_rfl, zero_le_one⟩)
      have hright : HasDerivWithinAt quinticRamp 0 (Ici 0) 0 :=
        hright_Icc.mono_of_mem_nhdsWithin hnhds_Ici0
      have hu := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      simpa [quinticRampDeriv] using hu
    · rcases lt_trichotomy s 1 with hs_lt1 | rfl | hs_gt1
      · have hev : quinticRamp =ᶠ[𝓝 s] P0 := by
          filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with t ht
          exact hP0_eq ⟨ht.1.le, ht.2.le⟩
        rw [hP1_eq ⟨hs_pos.le, hs_lt1.le⟩]
        exact (hP0_deriv s).congr_of_eventuallyEq hev
      · have hleft_Icc : HasDerivWithinAt quinticRamp 0 (Icc 0 1) 1 := by
          have hp : P1 1 = 0 := by norm_num [P1]
          exact (hp ▸ (hP0_deriv 1).hasDerivWithinAt).congr hP0_eq
            (hP0_eq ⟨zero_le_one, le_rfl⟩)
        have hleft : HasDerivWithinAt quinticRamp 0 (Iic 1) 1 :=
          hleft_Icc.mono_of_mem_nhdsWithin hnhds_Iic1
        have hright : HasDerivWithinAt quinticRamp 0 (Ici 1) 1 :=
          ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt).congr
            (fun t ht ↦ quinticRamp_of_one_le ht) (quinticRamp_of_one_le le_rfl)
        have hu := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        simpa [quinticRampDeriv_eq_zero_of_one_le le_rfl] using hu
      · have hev : quinticRamp =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hs_gt1] with t ht
          exact quinticRamp_of_one_le (le_of_lt ht)
        rw [quinticRampDeriv_eq_zero_of_one_le hs_gt1.le]
        exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  -- `HasDerivAt` for `quinticRampDeriv`:
  have hd1 (s : ℝ) : HasDerivAt quinticRampDeriv (quinticRampDeriv2 s) s := by
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hev : quinticRampDeriv =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs_neg] with t ht
        exact quinticRampDeriv_eq_zero_of_nonpos (le_of_lt ht)
      have h20 : quinticRampDeriv2 s = 0 := by simp [quinticRampDeriv2, hs_neg.le]
      rw [h20]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt quinticRampDeriv 0 (Iic 0) 0 :=
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
          (fun t ht ↦ quinticRampDeriv_eq_zero_of_nonpos ht)
          (quinticRampDeriv_eq_zero_of_nonpos le_rfl)
      have hright_Icc : HasDerivWithinAt quinticRampDeriv 0 (Icc 0 1) 0 := by
        have hp : P2 0 = 0 := by simp [P2]
        exact (hp ▸ (hP1_deriv 0).hasDerivWithinAt).congr hP1_eq
          (hP1_eq ⟨le_rfl, zero_le_one⟩)
      have hright : HasDerivWithinAt quinticRampDeriv 0 (Ici 0) 0 :=
        hright_Icc.mono_of_mem_nhdsWithin hnhds_Ici0
      have hu := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      simpa [quinticRampDeriv2] using hu
    · rcases lt_trichotomy s 1 with hs_lt1 | rfl | hs_gt1
      · have hev : quinticRampDeriv =ᶠ[𝓝 s] P1 := by
          filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with t ht
          exact hP1_eq ⟨ht.1.le, ht.2.le⟩
        rw [hP2_eq ⟨hs_pos.le, hs_lt1.le⟩]
        exact (hP1_deriv s).congr_of_eventuallyEq hev
      · have hleft_Icc : HasDerivWithinAt quinticRampDeriv 0 (Icc 0 1) 1 := by
          have hp : P2 1 = 0 := by norm_num [P2]
          exact (hp ▸ (hP1_deriv 1).hasDerivWithinAt).congr hP1_eq
            (hP1_eq ⟨zero_le_one, le_rfl⟩)
        have hleft : HasDerivWithinAt quinticRampDeriv 0 (Iic 1) 1 :=
          hleft_Icc.mono_of_mem_nhdsWithin hnhds_Iic1
        have hright : HasDerivWithinAt quinticRampDeriv 0 (Ici 1) 1 :=
          ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
            (fun t ht ↦ quinticRampDeriv_eq_zero_of_one_le ht)
            (quinticRampDeriv_eq_zero_of_one_le le_rfl)
        have hu := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        have h21 : quinticRampDeriv2 1 = 0 := by norm_num [quinticRampDeriv2]
        simpa [h21] using hu
      · have hev : quinticRampDeriv =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hs_gt1] with t ht
          exact quinticRampDeriv_eq_zero_of_one_le (le_of_lt ht)
        have h2s : quinticRampDeriv2 s = 0 := by
          have hn : ¬ s ≤ 0 := by linarith
          simp [quinticRampDeriv2, hn, hs_gt1.le]
        rw [h2s]
        exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  exact ⟨hcont1, hcont2, hd0, hd1⟩

/-- Shifted and scaled quintic ramp `Φ_{a₀, L}(u) = quinticRamp ((u - a₀) / L)` on `[a₀, a₀ + L]`. -/
def scaledQuinticRamp (a₀ L u : ℝ) : ℝ :=
  quinticRamp ((u - a₀) / L)

/-- First derivative `L⁻¹ * H₅'((u - a₀) / L)` of `scaledQuinticRamp a₀ L`. -/
def scaledQuinticRampDeriv (a₀ L u : ℝ) : ℝ :=
  L⁻¹ * quinticRampDeriv ((u - a₀) / L)

/-- Second derivative `(L⁻¹)² * H₅''((u - a₀) / L)` of `scaledQuinticRamp a₀ L`. -/
def scaledQuinticRampDeriv2 (a₀ L u : ℝ) : ℝ :=
  (L⁻¹) ^ 2 * quinticRampDeriv2 ((u - a₀) / L)

theorem isC2Profile_scaledQuinticRamp (a₀ L : ℝ) :
    IsC2Profile (scaledQuinticRamp a₀ L) (scaledQuinticRampDeriv a₀ L)
      (scaledQuinticRampDeriv2 a₀ L) := by
  have hc := isC2Profile_quinticRamp
  have hc1 := hc.cont_deriv
  have hc2 := hc.cont_deriv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold scaledQuinticRampDeriv; fun_prop
  · unfold scaledQuinticRampDeriv2; fun_prop
  · intro u
    have haff : HasDerivAt (fun t : ℝ ↦ (t - a₀) / L) L⁻¹ u := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const a₀).mul_const L⁻¹
    have hd := (hc.hasDerivAt_Φ ((u - a₀) / L)).comp u haff
    convert hd using 1
    · rfl
    · unfold scaledQuinticRampDeriv
      ring
  · intro u
    have haff : HasDerivAt (fun t : ℝ ↦ (t - a₀) / L) L⁻¹ u := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const a₀).mul_const L⁻¹
    have hd := ((hc.hasDerivAt_Φ' ((u - a₀) / L)).comp u haff).const_mul L⁻¹
    convert hd using 1
    · rfl
    · unfold scaledQuinticRampDeriv2
      ring

theorem scaledQuinticRamp_nonneg (a₀ L u : ℝ) : 0 ≤ scaledQuinticRamp a₀ L u :=
  quinticRamp_nonneg _

theorem scaledQuinticRamp_le_one (a₀ L u : ℝ) : scaledQuinticRamp a₀ L u ≤ 1 :=
  quinticRamp_le_one _

theorem scaledQuinticRamp_of_le (a₀ : ℝ) {L u : ℝ} (hL : 0 < L) (hu : u ≤ a₀) :
    scaledQuinticRamp a₀ L u = 0 :=
  quinticRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)

theorem scaledQuinticRamp_of_ge (a₀ : ℝ) {L u : ℝ} (hL : 0 < L) (hu : a₀ + L ≤ u) :
    scaledQuinticRamp a₀ L u = 1 :=
  quinticRamp_of_one_le ((one_le_div hL).mpr (by linarith))

/-- The Sturm–Liouville test density associated with `scaledQuinticRamp a₀ L` has logarithmic
energy at most `4 / L`. -/
theorem logEnergyForm_scaledQuinticRamp_le (z : S2) (a₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    let g : S2 → ℝ := fun y ↦
      sturmLiouvilleDensity (scaledQuinticRampDeriv a₀ L) (scaledQuinticRampDeriv2 a₀ L)
        ⟪(y : E3), (z : E3)⟫
    logEnergyForm g g ≤ 4 / L := by
  intro g
  have hc := isC2Profile_scaledQuinticRamp a₀ L
  rw [hc.logEnergyForm_sturmLiouville_self z,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let Bfn : ℝ → ℝ := (Icc a₀ (a₀ + L)).indicator fun _ ↦ (2 / L) ^ 2
  have hpt : ∀ u ∈ Ioc (-1 : ℝ) 1,
      (1 - u ^ 2) * (scaledQuinticRampDeriv a₀ L u) ^ 2 ≤ Bfn u := by
    intro u hu
    have h1mu2_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1mu2_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    by_cases hmem : u ∈ Icc a₀ (a₀ + L)
    · dsimp only [Bfn]
      rw [indicator_of_mem hmem]
      have hd_nn : 0 ≤ scaledQuinticRampDeriv a₀ L u :=
        mul_nonneg (inv_nonneg.mpr hL.le) (quinticRampDeriv_nonneg _)
      have hd_le : scaledQuinticRampDeriv a₀ L u ≤ 2 / L := by
        unfold scaledQuinticRampDeriv
        calc L⁻¹ * quinticRampDeriv ((u - a₀) / L)
            ≤ L⁻¹ * 2 := mul_le_mul_of_nonneg_left (quinticRampDeriv_le_two _) (inv_nonneg.mpr hL.le)
          _ = 2 / L := by ring
      have hsq : (scaledQuinticRampDeriv a₀ L u) ^ 2 ≤ (2 / L) ^ 2 :=
        (sq_le_sq₀ hd_nn (by positivity)).mpr hd_le
      nlinarith
    · dsimp only [Bfn]
      rw [indicator_of_notMem hmem]
      have hd_zero : scaledQuinticRampDeriv a₀ L u = 0 := by
        unfold scaledQuinticRampDeriv
        rcases lt_or_ge u a₀ with hlt | hge
        · rw [quinticRampDeriv_eq_zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), mul_zero]
        · have hgt : a₀ + L < u := not_le.mp fun hle ↦ hmem ⟨hge, hle⟩
          rw [quinticRampDeriv_eq_zero_of_one_le ((one_le_div hL).mpr (by linarith)), mul_zero]
      simp [hd_zero]
  have hcont_lhs : Continuous fun u : ℝ ↦ (1 - u ^ 2) * (scaledQuinticRampDeriv a₀ L u) ^ 2 := by
    have hc1 := hc.cont_deriv; fun_prop
  have hlhs_int : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) * (scaledQuinticRampDeriv a₀ L u) ^ 2)
      (Ioc (-1 : ℝ) 1) volume :=
    (hcont_lhs.intervalIntegrable (-1) 1 |>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp)
  have hB_int_all : Integrable Bfn volume := by
    dsimp only [Bfn]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  calc ∫ u in Ioc (-1 : ℝ) 1, (1 - u ^ 2) * (scaledQuinticRampDeriv a₀ L u) ^ 2
      ≤ ∫ u in Ioc (-1 : ℝ) 1, Bfn u :=
        setIntegral_mono_on hlhs_int hB_int_all.integrableOn measurableSet_Ioc hpt
    _ ≤ ∫ u : ℝ, Bfn u :=
        setIntegral_le_integral hB_int_all (ae_of_all _ fun u ↦ by
          by_cases hm : u ∈ Icc a₀ (a₀ + L) <;> simp [Bfn, hm]; positivity)
    _ = 4 / L := by
        dsimp only [Bfn]
        rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
          Real.volume_Icc, show a₀ + L - a₀ = L by ring, ENNReal.toReal_ofReal hL.le,
          smul_eq_mul]
        field_simp [hL.ne']
        ring

/-! ### 4. Quantitative Discrepancy Balancing and Solution of Erdős Problem #991 -/

/-- For every `A : Finset S²` and subset `C ⊆ S²`, the cardinality `((A : Set S²) ∩ C).ncard`
coincides with `(A.filter (· ∈ C)).card` for any `DecidablePred (· ∈ C)`. -/
@[simp]
theorem ncard_coe_inter_eq_card_filter (A : Finset S2) (C : Set S2) [DecidablePred (· ∈ C)] :
    ((A : Set S2) ∩ C).ncard = (A.filter (· ∈ C)).card := by
  have heq : ((A : Set S2) ∩ C) = ((A.filter (· ∈ C) : Finset S2) : Set S2) := by
    ext x; simp
  rw [heq, Set.ncard_coe_finset]

/-- Parametric discrepancy inequality for any Fekete tuple `w : Fin n → S²` (`n ≥ 2`) and any
transition width `L > 0` on any closed or open spherical cap `C`:
`||A ∩ C| / n - α_C| ≤ 1 / (4 * √n) + L / 2 + 4 * √(log(n + 2) / (L * n))`. -/
private lemma cap_frequency_diff_le_of_width {n : ℕ} (hn : 2 ≤ n) {w : Fin n → S2}
    (hw : IsMaxDistProdTuple w) (C : Set S2) [DecidablePred (· ∈ C)] (hC : IsSphericalCap C)
    {L : ℝ} (hL : 0 < L) :
    let A := Finset.univ.image w
    |((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C| ≤
      1 / (4 * Real.sqrt (n : ℝ)) + L / 2 +
        4 * Real.sqrt (Real.log ((n : ℝ) + 2) / (L * (n : ℝ))) := by
  classical
  intro A
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hw_inj : Function.Injective w := hw.injective
  -- Express `(A.filter (· ∈ C)).card` as `(Finset.univ.filter (fun i ↦ w i ∈ C)).card`:
  have hcard_eq : ((A.filter (· ∈ C)).card : ℝ) =
      ∑ i : Fin n, if w i ∈ C then (1 : ℝ) else 0 := by
    have hfilt : A.filter (· ∈ C) = (Finset.univ.filter fun i : Fin n ↦ w i ∈ C).image w := by
      ext x
      simp only [A, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hix⟩, hi⟩ ↦ ⟨i, hix.symm ▸ hi, hix⟩,
        fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hix⟩, hix ▸ hi⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ hw_inj, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : w i ∈ C <;> simp [hi]
  let η : ℝ := 1 / (16 * (n : ℝ))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    have : (1 : ℝ) ≤ 16 * (n : ℝ) := by linarith
    exact div_le_one (by positivity) |>.mpr this
  let rη : ℝ := 2 * Real.sqrt η
  have hrη_eq : rη = 1 / (2 * Real.sqrt (n : ℝ)) := by
    dsimp only [rη, η]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
      show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    ring
  let hη := smoothedEmpiricalDensity w η
  have hhη_bm : IsBoundedMeasurable hη := isBoundedMeasurable_smoothedEmpiricalDensity w η
  have hhη_mean : ∫ x : S2, hη x ∂uniformSphereProb = 0 :=
    integral_smoothedEmpiricalDensity_eq_zero w hη_pos hη_le1
  have hhη_energy : logEnergyForm hη hη ≤ 4 * Real.log ((n : ℝ) + 2) / (n : ℝ) :=
    logEnergyForm_smoothedEmpiricalDensity_le hn hw
  rcases hC with ⟨z, t, hC_cases⟩
  have harea_eq : normalizedCapArea C =
      (uniformSphereProb (Metric.closedSphericalCap (z : E3) t)).toReal := by
    rcases hC_cases with rfl | rfl
    · exact normalizedCapArea_eq_uniformSphereProb _
    · rw [normalizedCapArea_openSphericalCap_eq_closedSphericalCap,
        normalizedCapArea_eq_uniformSphereProb]
  -- Helper expanding `∫ x, Φ ⟪x, z⟫ * hη x dσ̃(x)`:
  have hpair_expand (Φ : ℝ → ℝ) (hΦ_cont : Continuous Φ) :
      ∫ x : S2, Φ ⟪(x : E3), (z : E3)⟫ * hη x ∂uniformSphereProb =
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ x : S2, Φ ⟪(x : E3), (z : E3)⟫ *
            (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb) -
        ∫ x : S2, Φ ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb := by
    have hΦz_bm : IsBoundedMeasurable (fun x : S2 ↦ Φ ⟪(x : E3), (z : E3)⟫) :=
      IsBoundedMeasurable.of_continuous (hΦ_cont.comp (continuous_subtype_val.inner continuous_const))
    have hmul_bm {f : S2 → ℝ} (hf : IsBoundedMeasurable f) :
        IsBoundedMeasurable (fun x : S2 ↦ Φ ⟪(x : E3), (z : E3)⟫ * f x) := by
      rcases hΦz_bm with ⟨hm1, M1, hM10, h1⟩
      rcases hf with ⟨hm2, M2, hM20, h2⟩
      exact ⟨hm1.mul hm2, M1 * M2, mul_nonneg hM10 hM20, fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (h1 x) (h2 x) (abs_nonneg _) hM10⟩
    have hexp (x : S2) : Φ ⟪(x : E3), (z : E3)⟫ * hη x =
        (n : ℝ)⁻¹ * (∑ i : Fin n,
          (Φ ⟪(x : E3), (z : E3)⟫ * (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x -
            Φ ⟪(x : E3), (z : E3)⟫)) := by
      dsimp only [hη, smoothedEmpiricalDensity, centeredCapBump]
      have h1 : Φ ⟪(x : E3), (z : E3)⟫ *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ((smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x - 1)) =
          (n : ℝ)⁻¹ * (Φ ⟪(x : E3), (z : E3)⟫ *
            ∑ i : Fin n, ((smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x - 1)) := by ring
      rw [h1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hexp]
    rw [integral_const_mul,
      integral_finset_sum_fn Finset.univ fun i _ ↦
        ((hmul_bm (IsBoundedMeasurable.indicator_const
          (measurableSet_smallCap (w i) η) η⁻¹)).sub hΦz_bm).integrable]
    have hterm_sub (i : Fin n) :
        ∫ x : S2, (Φ ⟪(x : E3), (z : E3)⟫ * (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x -
          Φ ⟪(x : E3), (z : E3)⟫) ∂uniformSphereProb =
        (∫ x : S2, Φ ⟪(x : E3), (z : E3)⟫ *
          (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb) -
        ∫ x : S2, Φ ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb :=
      integral_sub
        (hmul_bm (IsBoundedMeasurable.indicator_const
          (measurableSet_smallCap (w i) η) η⁻¹)).integrable
        hΦz_bm.integrable
    simp_rw [hterm_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  -- Cauchy–Schwarz energy error bound for any `a₀ : ℝ`:
  have hcs_ramp (a₀ : ℝ) :
      |∫ x : S2, scaledQuinticRamp a₀ L ⟪(x : E3), (z : E3)⟫ * hη x ∂uniformSphereProb| ≤
        4 * Real.sqrt (Real.log ((n : ℝ) + 2) / (L * (n : ℝ))) := by
    have hc := isC2Profile_scaledQuinticRamp a₀ L
    let g : S2 → ℝ := fun y ↦
      sturmLiouvilleDensity (scaledQuinticRampDeriv a₀ L) (scaledQuinticRampDeriv2 a₀ L)
        ⟪(y : E3), (z : E3)⟫
    have hg_bm : IsBoundedMeasurable g := IsBoundedMeasurable.of_continuous
      (hc.continuous_sturmLiouvilleDensity.comp (continuous_subtype_val.inner continuous_const))
    have hg_mean := hc.integral_sturmLiouvilleDensity_eq_zero z
    rw [← hc.logEnergyForm_sturmLiouville_left z hhη_bm hhη_mean]
    have hsq := logEnergyForm_sq_le hg_bm hhη_bm hg_mean hhη_mean
    have hg_le : logEnergyForm g g ≤ 4 / L := logEnergyForm_scaledQuinticRamp_le z a₀ hL
    have hg_nn : 0 ≤ logEnergyForm g g := logEnergyForm_self_nonneg hg_bm hg_mean
    have hh_nn : 0 ≤ logEnergyForm hη hη := logEnergyForm_self_nonneg hhη_bm hhη_mean
    have hprod_le : (logEnergyForm g hη) ^ 2 ≤
        (4 * Real.sqrt (Real.log ((n : ℝ) + 2) / (L * (n : ℝ)))) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) / (L * (n : ℝ)) :=
        div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
      rw [mul_pow, Real.sq_sqrt hlog_nn]
      calc (logEnergyForm g hη) ^ 2
          ≤ logEnergyForm g g * logEnergyForm hη hη := hsq
        _ ≤ (4 / L) * (4 * Real.log ((n : ℝ) + 2) / (n : ℝ)) :=
            mul_le_mul hg_le hhη_energy hh_nn (by positivity)
        _ = 4 ^ 2 * (Real.log ((n : ℝ) + 2) / (L * (n : ℝ))) := by
            field_simp [hL.ne', hn_pos.ne']
    exact abs_le.mpr (abs_le_of_sq_le_sq' hprod_le (by positivity))
  -- 1. Upper bound via `a₊ = t - rη - L`:
  let aPlus : ℝ := t - rη - L
  have hupper :
      ((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C ≤
        1 / (4 * Real.sqrt (n : ℝ)) + L / 2 +
          4 * Real.sqrt (Real.log ((n : ℝ) + 2) / (L * (n : ℝ))) := by
    have hterm_plus (i : Fin n) :
        (if w i ∈ C then (1 : ℝ) else 0) ≤
          ∫ x : S2, scaledQuinticRamp aPlus L ⟪(x : E3), (z : E3)⟫ *
            (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb := by
      by_cases hwi : w i ∈ C
      · simp only [hwi, ↓reduceIte]
        have hwi_t : t ≤ ⟪(w i : E3), (z : E3)⟫ := by
          rcases hC_cases with rfl | rfl
          · exact Metric.mem_closedSphericalCap.mp hwi
          · exact (Metric.mem_openSphericalCap.mp hwi).le
        have heq_ind :
            (fun x : S2 ↦ scaledQuinticRamp aPlus L ⟪(x : E3), (z : E3)⟫ *
              (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x) =
            (smallCap (w i) η).indicator fun _ ↦ η⁻¹ := by
          ext x
          by_cases hx : x ∈ smallCap (w i) η
          · rw [indicator_of_mem hx]
            have hdist := norm_sub_le_two_mul_sqrt_of_mem_smallCap hη_pos.le hx
            have hdiff_in : |⟪(x : E3) - (w i : E3), (z : E3)⟫| ≤ rη := by
              calc |⟪(x : E3) - (w i : E3), (z : E3)⟫|
                  ≤ ‖(x : E3) - (w i : E3)‖ * ‖(z : E3)‖ := abs_real_inner_le_norm _ _
                _ = ‖(x : E3) - (w i : E3)‖ := by rw [norm_eq_of_mem_sphere z, mul_one]
                _ ≤ rη := hdist
            have hxz_ge : aPlus + L ≤ ⟪(x : E3), (z : E3)⟫ := by
              have hsub : ⟪(x : E3), (z : E3)⟫ - ⟪(w i : E3), (z : E3)⟫ =
                  ⟪(x : E3) - (w i : E3), (z : E3)⟫ := (inner_sub_left _ _ _).symm
              dsimp only [aPlus]
              linarith [(abs_le.mp hdiff_in).1, hwi_t, hsub]
            rw [scaledQuinticRamp_of_ge aPlus hL hxz_ge, one_mul]
          · rw [indicator_of_notMem hx, mul_zero]
        rw [heq_ind, integral_indicator (measurableSet_smallCap (w i) η), setIntegral_const,
          Measure.real, uniformSphereProb_smallCap (w i) hη_pos.le hη_le1, smul_eq_mul,
          mul_inv_cancel₀ hη_pos.ne']
      · simp only [hwi, ↓reduceIte]
        refine integral_nonneg fun x ↦ mul_nonneg (scaledQuinticRamp_nonneg _ _ _) ?_
        by_cases hx : x ∈ smallCap (w i) η
        · rw [indicator_of_mem hx]; positivity
        · rw [indicator_of_notMem hx]
    have hfreq_le : ((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ x : S2, scaledQuinticRamp aPlus L ⟪(x : E3), (z : E3)⟫ *
            (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb := by
      rw [hcard_eq, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_plus i)
        (inv_nonneg.mpr hn_pos.le)
    have hmean_plus_le :
        (∫ x : S2, scaledQuinticRamp aPlus L ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb) -
          normalizedCapArea C ≤ (rη + L) / 2 := by
      rw [harea_eq]
      have hle_cap :
          ∫ x : S2, scaledQuinticRamp aPlus L ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb ≤
            (uniformSphereProb (Metric.closedSphericalCap (z : E3) aPlus)).toReal := by
        have hcont_p := (isC2Profile_scaledQuinticRamp aPlus L).continuous_Φ
        have hint_p : Integrable
            (fun x : S2 ↦ scaledQuinticRamp aPlus L ⟪(x : E3), (z : E3)⟫)
            uniformSphereProb :=
          (IsBoundedMeasurable.of_continuous
            (hcont_p.comp (continuous_subtype_val.inner (continuous_const (y := (z : E3)))))).integrable
        have hint_ind : Integrable
            ((Metric.closedSphericalCap (z : E3) aPlus).indicator fun _ ↦ (1 : ℝ))
            uniformSphereProb :=
          (IsBoundedMeasurable.indicator_const
            (Metric.isClosed_closedSphericalCap (z : E3) aPlus).measurableSet 1).integrable
        have hmono := integral_mono hint_p hint_ind fun x ↦ by
          by_cases hx : x ∈ Metric.closedSphericalCap (z : E3) aPlus
          · rw [indicator_of_mem hx]; exact scaledQuinticRamp_le_one _ _ _
          · rw [indicator_of_notMem hx]
            have hlt : ⟪(x : E3), (z : E3)⟫ < aPlus :=
              not_le.mp fun hge ↦ hx (Metric.mem_closedSphericalCap.mpr hge)
            rw [scaledQuinticRamp_of_le aPlus hL hlt.le]
        rwa [integral_indicator (Metric.isClosed_closedSphericalCap (z : E3) aPlus).measurableSet,
          setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hmono
      have hlip := closedSphericalCap_measure_sub_le z
        (show aPlus ≤ t by dsimp only [aPlus, rη]; linarith [Real.sqrt_nonneg η])
      have hwidth : (t - aPlus) / 2 = (rη + L) / 2 := by dsimp only [aPlus]; ring
      linarith
    have hexp_p := hpair_expand (scaledQuinticRamp aPlus L)
      (isC2Profile_scaledQuinticRamp aPlus L).continuous_Φ
    have hcs_p := (le_abs_self _).trans (hcs_ramp aPlus)
    have hrη_half : rη / 2 = 1 / (4 * Real.sqrt (n : ℝ)) := by
      rw [hrη_eq]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; ring
    linarith
  -- 2. Lower bound via `a₋ = t + rη`:
  let aMinus : ℝ := t + rη
  have hlower :
      normalizedCapArea C - ((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) ≤
        1 / (4 * Real.sqrt (n : ℝ)) + L / 2 +
          4 * Real.sqrt (Real.log ((n : ℝ) + 2) / (L * (n : ℝ))) := by
    have hterm_minus (i : Fin n) :
        ∫ x : S2, scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ *
            (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb ≤
          if w i ∈ C then (1 : ℝ) else 0 := by
      by_cases hwi : w i ∈ C
      · simp only [hwi, ↓reduceIte]
        have hint_lhs : Integrable
            (fun x : S2 ↦ scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ *
              (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x) uniformSphereProb := by
          have hc := (isC2Profile_scaledQuinticRamp aMinus L).continuous_Φ
          have h1 : IsBoundedMeasurable
              (fun x : S2 ↦ scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫) :=
            IsBoundedMeasurable.of_continuous
              (hc.comp (continuous_subtype_val.inner (continuous_const (y := (z : E3)))))
          rcases h1 with ⟨hm1, M1, hM10, hb1⟩
          refine Integrable.of_bound
            (hm1.mul (measurable_const.indicator
              (measurableSet_smallCap (w i) η))).aestronglyMeasurable
            (M1 * η⁻¹) (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hx : x ∈ smallCap (w i) η
          · rw [indicator_of_mem hx, abs_of_pos (inv_pos.mpr hη_pos)]
            exact mul_le_mul_of_nonneg_right (hb1 x) (inv_nonneg.mpr hη_pos.le)
          · rw [indicator_of_notMem hx, abs_zero, mul_zero]; positivity
        have hint_rhs : Integrable ((smallCap (w i) η).indicator fun _ ↦ η⁻¹) uniformSphereProb :=
          (IsBoundedMeasurable.indicator_const (measurableSet_smallCap (w i) η) η⁻¹).integrable
        calc ∫ x : S2, scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ *
                (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb
            ≤ ∫ x : S2, (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb := by
              refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
              by_cases hx : x ∈ smallCap (w i) η
              · rw [indicator_of_mem hx]
                simpa using mul_le_mul_of_nonneg_right (scaledQuinticRamp_le_one _ _ _)
                  (inv_nonneg.mpr hη_pos.le)
              · rw [indicator_of_notMem hx, mul_zero]
          _ = 1 := by
              rw [integral_indicator (measurableSet_smallCap (w i) η), setIntegral_const,
                Measure.real, uniformSphereProb_smallCap (w i) hη_pos.le hη_le1, smul_eq_mul,
                mul_inv_cancel₀ hη_pos.ne']
      · simp only [hwi, ↓reduceIte]
        have hwi_le_t : ⟪(w i : E3), (z : E3)⟫ ≤ t := by
          rcases hC_cases with rfl | rfl
          · exact le_of_not_ge fun hge ↦ hwi (Metric.mem_closedSphericalCap.mpr hge)
          · exact not_lt.mp fun hgt ↦ hwi (Metric.mem_openSphericalCap.mpr hgt)
        have hzero_fn :
            (fun x : S2 ↦ scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ *
              (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x) = fun _ ↦ 0 := by
          ext x
          by_cases hx : x ∈ smallCap (w i) η
          · have hdist := norm_sub_le_two_mul_sqrt_of_mem_smallCap hη_pos.le hx
            have hdiff_in : |⟪(x : E3) - (w i : E3), (z : E3)⟫| ≤ rη := by
              calc |⟪(x : E3) - (w i : E3), (z : E3)⟫|
                  ≤ ‖(x : E3) - (w i : E3)‖ * ‖(z : E3)‖ := abs_real_inner_le_norm _ _
                _ = ‖(x : E3) - (w i : E3)‖ := by rw [norm_eq_of_mem_sphere z, mul_one]
                _ ≤ rη := hdist
            have hxz_le : ⟪(x : E3), (z : E3)⟫ ≤ aMinus := by
              have hsub : ⟪(x : E3), (z : E3)⟫ - ⟪(w i : E3), (z : E3)⟫ =
                  ⟪(x : E3) - (w i : E3), (z : E3)⟫ := (inner_sub_left _ _ _).symm
              dsimp only [aMinus]
              linarith [(abs_le.mp hdiff_in).2, hwi_le_t, hsub]
            rw [scaledQuinticRamp_of_le aMinus hL hxz_le, zero_mul]
          · rw [indicator_of_notMem hx, mul_zero]
        rw [hzero_fn, integral_zero]
    have hfreq_ge :
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ x : S2, scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ *
            (smallCap (w i) η).indicator (fun _ ↦ η⁻¹) x ∂uniformSphereProb ≤
        ((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) := by
      rw [hcard_eq, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_minus i)
        (inv_nonneg.mpr hn_pos.le)
    have hmean_minus_ge :
        normalizedCapArea C -
          ∫ x : S2, scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb ≤
          (rη + L) / 2 := by
      rw [harea_eq]
      have hge_cap :
          (uniformSphereProb (Metric.closedSphericalCap (z : E3) (aMinus + L))).toReal ≤
            ∫ x : S2, scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫ ∂uniformSphereProb := by
        have hcont_m := (isC2Profile_scaledQuinticRamp aMinus L).continuous_Φ
        have hint_m : Integrable
            (fun x : S2 ↦ scaledQuinticRamp aMinus L ⟪(x : E3), (z : E3)⟫)
            uniformSphereProb :=
          (IsBoundedMeasurable.of_continuous
            (hcont_m.comp (continuous_subtype_val.inner (continuous_const (y := (z : E3)))))).integrable
        have hint_ind : Integrable
            ((Metric.closedSphericalCap (z : E3) (aMinus + L)).indicator fun _ ↦ (1 : ℝ))
            uniformSphereProb :=
          (IsBoundedMeasurable.indicator_const
            (Metric.isClosed_closedSphericalCap (z : E3) (aMinus + L)).measurableSet 1).integrable
        have hmono := integral_mono hint_ind hint_m fun x ↦ by
          by_cases hx : x ∈ Metric.closedSphericalCap (z : E3) (aMinus + L)
          · rw [indicator_of_mem hx,
              scaledQuinticRamp_of_ge aMinus hL (Metric.mem_closedSphericalCap.mp hx)]
          · rw [indicator_of_notMem hx]
            exact scaledQuinticRamp_nonneg _ _ _
        rwa [integral_indicator
          (Metric.isClosed_closedSphericalCap (z : E3) (aMinus + L)).measurableSet,
          setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hmono
      have hlip := closedSphericalCap_measure_sub_le z
        (show t ≤ aMinus + L by dsimp only [aMinus, rη]; linarith [Real.sqrt_nonneg η, hL.le])
      have hwidth : (aMinus + L - t) / 2 = (rη + L) / 2 := by dsimp only [aMinus]; ring
      linarith
    have hexp_m := hpair_expand (scaledQuinticRamp aMinus L)
      (isC2Profile_scaledQuinticRamp aMinus L).continuous_Φ
    have hcs_m := neg_le_of_abs_le (hcs_ramp aMinus)
    have hrη_half : rη / 2 = 1 / (4 * Real.sqrt (n : ℝ)) := by
      rw [hrη_eq]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; ring
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- **Normalized quantitative discrepancy bound**: for every `n ≥ 1`, every Fekete `Finset`
`A ⊆ S²` (`IsMaxDistProdFinset n A`), and every closed or open spherical cap `C ⊆ S²`
(`IsSphericalCap C`),
`||A ∩ C| / n - α_C| ≤ 6 * (log(n + 2) / n)^{1/3}`. -/
theorem cap_frequency_diff_le_rpow_log {n : ℕ} (hn : 1 ≤ n) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) (C : Set S2) [DecidablePred (· ∈ C)]
    (hC : IsSphericalCap C) :
    |((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C| ≤
      6 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) ^ ((1 : ℝ) / 3) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn_gt1
  · -- `n = 1`: LHS `≤ 1`, while `6 * (log 3) ^ (1 / 3) ≥ 1`.
    have hfreq0 : 0 ≤ ((A.filter (· ∈ C)).card : ℝ) / (1 : ℝ) := by positivity
    have hfreq1 : ((A.filter (· ∈ C)).card : ℝ) / (1 : ℝ) ≤ 1 := by
      rw [div_one, ← Nat.cast_one, ← hA.1]
      exact_mod_cast Finset.card_filter_le A (· ∈ C)
    have harea0 : 0 ≤ normalizedCapArea C := by
      rw [normalizedCapArea_eq_uniformSphereProb]; exact ENNReal.toReal_nonneg
    have harea1 : normalizedCapArea C ≤ 1 := by
      rw [normalizedCapArea_eq_uniformSphereProb]
      have hm := measure_mono (μ := uniformSphereProb) (Set.subset_univ C)
      rw [measure_univ] at hm
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm
    have hlhs_le1 : |((A.filter (· ∈ C)).card : ℝ) / ((1 : ℕ) : ℝ) - normalizedCapArea C| ≤ 1 := by
      push_cast at hfreq0 hfreq1 ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog3_ge : (1 / 2 : ℝ) ≤ Real.log (3 : ℝ) := by
      refine hlog2_ge.trans (Real.log_le_log (by norm_num) ?_)
      norm_num
    have hrhs_ge1 :
        (1 : ℝ) ≤ 6 * (Real.log (((1 : ℕ) : ℝ) + 2) / ((1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by
      have h3 : Real.log (((1 : ℕ) : ℝ) + 2) / ((1 : ℕ) : ℝ) = Real.log 3 := by norm_num
      rw [h3]
      let θ : ℝ := (Real.log 3) ^ ((1 : ℝ) / 3)
      have hθ_nn : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
      have hθ_cube : θ ^ 3 = Real.log 3 := by
        dsimp only [θ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hcube_ge : (1 : ℝ) ≤ (6 * θ) ^ 3 := by
        rw [mul_pow, hθ_cube]
        linarith
      by_contra! hlt
      have hlt' : 6 * θ < 1 := hlt
      have : (6 * θ) ^ 3 < (1 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt' (mul_nonneg (by norm_num) hθ_nn) (by norm_num)
      linarith
    exact hlhs_le1.trans hrhs_ge1
  · -- `n ≥ 2`: balance at `L = θ = (log(n + 2) / n) ^ (1 / 3) > 0`.
    have hn2 : 2 ≤ n := hn_gt1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨w, -, rfl, hw⟩ := hA.exists_isMaxDistProdTuple
    have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith)
    let θ : ℝ := (Real.log ((n : ℝ) + 2) / (n : ℝ)) ^ ((1 : ℝ) / 3)
    have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (div_pos hlog_pos hn_pos) _
    have hθ_cube : θ ^ 3 = Real.log ((n : ℝ) + 2) / (n : ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hlog_pos hn_pos).le]
      norm_num
    have hparam := cap_frequency_diff_le_of_width hn2 hw C hC hθ_pos
    -- Term 3: `√(log(n + 2) / (θ * n)) = θ`:
    have hterm3 : Real.sqrt (Real.log ((n : ℝ) + 2) / (θ * (n : ℝ))) = θ := by
      have harg : Real.log ((n : ℝ) + 2) / (θ * (n : ℝ)) = θ ^ 2 := by
        have h1 : Real.log ((n : ℝ) + 2) / (n : ℝ) = θ ^ 3 := hθ_cube.symm
        calc Real.log ((n : ℝ) + 2) / (θ * (n : ℝ))
            = (Real.log ((n : ℝ) + 2) / (n : ℝ)) / θ := by
                field_simp [hθ_pos.ne', hn_pos.ne']
          _ = θ ^ 3 / θ := by rw [h1]
          _ = θ ^ 2 := by field_simp [hθ_pos.ne']
      rw [harg, Real.sqrt_sq hθ_pos.le]
    -- Term 1: `1 / (4 * √n) ≤ θ` via cubes:
    have hterm1 : 1 / (4 * Real.sqrt (n : ℝ)) ≤ θ := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        hlog2_ge.trans (Real.log_le_log (by norm_num) (by linarith))
      have hcube_le : (1 / (4 * Real.sqrt (n : ℝ))) ^ 3 ≤ θ ^ 3 := by
        rw [hθ_cube]
        have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hpow3 : (4 * Real.sqrt (n : ℝ)) ^ 3 = 64 * (n : ℝ) * Real.sqrt (n : ℝ) := by
          calc (4 * Real.sqrt (n : ℝ)) ^ 3
              = 64 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by ring
            _ = 64 * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsq_n]
        rw [div_pow, one_pow, hpow3, div_le_div_iff₀ (by positivity) hn_pos]
        calc (1 : ℝ) * (n : ℝ)
            ≤ 32 * (n : ℝ) * 1 := by linarith
          _ ≤ 32 * (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
          _ = (1 / 2) * (64 * (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ ≤ Real.log ((n : ℝ) + 2) * (64 * (n : ℝ) * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog_ge (by positivity)
      by_contra! hgt
      have : θ ^ 3 < (1 / (4 * Real.sqrt (n : ℝ))) ^ 3 :=
        pow_lt_pow_left₀ hgt hθ_pos.le (by norm_num)
      linarith
    rw [hterm3] at hparam
    linarith

/-- **Explicit Marzo–Mas-type quantitative spherical cap discrepancy bound (`O(n^{2/3} (log n)^{1/3})`)**:
for every `n : ℕ`, every `n`-element subset `A ⊆ S²` maximizing `∏_{i < j} ‖w_i - w_j‖`
(`IsMaxDistProdFinset n A`), and every closed or open spherical cap `C ⊆ S²` (`IsSphericalCap C`),
`||A ∩ C| - α_C * n| ≤ 6 * n^{2/3} * (log(n + 2))^{1/3}`. -/
theorem abs_card_inter_sub_area_le_rpow_log (n : ℕ) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) (C : Set S2) [DecidablePred (· ∈ C)]
    (hC : IsSphericalCap C) :
    |((A.filter (· ∈ C)).card : ℝ) - normalizedCapArea C * (n : ℝ)| ≤
      6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA.1
    subst hA_emp
    have hz : (0 : ℝ) ^ ((2 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
    simp [hz]
  · have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hfreq := cap_frequency_diff_le_rpow_log hn_pos hA C hC
    have hmul := mul_le_mul_of_nonneg_right hfreq hn_rpos.le
    have hlhs : |((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C| * (n : ℝ) =
        |((A.filter (· ∈ C)).card : ℝ) - normalizedCapArea C * (n : ℝ)| := by
      calc |((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C| * (n : ℝ)
          = |((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C| * |(n : ℝ)| := by
              rw [abs_of_pos hn_rpos]
        _ = |(((A.filter (· ∈ C)).card : ℝ) / (n : ℝ) - normalizedCapArea C) * (n : ℝ)| :=
              (abs_mul _ _).symm
        _ = |((A.filter (· ∈ C)).card : ℝ) - normalizedCapArea C * (n : ℝ)| := by
              congr 1; field_simp [hn_rpos.ne']
    have hrhs : 6 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) ^ ((1 : ℝ) / 3) * (n : ℝ) =
        6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) := by
      have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_rpos]
        norm_num
      have hn13_ne : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hn_rpos _).ne'
      calc 6 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) ^ ((1 : ℝ) / 3) * (n : ℝ)
          = 6 * ((Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) *
              ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
              rw [Real.div_rpow hlog_nn hn_rpos.le]
              exact congrArg _ hn_split
        _ = 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) := by
              field_simp [hn13_ne]
    rwa [hlhs, hrhs] at hmul

/-- **Explicit Brauchart quantitative spherical cap discrepancy bound (`[Br08]`, `O(n^{3/4})`)**:
for every `n : ℕ`, every `n`-element subset `A ⊆ S²` maximizing `∏_{i < j} ‖w_i - w_j‖`, and
every closed or open spherical cap `C ⊆ S²`,
`||A ∩ C| - α_C * n| ≤ 12 * n^{3/4}`. -/
theorem abs_card_inter_sub_area_le_three_quarters (n : ℕ) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) (C : Set S2) [DecidablePred (· ∈ C)]
    (hC : IsSphericalCap C) :
    |((A.filter (· ∈ C)).card : ℝ) - normalizedCapArea C * (n : ℝ)| ≤
      12 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA.1
    subst hA_emp
    have hz : (0 : ℝ) ^ ((3 : ℝ) / 4) = 0 := Real.zero_rpow (by norm_num)
    simp [hz]
  · have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hmain := abs_card_inter_sub_area_le_rpow_log n hA C hC
    -- Elementary `log(n + 2) ≤ 4 * (n + 2)^{1/4} ≤ 8 * n^{1/4}`:
    have hlog_le_8 : Real.log ((n : ℝ) + 2) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hy_pos : 0 < (n : ℝ) + 2 := by linarith
      have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hy_pos] at hsub1
      have h1 : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) := by linarith
      have h2 : ((n : ℝ) + 2) ^ ((1 : ℝ) / 4) ≤ (16 * (n : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hy_pos.le (by linarith) (by norm_num)
      have h16 : (16 * (n : ℝ)) ^ ((1 : ℝ) / 4) = 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) hn_rpos.le,
          show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hlog_rpow : (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
      calc (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3)
          ≤ (8 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hlog_nn hlog_le_8 (by norm_num)
        _ = (8 : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_rpos.le _)
        _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
            have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            rw [h8, ← Real.rpow_mul hn_rpos.le]
            norm_num
    calc |((A.filter (· ∈ C)).card : ℝ) - normalizedCapArea C * (n : ℝ)|
        ≤ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) := hmain
      _ ≤ 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (2 * (n : ℝ) ^ ((1 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
      _ = 12 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 12)) := by ring
      _ = 12 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hn_rpos]
          norm_num

/-- `Set.ncard` form of `abs_card_inter_sub_area_le_rpow_log` (no `DecidablePred` instance needed). -/
theorem abs_ncard_inter_sub_area_le_rpow_log (n : ℕ) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) (C : Set S2) (hC : IsSphericalCap C) :
    |(((A : Set S2) ∩ C).ncard : ℝ) - normalizedCapArea C * (n : ℝ)| ≤
      6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) := by
  classical
  simpa using abs_card_inter_sub_area_le_rpow_log n hA C hC

/-- `Set.ncard` form of `abs_card_inter_sub_area_le_three_quarters` (no `DecidablePred` instance
needed). -/
theorem abs_ncard_inter_sub_area_le_three_quarters (n : ℕ) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) (C : Set S2) (hC : IsSphericalCap C) :
    |(((A : Set S2) ∩ C).ncard : ℝ) - normalizedCapArea C * (n : ℝ)| ≤
      12 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  classical
  simpa using abs_card_inter_sub_area_le_three_quarters n hA C hC

/-- Bridge to `PaperLib.Metric.sphericalCapDiscrepancy`: for every `n ≥ 1` and every Fekete
`Finset` `A ⊆ S²` (`IsMaxDistProdFinset n A`),
`PaperLib.Metric.sphericalCapDiscrepancy A ≤ 6 * (log(n + 2) / n)^{1/3}`. -/
theorem paperlib_sphericalCapDiscrepancy_le_rpow_log {n : ℕ} (hn : 1 ≤ n) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) :
    PaperLib.Metric.sphericalCapDiscrepancy A ≤
      6 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  refine PaperLib.Metric.sphericalCapDiscrepancy_le_of_forall hA_ne (by positivity)
    fun u t _ ↦ ?_
  rw [PaperLib.Metric.capDiscrepancyAt_eq_of_decidable hA_ne, hA.1,
    ← normalizedCapArea_eq_uniformSphereProb]
  exact cap_frequency_diff_le_rpow_log hn hA (Metric.closedSphericalCap (u : E3) t)
    ⟨u, t, Or.inl rfl⟩

/-- Bridge to `PaperLib.Metric.sphericalCapDiscrepancy` with Brauchart's exponent `n^{-1/4}`:
for every `n ≥ 1` and every `IsMaxDistProdFinset n A`,
`PaperLib.Metric.sphericalCapDiscrepancy A ≤ 12 * n^{-1/4}`. -/
theorem paperlib_sphericalCapDiscrepancy_le_neg_quarter {n : ℕ} (hn : 1 ≤ n) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) :
    PaperLib.Metric.sphericalCapDiscrepancy A ≤ 12 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine PaperLib.Metric.sphericalCapDiscrepancy_le_of_forall hA_ne (by positivity)
    fun u t _ ↦ ?_
  rw [PaperLib.Metric.capDiscrepancyAt_eq_of_decidable hA_ne, hA.1,
    ← normalizedCapArea_eq_uniformSphereProb]
  have hcnt := abs_card_inter_sub_area_le_three_quarters n hA
    (Metric.closedSphericalCap (u : E3) t) ⟨u, t, Or.inl rfl⟩
  have hdiv := div_le_div_of_nonneg_right hcnt hn_pos.le
  have hlhs : |((A.filter (· ∈ Metric.closedSphericalCap (u : E3) t)).card : ℝ) -
      normalizedCapArea (Metric.closedSphericalCap (u : E3) t) * (n : ℝ)| / (n : ℝ) =
      |((A.filter (· ∈ Metric.closedSphericalCap (u : E3) t)).card : ℝ) / (n : ℝ) -
        normalizedCapArea (Metric.closedSphericalCap (u : E3) t)| := by
    calc |((A.filter (· ∈ Metric.closedSphericalCap (u : E3) t)).card : ℝ) -
            normalizedCapArea (Metric.closedSphericalCap (u : E3) t) * (n : ℝ)| / (n : ℝ)
        = |((A.filter (· ∈ Metric.closedSphericalCap (u : E3) t)).card : ℝ) -
            normalizedCapArea (Metric.closedSphericalCap (u : E3) t) * (n : ℝ)| / |(n : ℝ)| := by
            rw [abs_of_pos hn_pos]
      _ = |(((A.filter (· ∈ Metric.closedSphericalCap (u : E3) t)).card : ℝ) -
            normalizedCapArea (Metric.closedSphericalCap (u : E3) t) * (n : ℝ)) / (n : ℝ)| :=
            (abs_div _ _).symm
      _ = |((A.filter (· ∈ Metric.closedSphericalCap (u : E3) t)).card : ℝ) / (n : ℝ) -
            normalizedCapArea (Metric.closedSphericalCap (u : E3) t)| := by
            congr 1; field_simp [hn_pos.ne']
  have hrhs : 12 * (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) = 12 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [mul_div_assoc]
    congr 1
    calc (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ)
        = (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_sub hn_pos]; norm_num
  rwa [hlhs, hrhs] at hdiv

/-- Unnormalized maximum spherical cap discrepancy count
`max_{C : IsSphericalCap} ||A ∩ C| - α_C * |A||` appearing verbatim in Erdős Problem #991. -/
def maxCapDiscrepancyCount (A : Finset S2) : ℝ :=
  ⨆ C : {C : Set S2 // IsSphericalCap C},
    |(((A : Set S2) ∩ C.1).ncard : ℝ) - normalizedCapArea C.1 * (A.card : ℝ)|

instance : Nonempty {C : Set S2 // IsSphericalCap C} :=
  ⟨⟨Metric.closedSphericalCap (northPoleS2 : E3) 0, northPoleS2, 0, Or.inl rfl⟩⟩

theorem maxCapDiscrepancyCount_nonneg (A : Finset S2) :
    0 ≤ maxCapDiscrepancyCount A :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma bddAbove_capDiscrepancyCount (A : Finset S2) :
    BddAbove (Set.range fun C : {C : Set S2 // IsSphericalCap C} ↦
      |(((A : Set S2) ∩ C.1).ncard : ℝ) - normalizedCapArea C.1 * (A.card : ℝ)|) := by
  classical
  refine ⟨(A.card : ℝ), Set.forall_mem_range.mpr fun C ↦ ?_⟩
  rw [ncard_coe_inter_eq_card_filter]
  have h1 : 0 ≤ ((A.filter (· ∈ C.1)).card : ℝ) := Nat.cast_nonneg _
  have h2 : ((A.filter (· ∈ C.1)).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le A (· ∈ C.1)
  have ha0 : 0 ≤ normalizedCapArea C.1 := by
    rw [normalizedCapArea_eq_uniformSphereProb]; exact ENNReal.toReal_nonneg
  have ha1 : normalizedCapArea C.1 ≤ 1 := by
    rw [normalizedCapArea_eq_uniformSphereProb]
    have hm := measure_mono (μ := uniformSphereProb) (Set.subset_univ C.1)
    rw [measure_univ] at hm
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have h3 : 0 ≤ normalizedCapArea C.1 * (A.card : ℝ) := mul_nonneg ha0 (Nat.cast_nonneg _)
  have h4 : normalizedCapArea C.1 * (A.card : ℝ) ≤ (A.card : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) ha1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise dominance (`Set.ncard` form): for every spherical cap `C`,
`||A ∩ C| - α_C * |A|| ≤ maxCapDiscrepancyCount A`. -/
theorem abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A : Finset S2)
    {C : Set S2} (hC : IsSphericalCap C) :
    |(((A : Set S2) ∩ C).ncard : ℝ) - normalizedCapArea C * (A.card : ℝ)| ≤
      maxCapDiscrepancyCount A :=
  le_ciSup (bddAbove_capDiscrepancyCount A) ⟨C, hC⟩

/-- Pointwise dominance (`Finset.filter` form): for every spherical cap `C`,
`||A ∩ C| - α_C * |A|| ≤ maxCapDiscrepancyCount A`. -/
theorem abs_card_inter_sub_area_le_maxCapDiscrepancyCount (A : Finset S2)
    {C : Set S2} [DecidablePred (· ∈ C)] (hC : IsSphericalCap C) :
    |((A.filter (· ∈ C)).card : ℝ) - normalizedCapArea C * (A.card : ℝ)| ≤
      maxCapDiscrepancyCount A := by
  rw [← ncard_coe_inter_eq_card_filter]
  exact abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount A hC

/-- **Explicit Marzo–Mas-type supremum bound (`O(n^{2/3} (log n)^{1/3})`)**:
for every `n : ℕ` and every `IsMaxDistProdFinset n A`,
`maxCapDiscrepancyCount A ≤ 6 * n^{2/3} * (log(n + 2))^{1/3}`. -/
theorem maxCapDiscrepancyCount_le_rpow_log (n : ℕ) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) :
    maxCapDiscrepancyCount A ≤
      6 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3) := by
  unfold maxCapDiscrepancyCount
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  refine Real.iSup_le (fun C ↦ ?_) (by positivity)
  rw [hA.1]
  exact abs_ncard_inter_sub_area_le_rpow_log n hA C.1 C.2

/-- **Explicit Brauchart supremum bound (`[Br08]`, `O(n^{3/4})`)**:
for every `n : ℕ` and every `IsMaxDistProdFinset n A`,
`maxCapDiscrepancyCount A ≤ 12 * n^{3/4}`. -/
theorem maxCapDiscrepancyCount_le_three_quarters (n : ℕ) {A : Finset S2}
    (hA : IsMaxDistProdFinset n A) :
    maxCapDiscrepancyCount A ≤ 12 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  unfold maxCapDiscrepancyCount
  refine Real.iSup_le (fun C ↦ ?_) (by positivity)
  rw [hA.1]
  exact abs_ncard_inter_sub_area_le_three_quarters n hA C.1 C.2

/-- **Erdős Problem #991 (`JSP-000824`, `Finset` `=o[atTop]` formulation)**:
if `A n ⊆ S²` (`|A n| = n`) maximizes `∏_{i < j} ‖w_i - w_j‖` for all sufficiently large `n`,
then `max_C ||A n ∩ C| - α_C * n| = o(n)` as `n → ∞`. -/
theorem erdos_991_finset {A : ℕ → Finset S2}
    (hA : ∀ᶠ n in atTop, IsMaxDistProdFinset n (A n)) :
    (fun n : ℕ ↦ maxCapDiscrepancyCount (A n)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h12_tendsto : Tendsto (fun n : ℕ ↦ 12 * (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul 12
    rw [mul_zero] at h
    exact h.congr fun n ↦ by simp only [Function.comp_apply]; norm_num
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn hzero
    exact absurd (Nat.cast_eq_zero.mp hzero) hn.ne'
  · refine squeeze_zero_norm' ?_ h12_tendsto
    filter_upwards [hA, eventually_ge_atTop 1] with n hnA hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (maxCapDiscrepancyCount_nonneg (A n)), abs_of_pos hn_pos]
    have hcnt := maxCapDiscrepancyCount_le_three_quarters n hnA
    have hdiv := div_le_div_of_nonneg_right hcnt hn_pos.le
    have hrhs : 12 * (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) = 12 * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [mul_div_assoc]
      congr 1
      calc (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ)
          = (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_sub hn_pos]; norm_num
    rwa [hrhs] at hdiv

/-- **Erdős Problem #991 (`PaperLib.Metric.sphericalCapDiscrepancy` convergence to `0`)**:
for any sequence `A n ⊆ S²` maximizing `∏_{i < j} ‖w_i - w_j‖` for all sufficiently large `n`,
`PaperLib.Metric.sphericalCapDiscrepancy (A n) → 0` as `n → ∞`. -/
theorem erdos_991_tendsto_sphericalCapDiscrepancy {A : ℕ → Finset S2}
    (hA : ∀ᶠ n in atTop, IsMaxDistProdFinset n (A n)) :
    Tendsto (fun n : ℕ ↦ PaperLib.Metric.sphericalCapDiscrepancy (A n)) atTop (𝓝 0) := by
  have h12_tendsto : Tendsto (fun n : ℕ ↦ 12 * (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul 12
    rw [mul_zero] at h
    exact h.congr fun n ↦ by simp only [Function.comp_apply]; norm_num
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      PaperLib.Metric.sphericalCapDiscrepancy_nonneg (A n)) ?_ h12_tendsto
  filter_upwards [hA, eventually_ge_atTop 1] with n hnA hn1
  exact paperlib_sphericalCapDiscrepancy_le_neg_quarter hn1 hnA

/-- **Erdős Problem #991 (ordered-tuple `w : (n : ℕ) → Fin n → S²` formulation)**:
if `w n : Fin n → S²` maximizes `∏_{i < j} ‖w n i - w n j‖` for every `n`, then
`max_C ||image (w n) ∩ C| - α_C * n| = o(n)` as `n → ∞`. -/
theorem erdos_991_tuple {w : (n : ℕ) → Fin n → S2}
    (hw : ∀ n : ℕ, IsMaxDistProdTuple (w n)) :
    (fun n : ℕ ↦ maxCapDiscrepancyCount (Finset.univ.image (w n))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
  erdos_991_finset (Eventually.of_forall fun n ↦ (hw n).isMaxDistProdFinset)

end JSP000824

/-! ### 5. Top-Level Canonical `Erdos991` Interface -/

namespace Erdos991

open Filter Asymptotics JSP000824
open scoped Topology

/-- **Erdős Problem #991 (`JSP-000824`)**:
Suppose `A n = {w_1, ..., w_n} ⊆ S²` maximizes `∏_{i < j} |w_i - w_j|` among `n`-element subsets
of the unit sphere `S² ⊆ ℝ³`. Then
`max_C ||A n ∩ C| - α_C * n| = o(n)` as `n → ∞`,
where the maximum ranges over all spherical caps `C` and `α_C` is the surface area of `C`
normalized so that `area(S²) = 1`. -/
theorem erdos_991 (A : ℕ → Finset S2)
    (hA : ∀ n : ℕ, IsMaxDistProdFinset n (A n)) :
    (fun n : ℕ ↦ maxCapDiscrepancyCount (A n)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  JSP000824.erdos_991_finset (Eventually.of_forall hA)

/-- **Brauchart's theorem (`[Br08]`) for Erdős Problem #991**:
`max_C ||A n ∩ C| - α_C * n| = O(n^{3/4})`. -/
theorem erdos_991_brauchart (A : ℕ → Finset S2)
    (hA : ∀ n : ℕ, IsMaxDistProdFinset n (A n)) :
    (fun n : ℕ ↦ maxCapDiscrepancyCount (A n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 4)) := by
  refine Asymptotics.IsBigO.of_bound 12 (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (maxCapDiscrepancyCount_nonneg (A n)),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact maxCapDiscrepancyCount_le_three_quarters n (hA n)

/-- **Logarithmic `n^{2/3} (log(n + 2))^{1/3}` quantitative bound for Erdős Problem #991**:
`max_C ||A n ∩ C| - α_C * n| = O(n^{2/3} (log(n + 2))^{1/3})`. -/
theorem erdos_991_two_thirds_log (A : ℕ → Finset S2)
    (hA : ∀ n : ℕ, IsMaxDistProdFinset n (A n)) :
    (fun n : ℕ ↦ maxCapDiscrepancyCount (A n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log ((n : ℝ) + 2)) ^ ((1 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 6 (Eventually.of_forall fun n ↦ ?_)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (maxCapDiscrepancyCount_nonneg (A n)),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Real.rpow_nonneg hlog_nn _)), ← mul_assoc]
  exact maxCapDiscrepancyCount_le_rpow_log n (hA n)

end Erdos991
