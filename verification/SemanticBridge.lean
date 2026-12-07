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
import JSP000824
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000824 (Erdős Problem #991)

Verifies without modifying any proof file that the main results of `JSP000824` imply textbook
**pure-`Mathlib` ambient statements** on `EuclideanSpace ℝ (Fin 3)` whose theorem signatures refer
to **zero** `JSP000824`, `PaperLib`, or `TauCeti` definitions:

1. **`ambient_erdos_991_finset_hausdorff`** and **`ambient_erdos_991_brauchart_hausdorff`**:
   for any sequence `A : ℕ → Finset (EuclideanSpace ℝ (Fin 3))` of `n`-element subsets of
   `Metric.sphere 0 1` maximizing `∏ p ∈ (A n).offDiag, dist p.1 p.2` among `n`-element subsets of
   `Metric.sphere 0 1`, both the closed-cap discrepancy supremum and the open-cap discrepancy
   supremum (with surface area normalized via Mathlib's `2`-dimensional Hausdorff measure `μH[2]`)
   are `=o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))` and
   `=O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 4))`.
2. **`ambient_erdos_991_epsilon_N_caps_and_balls`**: completely unfolded `∀ ε > 0, ∃ N, ∀ n ≥ N`
   equidistribution statement (with zero `⨆` and zero `Asymptotics.IsLittleO`) uniformly bounding
   discrepancy `< ε * (n : ℝ)` across all closed/open half-space slices (`a ∈ ℝ³`, `t ∈ ℝ`) and all
   closed/open ambient Euclidean ball intersections `sphere 0 1 ∩ closedBall c r` and
   `sphere 0 1 ∩ ball c r` (`c ∈ ℝ³`, `r ∈ ℝ`).
3. **`ambient_erdos_991_tuple_upperTriangular`**: ordered-tuple formulation maximizing the literal
   upper-triangular product `∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), dist (w n i) (w n j)`
   over all `v : Fin n → EuclideanSpace ℝ (Fin 3)` on `Metric.sphere 0 1`.
4. **`ambient_exists_max_finset`** and **`ambient_exists_max_tuple`**: non-vacuity witnesses proving
   that ambient `Finset` and ordered-tuple maximizers exist for every `n : ℕ`.
-/

namespace JSP000824Audit

open Filter Asymptotics MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal RealInnerProductSpace Topology

/-- Ratio invariance: on `S² ⊆ ℝ³`, normalizing Mathlib's unnormalized `2`-dimensional Hausdorff
measure `μH[2]` gives the exact same normalized surface area as `μHE[2]` for every subset
`S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem hausdorffMeasure_two_ratio_eq_euclideanHausdorffMeasure_two_ratio
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (μH[2] S / μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal =
      (μHE[2] S / μHE[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal := by
  have hsph_E : μHE[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (4 * Real.pi) := by
    simpa using Metric.euclideanHausdorffMeasure_sphere_fin_three (0 : EuclideanSpace ℝ (Fin 3))
      zero_le_one
  have hE_ne0 : μHE[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 := by
    rw [hsph_E]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  simp only [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul] at hE_ne0 ⊢
  rw [ENNReal.mul_div_mul_left _ _ (left_ne_zero_of_mul hE_ne0) ENNReal.coe_ne_top]
  norm_num

/-- Subtype lifting helper from an ambient `Finset (EuclideanSpace ℝ (Fin 3))` contained in
`Metric.sphere 0 1` to `Finset JSP000824.S2`. -/
noncomputable def liftToS2 (B : Finset (EuclideanSpace ℝ (Fin 3)))
    (hB : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1) : Finset JSP000824.S2 :=
  B.attach.map ⟨fun x ↦ ⟨x.1, hB x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma card_liftToS2 (B : Finset (EuclideanSpace ℝ (Fin 3)))
    (hB : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1) :
    (liftToS2 B hB).card = B.card := by
  simp [liftToS2]

@[simp]
private lemma mem_liftToS2 (B : Finset (EuclideanSpace ℝ (Fin 3)))
    (hB : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1) (y : JSP000824.S2) :
    y ∈ liftToS2 B hB ↔ (y : EuclideanSpace ℝ (Fin 3)) ∈ B := by
  simp only [liftToS2, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, hy⟩
    have hxy : x = (y : EuclideanSpace ℝ (Fin 3)) := congrArg Subtype.val hy
    exact hxy ▸ hx
  · intro hy
    exact ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩

private lemma image_coe_liftToS2 (B : Finset (EuclideanSpace ℝ (Fin 3)))
    (hB : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1) :
    (((↑) : JSP000824.S2 → EuclideanSpace ℝ (Fin 3)) '' (↑(liftToS2 B hB) : Set JSP000824.S2)) =
      (↑B : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_liftToS2]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, hB hx⟩, hx, rfl⟩⟩

private lemma prod_offDiag_liftToS2 (B : Finset (EuclideanSpace ℝ (Fin 3)))
    (hB : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1) :
    ∏ p ∈ (liftToS2 B hB).offDiag, ‖(p.1 : JSP000824.E3) - (p.2 : JSP000824.E3)‖ =
      ∏ q ∈ B.offDiag, dist q.1 q.2 := by
  refine Finset.prod_bij
    (fun p _ ↦ ((p.1 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))))
    ?_ ?_ ?_ (fun p _ ↦ (dist_eq_norm _ _).symm)
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_offDiag, mem_liftToS2] at hp ⊢
    exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2 (Subtype.ext h)⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    cases Prod.mk.inj h with
    | intro h1 h2 => exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · intro ⟨x, y⟩ hq
    simp only [Finset.mem_offDiag] at hq
    let ax : JSP000824.S2 := ⟨x, hB hq.1⟩
    let ay : JSP000824.S2 := ⟨y, hB hq.2.1⟩
    refine ⟨(ax, ay), ?_, rfl⟩
    simp only [Finset.mem_offDiag, mem_liftToS2]
    exact ⟨hq.1, hq.2.1, fun h ↦ hq.2.2 (congrArg Subtype.val h)⟩

private lemma isMaxDistProdFinset_liftToS2 {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 3))}
    (hA_sph : (↑A : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1)
    (hA_card : A.card = n)
    (hA_max : ∀ B : Finset (EuclideanSpace ℝ (Fin 3)),
      (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 → B.card = n →
      ∏ q ∈ B.offDiag, dist q.1 q.2 ≤ ∏ q ∈ A.offDiag, dist q.1 q.2) :
    JSP000824.IsMaxDistProdFinset n (liftToS2 A hA_sph) := by
  refine ⟨by rw [card_liftToS2, hA_card], fun B' hB'_card ↦ ?_⟩
  let B : Finset (EuclideanSpace ℝ (Fin 3)) :=
    B'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hB_sph : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 := by
    intro x hx
    simp only [B, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨y, -, rfl⟩
    exact y.2
  have hB_card : B.card = n := by simp [B, hB'_card]
  have hlift_eq : liftToS2 B hB_sph = B' := by
    ext y
    simp [B]
  unfold JSP000824.pairwiseDistProdFinset
  rw [← hlift_eq, prod_offDiag_liftToS2 B hB_sph, prod_offDiag_liftToS2 A hA_sph]
  exact Real.sqrt_le_sqrt (hA_max B hB_sph hB_card)

private lemma ambient_discrepancy_eq_lifted {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 3))}
    (hA_sph : (↑A : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1)
    (hA_card : A.card = n) (C : Set JSP000824.S2) :
    let Camb : Set (EuclideanSpace ℝ (Fin 3)) := ((↑) : JSP000824.S2 → _) '' C
    |(((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ Camb).ncard : ℝ) -
        (μH[2] Camb / μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| =
    |(((liftToS2 A hA_sph : Set JSP000824.S2) ∩ C).ncard : ℝ) -
        JSP000824.normalizedCapArea C * ((liftToS2 A hA_sph).card : ℝ)| := by
  intro Camb
  have hcard_n : ((liftToS2 A hA_sph).card : ℝ) = (n : ℝ) := by
    simp [card_liftToS2, hA_card]
  have himg : ((↑) : JSP000824.S2 → _) '' ((liftToS2 A hA_sph : Set JSP000824.S2) ∩ C) =
      (A : Set (EuclideanSpace ℝ (Fin 3))) ∩ Camb := by
    rw [Set.image_inter Subtype.val_injective, image_coe_liftToS2]
  have hncard : ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ Camb).ncard =
      ((liftToS2 A hA_sph : Set JSP000824.S2) ∩ C).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hncard, hcard_n, hausdorffMeasure_two_ratio_eq_euclideanHausdorffMeasure_two_ratio]
  rfl

private lemma image_closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (((↑) : JSP000824.S2 → _) '' Metric.closedSphericalCap a t) =
      {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | t ≤ inner ℝ x a} := by
  ext x
  simp only [Set.mem_image, Subtype.exists, Metric.mem_closedSphericalCap]
  exact ⟨fun ⟨y, hy, ht, hxy⟩ ↦ ⟨hxy ▸ hy, hxy ▸ ht⟩, fun ⟨hx, ht⟩ ↦ ⟨x, hx, ht, rfl⟩⟩

private lemma image_openSphericalCap (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (((↑) : JSP000824.S2 → _) '' Metric.openSphericalCap a t) =
      {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | t < inner ℝ x a} := by
  ext x
  simp only [Set.mem_image, Subtype.exists, Metric.mem_openSphericalCap]
  exact ⟨fun ⟨y, hy, ht, hxy⟩ ↦ ⟨hxy ▸ hy, hxy ▸ ht⟩, fun ⟨hx, ht⟩ ↦ ⟨x, hx, ht, rfl⟩⟩

/-- **Pure-Mathlib Ambient `Finset` `=o[atTop]` Formulation of Erdős Problem #991 (`JSP-000824`)**
(using zero `JSP000824`, `PaperLib`, or `TauCeti` definitions in its signature):
Let `A : ℕ → Finset (EuclideanSpace ℝ (Fin 3))` be a sequence of `n`-point subsets of the unit
sphere `Metric.sphere 0 1 ⊆ ℝ³` maximizing `∏ p ∈ (A n).offDiag, dist p.1 p.2` among all `n`-point
subsets of `Metric.sphere 0 1`. Then both the closed-cap discrepancy supremum and the open-cap
discrepancy supremum (with surface area normalized via Mathlib's `μH[2]`) satisfy `= o(n)` as
`n → ∞`. -/
theorem ambient_erdos_991_finset_hausdorff
    (A : ℕ → Finset (EuclideanSpace ℝ (Fin 3)))
    (hA_sph : ∀ n : ℕ, (↑(A n) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1)
    (hA_card : ∀ n : ℕ, (A n).card = n)
    (hA_max : ∀ (n : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 3))),
      (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 → B.card = n →
      ∏ q ∈ B.offDiag, dist q.1 q.2 ≤ ∏ q ∈ (A n).offDiag, dist q.1 q.2) :
    ((fun n : ℕ ↦
      ⨆ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)|)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ((fun n : ℕ ↦
      ⨆ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)|)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  let A' : ℕ → Finset JSP000824.S2 := fun n ↦ liftToS2 (A n) (hA_sph n)
  have hA'_max (n : ℕ) : JSP000824.IsMaxDistProdFinset n (A' n) :=
    isMaxDistProdFinset_liftToS2 (hA_sph n) (hA_card n) (hA_max n)
  have hmain := Erdos991.erdos_991 A' hA'_max
  constructor
  · refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans_isLittleO hmain
    rw [one_mul]
    have hnn_sup : 0 ≤ ⨆ (u : JSP000824.S2) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [Real.norm_of_nonneg hnn_sup,
      Real.norm_of_nonneg (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))]
    refine Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ ?_)
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n)))
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))
    rw [← image_closedSphericalCap (u : JSP000824.E3) t,
      ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n) ⟨u, t, Or.inl rfl⟩
  · refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans_isLittleO hmain
    rw [one_mul]
    have hnn_sup : 0 ≤ ⨆ (u : JSP000824.S2) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [Real.norm_of_nonneg hnn_sup,
      Real.norm_of_nonneg (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))]
    refine Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ ?_)
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n)))
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))
    rw [← image_openSphericalCap (u : JSP000824.E3) t,
      ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n) ⟨u, t, Or.inr rfl⟩

/-- **Pure-Mathlib Ambient `=O(n^{3/4})` Brauchart Theorem (`[Br08]`)** on `EuclideanSpace ℝ (Fin 3)`: -/
theorem ambient_erdos_991_brauchart_hausdorff
    (A : ℕ → Finset (EuclideanSpace ℝ (Fin 3)))
    (hA_sph : ∀ n : ℕ, (↑(A n) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1)
    (hA_card : ∀ n : ℕ, (A n).card = n)
    (hA_max : ∀ (n : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 3))),
      (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 → B.card = n →
      ∏ q ∈ B.offDiag, dist q.1 q.2 ≤ ∏ q ∈ (A n).offDiag, dist q.1 q.2) :
    ((fun n : ℕ ↦
      ⨆ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)|)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 4))) ∧
    ((fun n : ℕ ↦
      ⨆ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)|)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 4))) := by
  let A' : ℕ → Finset JSP000824.S2 := fun n ↦ liftToS2 (A n) (hA_sph n)
  have hA'_max (n : ℕ) : JSP000824.IsMaxDistProdFinset n (A' n) :=
    isMaxDistProdFinset_liftToS2 (hA_sph n) (hA_card n) (hA_max n)
  have hbr := Erdos991.erdos_991_brauchart A' hA'_max
  constructor
  · refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans hbr
    rw [one_mul]
    have hnn_sup : 0 ≤ ⨆ (u : JSP000824.S2) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [Real.norm_of_nonneg hnn_sup,
      Real.norm_of_nonneg (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))]
    refine Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ ?_)
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n)))
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))
    rw [← image_closedSphericalCap (u : JSP000824.E3) t,
      ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n) ⟨u, t, Or.inl rfl⟩
  · refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans hbr
    rw [one_mul]
    have hnn_sup : 0 ≤ ⨆ (u : JSP000824.S2) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t < inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    rw [Real.norm_of_nonneg hnn_sup,
      Real.norm_of_nonneg (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))]
    refine Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ ?_)
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n)))
      (JSP000824.maxCapDiscrepancyCount_nonneg (A' n))
    rw [← image_openSphericalCap (u : JSP000824.E3) t,
      ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n) ⟨u, t, Or.inr rfl⟩

/-- **Completely Unfolded `ε`-`N` Pure-Mathlib Formulation** (zero `⨆`, zero `Asymptotics.IsLittleO`,
zero custom definitions) over all closed/open half-space caps (`a ∈ ℝ³`, `t ∈ ℝ`) and all
closed/open ambient Euclidean ball intersections (`c ∈ ℝ³`, `r ∈ ℝ`): -/
theorem ambient_erdos_991_epsilon_N_caps_and_balls
    (A : ℕ → Finset (EuclideanSpace ℝ (Fin 3)))
    (hA_sph : ∀ n : ℕ, (↑(A n) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1)
    (hA_card : ∀ n : ℕ, (A n).card = n)
    (hA_max : ∀ (n : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 3))),
      (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 → B.card = n →
      ∏ q ∈ B.offDiag, dist q.1 q.2 ≤ ∏ q ∈ (A n).offDiag, dist q.1 q.2) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | t ≤ inner ℝ x a}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | t ≤ inner ℝ x a} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| <
          ε * (n : ℝ)) ∧
      (∀ (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | t < inner ℝ x a}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | t < inner ℝ x a} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| <
          ε * (n : ℝ)) ∧
      (∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall c r)).ncard : ℝ) -
          (μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall c r) /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| <
          ε * (n : ℝ)) ∧
      (∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        |(((A n : Set (EuclideanSpace ℝ (Fin 3))) ∩
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.ball c r)).ncard : ℝ) -
          (μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.ball c r) /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)| <
          ε * (n : ℝ)) := by
  let A' : ℕ → Finset JSP000824.S2 := fun n ↦ liftToS2 (A n) (hA_sph n)
  have hA'_max (n : ℕ) : JSP000824.IsMaxDistProdFinset n (A' n) :=
    isMaxDistProdFinset_liftToS2 (hA_sph n) (hA_card n) (hA_max n)
  have hmain := Erdos991.erdos_991 A' hA'_max
  intro ε hε
  have hev := (hmain.bound (half_pos hε)).and (eventually_gt_atTop 0)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hbound, hn_pos⟩ := hN n hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [Real.norm_of_nonneg (JSP000824.maxCapDiscrepancyCount_nonneg (A' n)),
    Real.norm_of_nonneg hn_rpos.le] at hbound
  have hlt_max : JSP000824.maxCapDiscrepancyCount (A' n) < ε * (n : ℝ) := by
    have : (ε / 2) * (n : ℝ) < ε * (n : ℝ) :=
      mul_lt_mul_of_pos_right (half_lt_self hε) hn_rpos
    exact hbound.trans_lt this
  have himg_cball (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
      (((↑) : JSP000824.S2 → _) '' (((↑) : JSP000824.S2 → _) ⁻¹' Metric.closedBall c r)) =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall c r := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hy1, hy2, hxy⟩ ↦ ⟨hxy ▸ hy1, hxy ▸ hy2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨x, hx1, hx2, rfl⟩⟩
  have himg_ball (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
      (((↑) : JSP000824.S2 → _) '' (((↑) : JSP000824.S2 → _) ⁻¹' Metric.ball c r)) =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.ball c r := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hy1, hy2, hxy⟩ ↦ ⟨hxy ▸ hy1, hxy ▸ hy2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨x, hx1, hx2, rfl⟩⟩
  refine ⟨fun a t ↦ ?_, fun a t ↦ ?_, fun c r ↦ ?_, fun c r ↦ ?_⟩
  · rw [← image_closedSphericalCap a t, ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact (JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n)
      (JSP000824.isSphericalCap_closedSphericalCap a t)).trans_lt hlt_max
  · rw [← image_openSphericalCap a t, ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact (JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n)
      (JSP000824.isSphericalCap_openSphericalCap a t)).trans_lt hlt_max
  · rw [← himg_cball c r, ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact (JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n)
      (JSP000824.isSphericalCap_preimage_ambient_closedBall c r)).trans_lt hlt_max
  · rw [← himg_ball c r, ambient_discrepancy_eq_lifted (hA_sph n) (hA_card n)]
    exact (JSP000824.abs_ncard_inter_sub_area_le_maxCapDiscrepancyCount (A' n)
      (JSP000824.isSphericalCap_preimage_ambient_ball c r)).trans_lt hlt_max

/-- **Pure-Mathlib Ambient Ordered-Tuple Formulation of Erdős Problem #991 (`JSP-000824`)**
maximizing the literal ordered product `∏_{i < j} dist (w_i) (w_j)` over `(S²)ⁿ`: -/
theorem ambient_erdos_991_tuple_upperTriangular
    (w : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin 3))
    (hw_sph : ∀ (n : ℕ) (i : Fin n), w n i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hw_max : ∀ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 3)),
      (∀ i : Fin n, v i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), dist (v i) (v j)) ≤
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), dist (w n i) (w n j)) :
    (fun n : ℕ ↦
      ⨆ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
        |((((Finset.univ.image (w n) : Finset (EuclideanSpace ℝ (Fin 3))) :
              Set (EuclideanSpace ℝ (Fin 3))) ∩
            {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))}).ncard : ℝ) -
          (μH[2] {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              t ≤ inner ℝ x (u : EuclideanSpace ℝ (Fin 3))} /
            μH[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * (n : ℝ)|)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let w' : (n : ℕ) → Fin n → JSP000824.S2 := fun n i ↦ ⟨w n i, hw_sph n i⟩
  have hw'_max (n : ℕ) : JSP000824.IsMaxDistProdTuple (w' n) := by
    intro v'
    have h := hw_max n (fun i ↦ (v' i : EuclideanSpace ℝ (Fin 3))) (fun i ↦ (v' i).2)
    simpa only [JSP000824.pairwiseDistProdTuple, dist_eq_norm] using h
  let A : ℕ → Finset (EuclideanSpace ℝ (Fin 3)) := fun n ↦ Finset.univ.image (w n)
  have hA_sph (n : ℕ) : (↑(A n) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 := by
    intro x hx
    simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact hw_sph n i
  have hw_inj (n : ℕ) : Function.Injective (w n) := by
    intro i j hij
    exact (hw'_max n).injective (Subtype.ext hij)
  have hA_card (n : ℕ) : (A n).card = n := by
    simp [A, Finset.card_image_of_injective _ (hw_inj n)]
  have hA_max (n : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 3)))
      (hB_sph : (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1)
      (hB_card : B.card = n) :
      ∏ q ∈ B.offDiag, dist q.1 q.2 ≤ ∏ q ∈ (A n).offDiag, dist q.1 q.2 := by
    have hA'_finset := (hw'_max n).isMaxDistProdFinset
    have hle := hA'_finset.2 (liftToS2 B hB_sph) (by rw [card_liftToS2, hB_card])
    have hlhs : JSP000824.pairwiseDistProdFinset (liftToS2 B hB_sph) =
        Real.sqrt (∏ q ∈ B.offDiag, dist q.1 q.2) := by
      unfold JSP000824.pairwiseDistProdFinset
      rw [prod_offDiag_liftToS2]
    have hliftA : liftToS2 (A n) (hA_sph n) = Finset.univ.image (w' n) := by
      ext y
      simp only [mem_liftToS2, A, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩⟩
    have hrhs : JSP000824.pairwiseDistProdFinset (Finset.univ.image (w' n)) =
        Real.sqrt (∏ q ∈ (A n).offDiag, dist q.1 q.2) := by
      rw [← hliftA]
      unfold JSP000824.pairwiseDistProdFinset
      rw [prod_offDiag_liftToS2]
    rw [hlhs, hrhs] at hle
    have hnnB : 0 ≤ ∏ q ∈ B.offDiag, dist q.1 q.2 :=
      Finset.prod_nonneg fun _ _ ↦ dist_nonneg
    have hnnA : 0 ≤ ∏ q ∈ (A n).offDiag, dist q.1 q.2 :=
      Finset.prod_nonneg fun _ _ ↦ dist_nonneg
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rwa [Real.mul_self_sqrt hnnB, Real.mul_self_sqrt hnnA] at hsq
  exact (ambient_erdos_991_finset_hausdorff A hA_sph hA_card hA_max).1

/-- **Non-vacuity witness (`Finset`)**: for every `n : ℕ`, there exists an `n`-element ambient
`Finset` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` maximizing
`∏ p ∈ A.offDiag, dist p.1 p.2`. -/
theorem ambient_exists_max_finset (n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 3)),
      (↑A : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 ∧
      A.card = n ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin 3)),
        (↑B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 → B.card = n →
        ∏ q ∈ B.offDiag, dist q.1 q.2 ≤ ∏ q ∈ A.offDiag, dist q.1 q.2 := by
  obtain ⟨A', hA'⟩ := JSP000824.exists_isMaxDistProdFinset n
  let A : Finset (EuclideanSpace ℝ (Fin 3)) := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hA_sph : (↑A : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere 0 1 := by
    intro x hx
    simp only [A, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨y, -, rfl⟩
    exact y.2
  have hlift : liftToS2 A hA_sph = A' := by
    ext y
    simp [A]
  refine ⟨A, hA_sph, by simp [A, hA'.1], fun B hB_sph hB_card ↦ ?_⟩
  have hle := hA'.2 (liftToS2 B hB_sph) (by rw [card_liftToS2, hB_card])
  rw [← hlift] at hle
  unfold JSP000824.pairwiseDistProdFinset at hle
  rw [prod_offDiag_liftToS2 B hB_sph, prod_offDiag_liftToS2 A hA_sph] at hle
  have hnnB : 0 ≤ ∏ q ∈ B.offDiag, dist q.1 q.2 := Finset.prod_nonneg fun _ _ ↦ dist_nonneg
  have hnnA : 0 ≤ ∏ q ∈ A.offDiag, dist q.1 q.2 := Finset.prod_nonneg fun _ _ ↦ dist_nonneg
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
  rwa [Real.mul_self_sqrt hnnB, Real.mul_self_sqrt hnnA] at hsq

/-- **Non-vacuity witness (ordered tuple)**: for every `n : ℕ`, there exists an ordered tuple
`w : Fin n → EuclideanSpace ℝ (Fin 3)` on `Metric.sphere 0 1` maximizing
`∏_{i < j} dist (w i) (w j)`. -/
theorem ambient_exists_max_tuple (n : ℕ) :
    ∃ w : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i : Fin n, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ v : Fin n → EuclideanSpace ℝ (Fin 3),
        (∀ i : Fin n, v i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), dist (v i) (v j)) ≤
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), dist (w i) (w j) := by
  obtain ⟨w', hw'⟩ := JSP000824.exists_isMaxDistProdTuple n
  refine ⟨fun i ↦ (w' i : EuclideanSpace ℝ (Fin 3)), fun i ↦ (w' i).2, fun v hv ↦ ?_⟩
  have h := hw' fun i ↦ ⟨v i, hv i⟩
  simpa only [JSP000824.pairwiseDistProdTuple, dist_eq_norm] using h

/-- info: 'JSP000824Audit.ambient_erdos_991_finset_hausdorff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_991_finset_hausdorff

/-- info: 'JSP000824Audit.ambient_erdos_991_brauchart_hausdorff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_991_brauchart_hausdorff

/-- info: 'JSP000824Audit.ambient_erdos_991_epsilon_N_caps_and_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_991_epsilon_N_caps_and_balls

/-- info: 'JSP000824Audit.ambient_erdos_991_tuple_upperTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_991_tuple_upperTriangular

/-- info: 'JSP000824Audit.ambient_exists_max_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_exists_max_finset

/-- info: 'JSP000824Audit.ambient_exists_max_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_exists_max_tuple

end JSP000824Audit
