import Mathlib
import ProbabilityTheoryPractice.Practice.Sheet2Distribution
import ProbabilityTheoryPractice.Practice.Sheet4Consistency
import ProbabilityTheoryPractice.Practice.Sheet5CLT

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open Practice.Sheet2 Practice.Sheet4 Practice.Sheet5

namespace Practice.Sheet6

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}

noncomputable abbrev sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

noncomputable abbrev sampleStd (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √((∑ i ∈ Finset.range n, (X i ω - sampleMean X n ω) ^ 2) / (n - 1))

theorem measure_frontier_Icc [NullSingletonClass μ] (a b : ℝ) :
    μ (frontier (Set.Icc a b)) = 0 := by
  by_cases h: a ≤ b
  · rw [frontier_Icc h]
    exact (Set.toFinite {a, b}).measure_zero μ
  · push Not at h
    rw [Set.Icc_eq_empty_of_lt h]
    rw [frontier_empty]
    exact measure_empty

theorem tendsto_measureReal_preimage [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') {s : Set ℝ} (hs : MeasurableSet s)
    (hfr : P'.map Z (frontier s) = 0) :
    Tendsto (fun n ↦ P.real (X n ⁻¹' s)) atTop (𝓝 (P'.real (Z ⁻¹' s))) := by
  simp_rw [P.real_def, P'.real_def]
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable_limit hs]
  have h': ∀ n, (P (X n ⁻¹' s)).toReal = ((Measure.map (X n) P) s).toReal  := by
    intro n
    rw [← Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n)]
    exact hs
  simp_rw [h']
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  refine tendsto_measure_of_null_frontier (μs := fun n => P.map (X n)) ?_ hfr
  intro G hG
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG

theorem tendsto_measureReal_abs_le [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') (z : ℝ) :
    Tendsto (fun n ↦ P.real {ω | |X n ω| ≤ z}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  have h1: ∀ n, P.real {ω | |X n ω| ≤ z} = P.real (X n ⁻¹' {ω | |ω| ≤ z}) := by
    intro n
    simp only [Set.preimage_ofPred_eq]
  have h2 : Set.Icc (-z) (z) = {ω | |ω|<=z} := by
    ext ω
    simp [abs_le]
  simp_rw [h1, ← h2]
  rw [← hZ.map_eq, (Measure.map Z P').real_def,
  Measure.map_apply_of_aemeasurable hZ.aemeasurable (by measurability), ← P'.real_def]
  refine tendsto_measureReal_preimage h (by measurability) ?_
  rw [hZ.map_eq]
  have := nullSingletonClass_gaussianReal (μ:=0) one_ne_zero
  exact measure_frontier_Icc (-z) (z)

theorem cdf_gaussian_neg (z : ℝ) :
    cdf (gaussianReal 0 1) (-z) = 1 - cdf (gaussianReal 0 1) z := by
  have := nullSingletonClass_gaussianReal (μ:=0) one_ne_zero
  simp_rw [cdf_eq_real, (gaussianReal 0 1).real_def]
  have h : (gaussianReal 0 1) (Set.Iic (-z))
    = (gaussianReal 0 1) ((fun x => -x)⁻¹' Set.Ioi (z)) := by
    simp only [Set.neg_preimage, Set.neg_Ioi]
    rw [←Set.Iio_union_right, measure_union (by simp) (by measurability)]
    rw [this.measure_singleton, add_zero]
  rw [h, ← Measure.map_apply (by measurability) (by measurability),
  gaussianReal_map_neg, neg_zero, eq_sub_iff_add_eq,
  ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
  ← measure_union (by simp) (by measurability)]
  simp only [Set.Ioi_union_Iic, measure_univ, ENNReal.toReal_one]

theorem measureReal_gaussian_Icc {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 1).real (Set.Icc (-z) z) = 2 * cdf (gaussianReal 0 1) z - 1 := by
  have := nullSingletonClass_gaussianReal (μ:=0) one_ne_zero
  have h : (gaussianReal 0 1).real (Set.Icc (-z) z)
    = cdf (gaussianReal 0 1) (z) - cdf (gaussianReal 0 1) (-z) := by
      simp_rw [cdf_eq_real, eq_sub_iff_add_eq]
      rw [← measureReal_congr Iio_ae_eq_Iic]
      rw [← measureReal_union (by grind) (by measurability)]
      have h': Set.Icc (-z) z ∪ Set.Iio (-z) = Set.Iic z := by
        grind
      rw [h']
  rw [h, cdf_gaussian_neg]
  ring

theorem continuous_cdf [IsProbabilityMeasure μ] [NullSingletonClass μ] : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · rw [← continuousWithinAt_Iio_iff_Iic]
    rw [(monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq]
    have h := StieltjesFunction.measure_singleton (f:= cdf μ) x
    rw [measure_cdf, (Set.toFinite {x}).measure_zero, ENNReal.zero_eq_ofReal] at h
    rw [sub_nonpos] at h
    have h' := (monotone_cdf μ).leftLim_le (le_refl x)
    exact eq_of_le_of_ge  h' h
  · exact (cdf μ).right_continuous x

theorem exists_critical_value {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ z, 0 < z ∧ (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α := by
  have := nullSingletonClass_gaussianReal (μ:=0) one_ne_zero
  suffices ∃ z, 0 < z ∧ 2 * cdf (gaussianReal 0 1) z - 1 = 1 - α by
    obtain ⟨z, hz, hcdf⟩ := this
    exact ⟨z, hz, (measureReal_gaussian_Icc hz.le).trans hcdf⟩
  have ha: 0 < (2 - α) / 2 ∧ (2 - α) / 2 < 1 := by grind
  obtain ⟨z, hz, hzz⟩ := isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp)
    (continuous_cdf (μ:=gaussianReal 0 1)).continuousOn
    (tendsto_cdf_atBot (gaussianReal 0 1)) (tendsto_cdf_atTop (gaussianReal 0 1)) ha
  use z
  constructor
  · have hcdf0 : cdf (gaussianReal 0 1) 0 = 0.5 := by
      have h' := cdf_gaussian_neg 0
      grind
    have ha' : cdf (gaussianReal 0 1) 0 < (cdf (gaussianReal 0 1)) z := by grind
    exact (monotone_cdf _).reflect_lt ha'
  · grind

theorem abs_studentized_le_iff {x m s z : ℝ} {n : ℕ} (hn : n ≠ 0) (hs : 0 < s) :
    |√n * (x - m) / s| ≤ z ↔ m ∈ Set.Icc (x - z * s / √n) (x + z * s / √n) := by
  have hn: √n > 0 := Real.sqrt_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have h: x - z * s / √↑n ≤ m ↔ √n * (x - m) / s ≤ z := by
    rw [sub_le_comm, le_div_iff₀ hn, mul_comm, div_le_iff₀ hs]
  have h': m ≤ x + z * s / √↑n ↔ -(√n * (x - m) / s) ≤ z := by
    rw [neg_le, le_div_iff₀ (RCLike.ofReal_pos.mp hs), mul_comm (a:=√↑n), ← div_le_iff₀ hn]
    grind
  simp only [Set.mem_Icc]
  rw [h, h', ← abs_le']

theorem tendsto_measureReal_sampleStd_eq_zero [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ)
    (hv : Var[id; μ] ≠ 0) :
    Tendsto (fun n ↦ P.real {ω | sampleStd X n ω = 0}) atTop (𝓝 0) := by
  have hdistr := tendstoInDistribution_of_ae_tendsto (fun i => by fun_prop)
    aemeasurable_const (sampleStd_tendsto_ae hX hXi hL2)
  have hnull : (Measure.map (fun ω ↦ √Var[id; μ]) P).real {0} = 0 := by
    rw [Measure.map_const]
    simp [hv]
  have hfnull :(Measure.map (fun ω ↦ √Var[id; μ]) P) (frontier {0}) = 0 := by
    rw [isClosed_singleton.frontier_eq]
    simp [hv]
  have hset := tendsto_measureReal_preimage (s:={0})  hdistr (by measurability) hfnull
  rw [← map_measureReal_apply_of_aemeasurable (by measurability) (by measurability), hnull] at hset
  exact hset

theorem tendsto_coverage [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ)
    (hv : Var[id; μ] ≠ 0) {α z : ℝ} (hz0 : 0 < z)
    (hz : (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∫ x, x ∂μ ∈
      Set.Icc (sampleMean X n ω - z * sampleStd X n ω / √n)
        (sampleMean X n ω + z * sampleStd X n ω / √n)}) atTop (𝓝 (1 - α)) := by
  set X' := fun (n:ℕ) => fun ω =>
    √↑n * (sampleMean X n ω - ∫ (x : ℝ), x ∂μ) / sampleStd X n ω
  have h: ∀ n, ∀ ω,  0 < n → 0 < sampleStd X n ω →  ((∫ (x : ℝ), x ∂μ ∈
    Set.Icc (sampleMean X n ω - z * sampleStd X n ω / √↑n)
    (sampleMean X n ω + z * sampleStd X n ω / √↑n)) ↔ |X' n ω| ≤ z) := by
      intro n ω hn hω
      rw [abs_studentized_le_iff (hn.ne_bot) hω]
  have hbad0 := tendsto_measureReal_sampleStd_eq_zero hX hXi hL2 hv
  have hdistr := clt_studentized hX hXi hL2 hv (HasLaw.id)
  have hset := tendsto_measureReal_abs_le (HasLaw.id) hdistr z
  rw [← hz]
  have hupper := hset.add hbad0
  have hlower := hset.sub hbad0
  rw [add_zero] at hupper
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
      ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_le_iff_le_add]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases hstd : sampleStd X n ω = 0
    · exact Or.inr hstd
    · have hstd' : sampleStd X n ω > 0 := by positivity
      have helper := (h n ω hn hstd').mpr hω
      exact Or.inl helper
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases hstd : sampleStd X n ω = 0
    · exact Or.inr hstd
    · have hstd' : sampleStd X n ω > 0 := by positivity
      have helper := (h n ω hn hstd').mp hω
      exact Or.inl helper

end Practice.Sheet6
