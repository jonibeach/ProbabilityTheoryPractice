import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Practice.Sheet4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

theorem sampleMean_tendsto_ae (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P)
    (hint : Integrable id μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (𝓝 (∫ x, x ∂μ)) := by
  have h := strong_law_ae_real X ((hX 0).integrable hint) (fun _ _ h => hXi.indepFun h)
    (fun i => (hX i ).identDistrib (hX 0))
  rw [← (hX 0).map_eq]
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact h

theorem sampleMean_tendstoInMeasure [IsProbabilityMeasure P] (hX : ∀ i, HasLaw (X i) μ P)
    (hXi : iIndepFun X P) (hint : Integrable id μ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (fun _ ↦ ∫ x, x ∂μ) := by
  have h := sampleMean_tendsto_ae hX hXi hint
  have h' := fun i => ((hX i).integrable hint).aestronglyMeasurable
  exact tendstoInMeasure_of_tendsto_ae (by fun_prop) h

theorem sampleMean_comp_tendsto_ae {g : ℝ → ℝ} (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P)
    (hg : Measurable g) (hint : Integrable g μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, g (X i ω)) / n) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
  have h: ∀ i, HasLaw (g ∘ X i) (μ.map g) P := by
    intro i
    constructor
    · exact hg.comp_aemeasurable (hX i).aemeasurable
    · rw [← (hX i).map_eq,
        AEMeasurable.map_map_of_aemeasurable (hg.aemeasurable) (hX i).aemeasurable]
  have hint' := (integrable_map_measure (μ:=μ) aestronglyMeasurable_id hg.aemeasurable).mpr
    (by fun_prop)
  have h' := sampleMean_tendsto_ae h (hXi.comp (fun _ => g) (fun _ => hg)) hint'
  simp only [Function.comp_apply] at h'
  rw [integral_map (by fun_prop) (by fun_prop)] at h'
  exact h'

theorem sampleSecondMoment_tendsto_ae (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P)
    (hL2 : MemLp id 2 μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω ^ 2) / n) atTop
      (𝓝 (∫ x, x ^ 2 ∂μ)) := by
  exact sampleMean_comp_tendsto_ae hX hXi (by fun_prop) hL2.integrable_sq

theorem sampleVariance_eq (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (x i - (∑ j ∈ Finset.range n, x j) / n) ^ 2) / n =
      (∑ i ∈ Finset.range n, x i ^ 2) / n - ((∑ i ∈ Finset.range n, x i) / n) ^ 2 := by
   by_cases h: n = 0
   · rw [h]
     simp
   · set m := (∑ j ∈ Finset.range n, x j) / ↑n with hm
     simp_rw [fun i => (sub_sq (x i) m)]
     rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
     simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
     rw [← Finset.sum_mul, ← Finset.mul_sum]
     rw [hm]
     field_simp
     ring_nf

theorem sampleVariance_tendsto_ae [IsProbabilityMeasure μ] (hX : ∀ i, HasLaw (X i) μ P)
    (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, (X i ω - (∑ j ∈ Finset.range n, X j ω) / n) ^ 2) / n) atTop
      (𝓝 Var[id; μ]) := by
  simp_rw [fun n ω => sampleVariance_eq (fun i => X i ω) n]
  rw [variance_eq_sub hL2]
  filter_upwards [sampleSecondMoment_tendsto_ae hX hXi hL2,
    sampleMean_tendsto_ae hX hXi (hL2.integrable one_le_two)] with ω h1 h2
  exact h1.sub (h2.pow 2)

theorem sampleVariance_sub_one_tendsto_ae [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, (X i ω - (∑ j ∈ Finset.range n, X j ω) / n) ^ 2) / (n - 1)) atTop
      (𝓝 Var[id; μ]) := by
  have hcoef: Tendsto (fun n: ℕ => (n:ℝ) / (n -1)) atTop (𝓝 1) := by
    exact tendsto_natCast_div_add_atTop _
  filter_upwards [sampleVariance_tendsto_ae hX hXi hL2] with ω hvar
  have h := hcoef.mul hvar
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  field_simp

theorem sampleStd_tendsto_ae [IsProbabilityMeasure μ] (hX : ∀ i, HasLaw (X i) μ P)
    (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      √((∑ i ∈ Finset.range n, (X i ω - (∑ j ∈ Finset.range n, X j ω) / n) ^ 2) / (n - 1))) atTop
      (𝓝 √Var[id; μ]) := by
  filter_upwards [sampleVariance_sub_one_tendsto_ae hX hXi hL2] with ω hvar
  exact hvar.sqrt

theorem empiricalCDF_tendsto_ae [IsProbabilityMeasure μ] (hX : ∀ i, HasLaw (X i) μ P)
    (hXi : iIndepFun X P) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)) / n) atTop
      (𝓝 (cdf μ x)) := by
  have h : MeasurableSet (Set.Iic x) := measurableSet_Iic
  rw [cdf_eq_real]
  have h' := sampleMean_comp_tendsto_ae (g:=fun y => (Set.Iic x).indicator (1 : ℝ → ℝ) y)
    hX hXi (by fun_prop) ((integrable_const 1).indicator h)
  simp only [measurableSet_Iic, integral_indicator_one] at h'
  exact h'

theorem empiricalCDF_tendsto_ae_rat [IsProbabilityMeasure μ] (hX : ∀ i, HasLaw (X i) μ P)
    (hXi : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ q : ℚ, Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) (X i ω)) / n) atTop
      (𝓝 (cdf μ q)) := by
  exact ae_all_iff.mpr fun q => empiricalCDF_tendsto_ae hX hXi q

end Practice.Sheet4
