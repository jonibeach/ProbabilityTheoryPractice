import Mathlib
import ProbabilityTheoryPractice.Practice.Sheet1Laws
import ProbabilityTheoryPractice.Practice.Sheet2Distribution
import ProbabilityTheoryPractice.Practice.Sheet3CharFun
import ProbabilityTheoryPractice.Practice.Sheet4Consistency

open MeasureTheory ProbabilityTheory Filter Complex Asymptotics
open scoped Topology NNReal
open Practice.Sheet1 Practice.Sheet2 Practice.Sheet3 Practice.Sheet4

namespace Practice.Sheet5

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}

theorem charFun_map_sum_div_sqrt (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P)
    (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / √n)) t =
      charFun μ (t / √n) ^ n := by
  simp_rw [div_eq_mul_inv, mul_comm]
  rw [charFun_map_mul_comp (f:= fun ω => (∑ i ∈ Finset.range n, X i ω)) (by fun_prop)]
  rw [← Finset.sum_fn]
  rw [charFun_map_sum_range_of_iid hXi (fun i => (hX i).identDistrib (hX 0)) n _]
  rw [(hX 0).map_eq, mul_comm]

theorem tendsto_div_sqrt_atTop (t : ℝ) :
    Tendsto (fun n : ℕ ↦ t / √n) atTop (𝓝 0) := by
  refine Tendsto.const_div_atTop (g:= fun n: ℕ => √n) ?_ t
  exact (Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop

theorem charFun_div_sqrt_isLittleO [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) (t : ℝ) :
    (fun n : ℕ ↦ charFun μ (t / √n) - (1 - (t / √n : ℝ) ^ 2 / 2))
      =o[atTop] fun n : ℕ ↦ (t / √n) ^ 2 := by
  have h := taylor_charFun_two (P := μ) (X := id) aemeasurable_id h0 h1
  rw [Measure.map_id] at h
  refine h.comp_tendsto ?_
  exact tendsto_div_sqrt_atTop t

theorem tendsto_charFun_div_sqrt_pow [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun μ (t / √n) ^ n) atTop (𝓝 (cexp (-t ^ 2 / 2))) := by
  have h := charFun_div_sqrt_isLittleO h0 h1 t
  refine Complex.tendsto_pow_exp_of_isLittleO_sub_add_div (-t ^ 2 / 2) ?_
  have hsq_sqrt: ∀ n: ℕ, (t / ↑√↑n) ^ 2 = t^2 / ↑n := by
    intro n
    rw [div_pow]
    rw [Real.sq_sqrt]
    exact n.cast_nonneg
  have h' : ∀ n: ℕ, charFun μ (t / √↑n) - (1 + -↑t ^ 2 / 2 / ↑n)
    = charFun μ (t / √↑n) - (1 - ↑(t / √↑n) ^ 2 / 2) := by
      intro n
      simp only [sub_right_inj]
      simp only [← ofReal_pow]
      rw [hsq_sqrt]
      push_cast
      ring
  simp_rw [h']
  simp only [← ofReal_pow, hsq_sqrt] at h ⊢
  refine IsLittleO.of_const_mul_right (c:= t^2) ?_
  simp only [one_div, ← div_eq_mul_inv]
  rw [← isLittleO_norm_right] at h
  apply IsLittleO.of_norm_right
  convert h using 1
  simp

theorem clt_standardized [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P)
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / √n) atTop Z
      (fun _ ↦ P) P' := by
  refine (tendstoInDistribution_iff_charFun ?_ ?_).mpr ?_
  · intro n
    apply AEMeasurable.div_const
    refine Finset.aemeasurable_fun_sum (Finset.range n) ?_
    intro i hi
    exact (hX i).aemeasurable
  · exact hZ.aemeasurable
  · intro t
    rw [hZ.map_eq, charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, ofReal_one, one_mul, zero_sub]
    simp_rw [fun n => charFun_map_sum_div_sqrt hX hXi n t]
    have h' := tendsto_charFun_div_sqrt_pow h0 h1 t
    rw [← neg_div]
    exact h'

theorem integral_standardize [IsProbabilityMeasure μ] (hL2 : MemLp id 2 μ) :
    ∫ x, (x - ∫ y, y ∂μ) / √Var[id; μ] ∂μ = 0 := by
  rw [integral_div, integral_sub (f:=fun x => x) (hL2.integrable one_le_two) (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]

theorem integral_sq_standardize (hv : Var[id; μ] ≠ 0) :
    ∫ x, ((x - ∫ y, y ∂μ) / √Var[id; μ]) ^ 2 ∂μ = 1 := by
  set m := ∫ (y : ℝ), y ∂μ with hm
  have h : ∀ x, ((x - m) / √Var[id; μ]) ^ 2 =  (x - m)^2/ Var[id; μ] := by
    intro x
    rw [div_pow]
    rw [Real.sq_sqrt (variance_nonneg id μ)]
  simp_rw [h]
  rw [hm, integral_div]
  rw [← variance_eq_integral (X:= fun a => a) aemeasurable_id]
  rw [show (fun a => a) = id from rfl]
  rw [div_self_eq_one₀]
  exact hv

theorem clt [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ)
    (hv : Var[id; μ] ≠ 0) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      √n * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ x, x ∂μ) / √Var[id; μ]) atTop Z
      (fun _ ↦ P) P' := by
  let f:= fun x => ((x - ∫ y, y ∂μ) / √Var[id; μ])
  have f_ae: AEMeasurable f μ:= by fun_prop
  let X' := fun i => f ∘ (X i)
  have hX': ∀ i, HasLaw (X' i) (μ.map f) P := by
    intro i
    exact HasLaw.comp ⟨f_ae, rfl⟩ (hX i)
  have hXi': iIndepFun X' P := by
    exact hXi.comp (fun _ => f) (fun _ => by fun_prop)
  have hX'0: ∫ (x : ℝ), x ∂Measure.map f μ = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    unfold f
    exact integral_standardize hL2
  have hX'1: ∫ (x : ℝ), x ^ 2 ∂Measure.map f μ = 1 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    unfold f
    exact integral_sq_standardize hv
  have h := clt_standardized (P:=P) (P':=P') hX' hXi' hX'0 hX'1 hZ
  have h': ∀ n, ∀ ω, (∑ i ∈ Finset.range n, X' i ω) / √↑n
    = √↑n * ((∑ i ∈ Finset.range n, X i ω) / ↑n - ∫ (x : ℝ), x ∂μ) / √Var[id; μ] := by
      intro n ω
      unfold X'
      simp_rw [Function.comp_apply]
      unfold f
      rw [← Finset.sum_div]
      rw [div_right_comm]
      rw [Finset.sum_sub_distrib]
      congr 1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      grind
  simp_rw [h'] at h
  exact h

theorem sampleStd_tendstoInMeasure [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      √((∑ i ∈ Finset.range n, (X i ω - (∑ j ∈ Finset.range n, X j ω) / n) ^ 2) / (n - 1))) atTop
      (fun _ ↦ √Var[id; μ]) := by
  have h := sampleStd_tendsto_ae hX hXi hL2
  refine my_tendstoInMeasure_of_ae ?_ h
  intro n
  fun_prop

theorem clt_studentized [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure μ]
    (hX : ∀ i, HasLaw (X i) μ P) (hXi : iIndepFun X P) (hL2 : MemLp id 2 μ)
    (hv : Var[id; μ] ≠ 0) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      √n * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ x, x ∂μ) /
        √((∑ i ∈ Finset.range n, (X i ω - (∑ j ∈ Finset.range n, X j ω) / n) ^ 2) / (n - 1)))
      atTop Z (fun _ ↦ P) P' := by
    have hv' : √Var[id; μ] ≠ 0 := (Real.sqrt_ne_zero (variance_nonneg id μ)).mpr hv
    have hstd := sampleStd_tendstoInMeasure hX hXi hL2
    have hdistr := clt hX hXi hL2 hv hZ
    replace hdistr := tendstoInDistribution_comp (g:= fun x => x * √Var[id; μ]) (by fun_prop) hdistr
    simp only [Function.comp_def, div_mul_cancel₀ _ hv'] at hdistr
    have h := slutsky_div hv' hdistr hstd (fun i => by fun_prop)
    simp only [mul_div_cancel_right₀ _ hv'] at h
    exact h

end Practice.Sheet5
