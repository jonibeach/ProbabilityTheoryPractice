import Mathlib

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal

namespace Practice.Sheet3

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'}

theorem charFun_eq_integral_of_hasLaw {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) (t : ℝ) :
    charFun μ t = ∫ ω, cexp (t * X ω * I) ∂P := by
  rw [charFun_apply_real]
  rw [← hX.integral_comp (by fun_prop)]
  rfl

theorem norm_charFun_le_one' {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    ‖charFun μ t‖ ≤ 1 := by
  calc ‖charFun μ t‖ = ‖∫ (x : ℝ), cexp (t * x * I) ∂μ‖ := by rw [charFun_apply_real]
    _ <= ∫ x, ‖ cexp (↑t * ↑x * I)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, 1 ∂μ := by 
      congr with x
      rw [Complex.norm_exp]
      simp
    _ = μ.real Set.univ := by simp
    _ = 1 := probReal_univ


theorem charFun_map_affine {X : Ω → ℝ} (hX : AEMeasurable X P) (a b t : ℝ) :
    charFun (P.map (fun ω ↦ a * X ω + b)) t =
      cexp (t * b * I) * charFun (P.map X) (a * t) := by
  simp_rw [charFun_apply_real, ← integral_const_mul]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map hX (by fun_prop)]
  congr with ω
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem charFun_map_add_of_indepFun [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (t : ℝ) :
    charFun (P.map (X + Y)) t = charFun (P.map X) t * charFun (P.map Y) t := by
  rw [charFun_apply_real, charFun_apply_real, charFun_apply_real, 
  integral_map (by fun_prop) (by fun_prop), integral_map hX (by fun_prop), 
  integral_map hY (by fun_prop)]
  rw [← hXY.integral_fun_comp_mul_comp (f := (fun y: ℝ => cexp (↑t * ↑y * I))) 
    (g := (fun y: ℝ => cexp (↑t * ↑y * I))) hX hY (by fun_prop) (by fun_prop)]
  congr with ω
  rw [← exp_add]
  congr 1
  rw [Pi.add_apply]
  push_cast
  ring

theorem charFun_map_sum_range_of_iid {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) (t : ℝ) :
    charFun (P.map (∑ k ∈ Finset.range n, X k)) t = charFun (P.map (X 0)) t ^ n := by
  have := hindep.isProbabilityMeasure
  induction n with
  | zero => 
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    simp
  | succ n hn =>
    rw [Finset.sum_range_succ]
    rw [charFun_map_add_of_indepFun _ (hident n).aemeasurable_fst _]
    · rw [hn, (hident n).map_eq, pow_succ]
    · exact Finset.aemeasurable_sum _ fun i hi => (hident i).aemeasurable_fst
    · exact hindep.indepFun_sum_range_succ₀ (fun i => (hident i).aemeasurable_fst) n

theorem hasLaw_of_charFun_eq [IsFiniteMeasure P] {X : Ω → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hX : AEMeasurable X P) (h : ∀ t, charFun (P.map X) t = charFun μ t) :
    HasLaw X μ P := by
  constructor
  · exact hX
  · exact Measure.ext_of_charFun (funext h)

theorem hasLaw_add_gaussian_of_charFun [IsProbabilityMeasure P] {X Y : Ω → ℝ} {m₁ m₂ : ℝ}
    {v₁ v₂ : ℝ≥0} (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (X + Y) (gaussianReal (m₁ + m₂) (v₁ + v₂)) P := by
  apply hasLaw_of_charFun_eq
  · exact hX.aemeasurable.add hY.aemeasurable
  · intro t
    rw [charFun_map_add_of_indepFun hX.aemeasurable hY.aemeasurable hXY, hX.map_eq, hY.map_eq]
    repeat rw [charFun_gaussianReal]
    rw [← exp_add]
    congr 1
    push_cast
    ring

theorem tendstoInDistribution_iff_charFun [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' ↔
      ∀ t, Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop (𝓝 (charFun (P'.map Z) t)) := by
  constructor
  · intro h t
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto t
  · intro h
    refine ⟨hX, hZ, ?_⟩
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr h

theorem tendstoInDistribution_gaussian [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {m₀ : ℝ} {v₀ : ℝ≥0}
    (hX : ∀ n, HasLaw (X n) (gaussianReal (m n) (v n)) P)
    (hZ : HasLaw Z (gaussianReal m₀ v₀) P')
    (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' := by
  rw [tendstoInDistribution_iff_charFun (fun i => (hX i).aemeasurable) hZ.aemeasurable]
  intro t
  simp_rw [fun i => (hX i).map_eq, hZ.map_eq, charFun_gaussianReal, exp_sub]
  have hm': Tendsto (fun n ↦ cexp (↑t * ↑(m n) * I)) atTop (𝓝 (cexp (↑t * ↑m₀ * I))) := by
    refine (continuous_exp.tendsto _).comp ?_
    refine Tendsto.mul_const I ?_
    apply Tendsto.const_mul _
    refine (continuous_ofReal.tendsto _).comp ?_
    exact hm
  have hv': Tendsto (fun n  ↦ exp (↑↑(v n) * ↑t ^ 2 / 2)) atTop (𝓝 (cexp (↑↑v₀ * ↑t ^ 2 / 2))):= by
    refine (continuous_exp.tendsto _).comp ?_
    refine Tendsto.mul_const _ ?_
    refine Tendsto.mul_const _ ?_
    refine (continuous_ofReal.tendsto _).comp ?_
    refine (NNReal.continuous_coe.tendsto _).comp ?_
    exact hv
  exact Tendsto.div hm' hv' (exp_ne_zero _)

theorem tendstoInDistribution_add_of_indepFun [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {Z W : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hYW : TendstoInDistribution Y atTop W (fun _ ↦ P) P')
    (hXY : ∀ n, X n ⟂ᵢ[P] Y n) (hZW : Z ⟂ᵢ[P'] W) :
    TendstoInDistribution (fun n ↦ X n + Y n) atTop (Z + W) (fun _ ↦ P) P' := by
  rw [tendstoInDistribution_iff_charFun 
    (fun i => (hXZ.forall_aemeasurable i).add (hYW.forall_aemeasurable i)) 
    (hXZ.aemeasurable_limit.add hYW.aemeasurable_limit)]
  intro t
  simp_rw [fun i => charFun_map_add_of_indepFun (hXZ.forall_aemeasurable i) 
    (hYW.forall_aemeasurable i) (hXY i)]
  rw [charFun_map_add_of_indepFun hXZ.aemeasurable_limit hYW.aemeasurable_limit hZW]
  have h:= 
    (tendstoInDistribution_iff_charFun hXZ.forall_aemeasurable hXZ.aemeasurable_limit).mp hXZ t
  have h':= 
    (tendstoInDistribution_iff_charFun hYW.forall_aemeasurable hYW.aemeasurable_limit).mp hYW t
  exact h.mul h'
  
end Practice.Sheet3
