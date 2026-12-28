import Mathlib

open MeasureTheory ProbabilityTheory Filter BoundedContinuousFunction
open scoped Topology

namespace Practice.Sheet2

variable {Ω Ω' Ω'' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mΩ'' : MeasurableSpace Ω''}
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {P'' : Measure Ω''} [IsProbabilityMeasure P'']
  {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}

theorem tendstoInDistribution_self {Z : Ω' → ℝ} (hZ : AEMeasurable Z P') :
    TendstoInDistribution (fun (_ : ℕ) ↦ Z) atTop Z (fun _ ↦ P') P' where
    tendsto := tendsto_const_nhds

theorem tendstoInDistribution_iff_integral (hX : ∀ n, AEMeasurable (X n) P)
    (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' ↔
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P')) := by
  have hmap : (f : ℝ →ᵇ ℝ) → ∀ n, ∫ (ω : ℝ), f ω ∂Measure.map (X n) P = ∫ (ω : Ω), f (X n ω) ∂P := by
      intro f n
      rw [integral_map]
      · exact (hX n)
      exact f.continuous.aestronglyMeasurable
  constructor
  · intro h f 
    have h' := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h.tendsto f
    simp only [Measure.coe_toProbabilityMeasure, hmap] at h'
    simp only [integral_map hZ f.continuous.aestronglyMeasurable] at h'
    exact h'
  · intro h
    constructor
    · intro i
      exact hX i
    · exact hZ
    · refine (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr ?_
      intro f 
      simp only [Measure.coe_toProbabilityMeasure, hmap]
      simp only [integral_map hZ f.continuous.aestronglyMeasurable]
      exact h f

theorem tendstoInDistribution_comp {g : ℝ → ℝ} (hg : Continuous g)
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ↦ g ∘ X n) atTop (g ∘ Z) (fun _ ↦ P) P' := by
  constructor
  · intro i
    exact hg.aemeasurable.comp_aemeasurable (h.forall_aemeasurable i)
  · exact hg.aemeasurable.comp_aemeasurable h.aemeasurable_limit
  · have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.tendsto hg
    convert h' using 2 with n
    all_goals
      apply Subtype.ext
      simp only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure]
    · exact (hg.aemeasurable.map_map_of_aemeasurable (h.forall_aemeasurable n)).symm
    · exact (hg.aemeasurable.map_map_of_aemeasurable (h.aemeasurable_limit)).symm


theorem tendstoInDistribution_affine (a b : ℝ)
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ω ↦ a * X n ω + b) atTop (fun ω ↦ a * Z ω + b)
      (fun _ ↦ P) P' := by
  exact tendstoInDistribution_comp (g := (a * · + b)) (by fun_prop) h

theorem law_unique_of_tendstoInDistribution {W : Ω'' → ℝ}
    (h₁ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (h₂ : TendstoInDistribution X atTop W (fun _ ↦ P) P'') :
    P'.map Z = P''.map W := by
  have h := tendsto_nhds_unique h₁.tendsto h₂.tendsto
  exact (Measure.toProbabilityMeasure_inj _ _).mp h

theorem tendstoInMeasure_of_ae {W : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (W ω))) :
    TendstoInMeasure P X atTop W := by
  refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist ?_ h
  intro n
  refine AEMeasurable.edist (hX n) ?_
  exact aemeasurable_of_tendsto_metrizable_ae' hX h

theorem slutsky_mul {c : ℝ} (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ c)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) atTop (fun ω ↦ Z ω * c)
      (fun _ ↦ P) P' := 
  hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun (x, y) => (x * y ))
  (by fun_prop)  hY hYm

theorem tendstoInMeasure_inv {c : ℝ} (hc : c ≠ 0)
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ c)) :
    TendstoInMeasure P (fun n ω ↦ (Y n ω)⁻¹) atTop (fun _ ↦ c⁻¹) := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  obtain ⟨σ, hσ, h''⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hc) ε hε
  have hs: ∀ i, {ω: Ω | ε ≤ dist (Y i ω)⁻¹ c⁻¹} ⊆ {ω: Ω | σ ≤ dist (Y i ω) c} := by
    intro i ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    contrapose hω
    push Not at hω
    push Not
    exact h'' hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds) 
    (hY σ hσ) (zero_le) (fun i => measure_mono (hs i))

theorem slutsky_div {c : ℝ} (hc : c ≠ 0)
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ c)) (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n ω ↦ X n ω / Y n ω) atTop (fun ω ↦ Z ω / c)
      (fun _ ↦ P) P' := by
  simp only [div_eq_mul_inv]
  refine slutsky_mul hXZ (tendstoInMeasure_inv hc hY) fun n => (hYm n).inv

theorem tendstoInMeasure_of_tendstoInDistribution_const {c : ℝ}
    (h : TendstoInDistribution X atTop (fun _ : Ω' ↦ c) (fun _ ↦ P) P') :
    TendstoInMeasure P X atTop (fun _ ↦ c) := by
  intro ε hε
  simp only
  have hclosed: IsClosed {x | ε <= edist x c } := by
    refine isClosed_le ?_ ?_
    · exact continuous_const
    fun_prop
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hclosed
  simp only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toMeasure_map, 
  Measure.coe_toProbabilityMeasure, Measure.map_const, measure_univ, one_smul, 
  Measure.dirac_apply] at hlimsup
  have h' : limsup (fun i ↦ (Measure.map (X i) P) {x | ε ≤ edist x c}) atTop ≤ 0 := by
    refine hlimsup.trans ?_
    apply le_of_eq
    apply Set.indicator_of_notMem
    simp only [Set.mem_ofPred_eq, edist_self, nonpos_iff_eq_zero]
    exact ne_zero_of_lt hε
  conv at h' =>
    enter [1, 1, i]
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) (hclosed.measurableSet)]
    rw [Set.preimage_ofPred_eq]
  refine tendsto_of_le_liminf_of_limsup_le bot_le ?_
  exact h'

end Practice.Sheet2
