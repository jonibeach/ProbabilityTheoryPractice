import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace Practice.Sheet1

variable {Ω Ω' 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {P : Measure Ω} {P' : Measure Ω'} {μ : Measure 𝓧} {ν : Measure 𝓨}

theorem hasLaw_measure_preimage {X : Ω → 𝓧} (hX : HasLaw X μ P) {s : Set 𝓧}
    (hs : MeasurableSet s) :
    P (X ⁻¹' s) = μ s := by
  rw [← hX.map_eq]
  refine (Measure.map_apply₀ ?_ ?_).symm
  · exact hX.aemeasurable
  exact MeasurableSet.nullMeasurableSet hs

theorem isProbabilityMeasure_of_hasLaw [IsProbabilityMeasure P] {X : Ω → 𝓧}
    (hX : HasLaw X μ P) :
    IsProbabilityMeasure μ := by
  rw [← hX.map_eq]
  infer_instance

theorem hasLaw_comp' {X : Ω → 𝓧} {f : 𝓧 → 𝓨} (hf : HasLaw f ν μ) (hX : HasLaw X μ P) :
    HasLaw (f ∘ X) ν P := by
  -- exact HasLaw.comp hf hX
  have h: AEMeasurable f (Measure.map X P) := by
    rw [hX.map_eq]
    exact hf.aemeasurable
  constructor
  · exact h.comp_aemeasurable hX.aemeasurable
  have h' := h.map_map_of_aemeasurable hX.aemeasurable
  rw [hX.map_eq, hf.map_eq] at  h'
  exact h'.symm

theorem identDistrib_of_hasLaw {X : Ω → 𝓧} {Y : Ω' → 𝓧} (hX : HasLaw X μ P)
    (hY : HasLaw Y μ P') :
    IdentDistrib X Y P P' := by
  constructor
  · exact hX.aemeasurable
  · exact hY.aemeasurable
  · rw [hY.map_eq, hX.map_eq]

theorem integral_comp_eq_of_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} (h : IdentDistrib X Y P P')
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω, f (X ω) ∂P = ∫ ω, f (Y ω) ∂P' := by
  have h' := h.comp (hf.measurable)
  exact h'.integral_eq

theorem variance_eq_of_hasLaw {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) :
    Var[X; P] = Var[id; μ] := by
  rw [← hX.map_eq]
  rw [variance_map aemeasurable_id hX.aemeasurable]
  rfl

theorem hasLaw_standardize {X : Ω → ℝ} {m : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0)
    (hX : HasLaw X (gaussianReal m (σ ^ 2)) P) :
    HasLaw (fun ω ↦ (X ω - m) / σ) (gaussianReal 0 1) P := by
  have h1 := gaussianReal_sub_const hX m
  have h2 := gaussianReal_div_const h1 σ
  convert h2 using 2
  · simp
  · ext; simp [hσ]

theorem hasLaw_add_gaussian {X Y : Ω → ℝ} {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (X + Y) (gaussianReal (m₁ + m₂) (v₁ + v₂)) P := by
  have h := hXY.hasLaw_add hX hY
  rw [gaussianReal_conv_gaussianReal] at h
  exact h

theorem variance_sum_range_of_iid [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (n : ℕ) :
    Var[∑ k ∈ Finset.range n, X k; P] = n * Var[X 0; P] := by
  have h1: ∀ i ∈ Finset.range n, MemLp (X i) 2 P := by
    intro i hi
    exact (hident i).memLp_iff.mpr hL2
  have h2: Set.Pairwise ↑(Finset.range n) fun i j => X i ⟂ᵢ[P] X j := by
    intro _ _ _ _ hxy
    exact hindep.indepFun hxy
  have h3: ∀ i, Var[X i; P] = Var[X 0; P] := by
    intro i
    exact IdentDistrib.variance_eq (hident i)
  rw [IndepFun.variance_sum h1 h2]
  rw [Finset.sum_congr rfl fun x hx =>  h3 x]
  rw [Finset.sum_const]
  simp

theorem variance_sampleMean [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) {n : ℕ} (hn : n ≠ 0) :
    Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω; P] = Var[X 0; P] / n := by
  rw [variance_const_mul]
  rw [← Finset.sum_fn]
  rw [variance_sum_range_of_iid hindep hident hL2]
  field_simp

end Practice.Sheet1
