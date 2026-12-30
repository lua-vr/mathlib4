/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Topology.Order.CountableSeparating

/-!
# Radon-Nikodym derivative of invariant measures

Given two invariant measures of a self-map, the first of them finite,
we prove that its singular part, its absolutely continuous part,
and its Radon-Nikodym derivative with respect to the second one are invariant too.

## Notes

The same results hold if the second measure is finite and the first one is σ-finite,
but this is not formalized.
They can fail if both measures are infinite, see `Counterexamples/RadonNikodymInvariant.lean`.
-/

public section

open MeasureTheory Measure Set

variable {X : Type*} {m : MeasurableSpace X} {μ ν : Measure X} [IsFiniteMeasure μ]

namespace MeasureTheory.MeasurePreserving

/-- The singular part of a finite invariant measure of a self-map
with respect to another invariant measure is an invariant measure. -/
protected theorem singularPart {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν) :
    MeasurePreserving f (μ.singularPart ν) (μ.singularPart ν) := by
  by_cases h : μ.HaveLebesgueDecomposition ν
  swap
  · exact ⟨hfμ.measurable, by simp [singularPart_of_not_haveLebesgueDecomposition h]⟩
  rcases (μ.mutuallySingular_singularPart ν).symm with ⟨s, hsm, hνs, hμs⟩
  convert hfμ.restrict_preimage hsm using 1
  · refine singularPart_eq_restrict ?_ (hfν.preimage_null hνs)
    rw [← mem_ae_iff, ← Filter.eventuallyEqSet_univ,
      ae_eq_univ_iff_measure_eq (hfμ.measurable hsm).nullMeasurableSet]
    calc
      μ.singularPart ν (f ⁻¹' s) = (ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν) (f ⁻¹' s) := by
        rw [← hfν.measure_preimage hsm.nullMeasurableSet] at hνs
        rw [add_apply, withDensity_absolutelyContinuous _ _ hνs, zero_add]
      _ = (ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν) s := by
        rw [rnDeriv_add_singularPart, hfμ.measure_preimage hsm.nullMeasurableSet]
      _ = μ.singularPart ν s := by
        rw [add_apply, withDensity_absolutelyContinuous _ _ hνs, zero_add]
      _ = μ.singularPart ν univ := by
        rw [← measure_add_measure_compl hsm, hμs, add_zero]
  · exact singularPart_eq_restrict hμs hνs

/-- The absolutely continuous part of a finite invariant measure of a self-map
with respect to another invariant measure is an invariant measure. -/
protected theorem withDensity_rnDeriv {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν) :
    MeasurePreserving f (ν.withDensity (μ.rnDeriv ν)) (ν.withDensity (μ.rnDeriv ν)) := by
  by_cases h : μ.HaveLebesgueDecomposition ν
  swap
  · exact ⟨hfμ.measurable, by simp [rnDeriv_of_not_haveLebesgueDecomposition h]⟩
  use hfμ.measurable
  ext s hs
  rw [← ENNReal.add_left_inj (measure_ne_top (μ.singularPart ν) s), map_apply hfμ.measurable hs,
    ← add_apply, rnDeriv_add_singularPart,
    ← (hfμ.singularPart hfν).measure_preimage hs.nullMeasurableSet, ← add_apply,
    rnDeriv_add_singularPart, hfμ.measure_preimage hs.nullMeasurableSet]

/-- The Radon-Nikodym derivative of a finite invariant measure of a self-map `f`
with respect to another invariant measure of `f` is a.e. invariant under `f`. -/
theorem rnDeriv_comp_aeEq {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν) :
    μ.rnDeriv ν ∘ f =ᵐ[ν] μ.rnDeriv ν := by
  replace hfμ := hfμ.withDensity_rnDeriv hfν
  set μ' := ν.withDensity (μ.rnDeriv ν)
  refine .of_forall_eventually_lt_iff fun c ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  set s := {a | μ.rnDeriv ν a < c}
  have hsm : MeasurableSet s := measurable_rnDeriv _ _ measurableSet_Iio
  have hνs : ν sᶜ ≠ ⊤ := by
    have : c * ν {a | c ≤ μ.rnDeriv ν a} < ⊤ := by
      grw [mul_meas_ge_le_lintegral (by fun_prop), lintegral_rnDeriv_lt_top]
    simpa [s, compl_ofPred] using (ENNReal.lt_top_of_mul_ne_top_right this.ne hc).ne
  have hμ_sdiff : μ' (f ⁻¹' s \ s) = μ' (s \ f ⁻¹' s) :=
    measure_sdiff_symm (hfμ.measurable hsm).nullMeasurableSet hsm.nullMeasurableSet
      (hfμ.measure_preimage hsm.nullMeasurableSet) (by finiteness)
  have hν_sdiff : ν (f ⁻¹' s \ s) = ν (s \ f ⁻¹' s) := by
    simpa only [preimage_compl, compl_sdiff_compl] using (measure_sdiff_symm
      (hfν.measurable hsm.compl).nullMeasurableSet hsm.compl.nullMeasurableSet
      (hfν.measure_preimage hsm.compl.nullMeasurableSet) (by finiteness)).symm
  suffices f ⁻¹' s =ᵐ[ν] s from this.mem_iff
  suffices ν (f ⁻¹' s \ s) = 0 from (ae_subset.mpr this).antisymm (ae_subset.mpr <| hν_sdiff ▸ this)
  contrapose! hμ_sdiff with h₀
  apply ne_of_gt
  have hsm_sdiff : MeasurableSet (s \ f ⁻¹' s) := hsm.diff (hfν.measurable hsm)
  calc
    μ' (s \ f ⁻¹' s) = ∫⁻ a in s \ f ⁻¹' s, μ.rnDeriv ν a ∂ν := withDensity_apply _ hsm_sdiff
    _ < ∫⁻ _ in s \ f ⁻¹' s, c ∂ν := by
      apply setLIntegral_strict_mono hsm_sdiff (hν_sdiff ▸ h₀) measurable_const
      · rw [← withDensity_apply _ hsm_sdiff]
        finiteness
      · exact .of_forall fun x hx ↦ hx.1
    _ = ∫⁻ _ in f ⁻¹' s \ s, c ∂ν := by simp [hν_sdiff]
    _ ≤ ∫⁻ a in f ⁻¹' s \ s, μ.rnDeriv ν a ∂ν :=
      setLIntegral_mono (by fun_prop) (fun x hx ↦ not_lt.mp hx.2)
    _ ≤ μ' (f ⁻¹' s \ s) := withDensity_apply_le _ _

end MeasureTheory.MeasurePreserving
