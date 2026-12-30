/-
Copyright (c) 2026 Lua Viana Reis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon-Nikodym derivative of σ-finite invariant measures

Let `μ` and `ν` be invariant measures of a self-map. If `μ` is finite, then its singular part,
its absolutely continuous part and its Radon-Nikodym derivative with respect to `ν` are invariant
too, see `Mathlib/Dynamics/Ergodic/RadonNikodym.lean`.
We show that all three statements can fail if `μ` is only σ-finite.

The self-map moves every point one step to the right on two branches that merge at `(0, false)`:
```
⋯ → (-2, false) → (-1, false) ↘
                                (0, false) → (1, false) → ⋯
⋯ → (-2, true)  → (-1, true)  ↗
```
The measure `ν` is the counting measure on the path through the upper branch,
and `μ` is the sum of `ν` and the counting measure on the path through the lower branch.
-/

public section

open MeasureTheory Measure Set Function

namespace Counterexample.RadonNikodymInvariant

/-- The shift to the right on two branches that merge at `(0, false)`.
The points `(n, true)` with `0 ≤ n` play no role. -/
@[expose] def shift (x : ℤ × Bool) : ℤ × Bool := (x.fst + 1, x.snd && decide (x.fst + 1 < 0))

/-- The path through the upper branch. -/
@[expose] def path₁ (n : ℤ) : ℤ × Bool := (n, false)

/-- The path through the lower branch. -/
@[expose] def path₂ (n : ℤ) : ℤ × Bool := (n, decide (n < 0))

/-- The counting measure on the upper path. -/
@[expose] noncomputable def ν : Measure (ℤ × Bool) := count.map path₁

/-- The sum of the counting measures on both paths. -/
@[expose] noncomputable def μ : Measure (ℤ × Bool) := ν + count.map path₂

lemma path₁_injective : Injective path₁ := by simp [Injective, path₁]

lemma path₂_injective : Injective path₂ := by simp +contextual [Injective, path₂]

lemma measurePreserving_map_count {g : ℤ → ℤ × Bool} (hg : Semiconj g (· + 1) shift) :
    MeasurePreserving shift (count.map g) (count.map g) :=
  (Measurable.of_discrete.measurePreserving count).of_semiconj
    (measurePreserving_add_right count 1) hg (by fun_prop)

lemma measurePreserving_ν : MeasurePreserving shift ν ν := by
  apply measurePreserving_map_count
  simp [Semiconj, path₁, shift]

lemma measurePreserving_μ : MeasurePreserving shift μ μ := by
  apply measurePreserving_ν.add_measure (measurePreserving_map_count fun n ↦ ?_)
  simp only [path₂, shift, Prod.mk.injEq]
  grind

instance : SigmaFinite ν := sigmaFinite_of_le count (path₁_injective.map_count_le .of_discrete)

instance : SigmaFinite μ := by
  have : SigmaFinite (count.map path₂) :=
    sigmaFinite_of_le count (path₂_injective.map_count_le .of_discrete)
  unfold μ
  infer_instance

lemma preimage_shift : shift ⁻¹' {(0, false)} = {(-1, false), (-1, true)} := by
  ext ⟨n, b⟩
  cases b <;> simp [shift] <;> grind

lemma ν_singleton (n : ℤ) (b : Bool) : ν {(n, b)} = if b then 0 else 1 := by
  have : path₁ ⁻¹' {(n, b)} = if b then ∅ else {n} := by grind [path₁]
  rw [ν, map_apply .of_discrete .of_discrete, this]
  split_ifs <;> simp

lemma μ_singleton (n : ℤ) (b : Bool) :
    μ {(n, b)} = (if b then 0 else 1) + if b = decide (n < 0) then 1 else 0 := by
  have : path₂ ⁻¹' {(n, b)} = if b = decide (n < 0) then {n} else ∅ := by grind [path₂]
  rw [μ, add_apply, ν_singleton, map_apply .of_discrete .of_discrete, this]
  congr 1
  split_ifs <;> simp

lemma singularPart_singleton_false (n : ℤ) : μ.singularPart ν {(n, false)} = 0 := by
  obtain ⟨s, -, hμs, hνs⟩ := mutuallySingular_singularPart μ ν
  by_cases h : (n, false) ∈ s
  · exact measure_mono_null (by simpa) hμs
  · have : ν {(n, false)} = 0 := measure_mono_null (by simpa) hνs
    simp [ν_singleton] at this

lemma withDensity_rnDeriv_singleton_false (n : ℤ) :
    ν.withDensity (μ.rnDeriv ν) {(n, false)} = μ {(n, false)} := by
  conv_rhs =>
    rw [← rnDeriv_add_singularPart μ ν, add_apply, singularPart_singleton_false, add_zero]

lemma withDensity_rnDeriv_singleton_true (n : ℤ) :
    ν.withDensity (μ.rnDeriv ν) {(n, true)} = 0 := by
  apply withDensity_absolutelyContinuous
  simp [ν_singleton]

lemma rnDeriv_mk_false (n : ℤ) : μ.rnDeriv ν (n, false) = μ {(n, false)} := by
  simp [← withDensity_rnDeriv_singleton_false, withDensity_apply, ν_singleton]

theorem not_measurePreserving_singularPart :
    ¬ MeasurePreserving shift (μ.singularPart ν) (μ.singularPart ν) := by
  intro h
  have h₀ : μ.singularPart ν {(-1, true)} = 0 :=
    measure_mono_null (by simp [preimage_shift]) (h.preimage_null (singularPart_singleton_false 0))
  have h₁ : μ {(-1, true)} = 0 := by
    rw [← rnDeriv_add_singularPart μ ν, add_apply, withDensity_rnDeriv_singleton_true, h₀,
      add_zero]
  simp [μ_singleton] at h₁

theorem not_measurePreserving_withDensity_rnDeriv :
    ¬ MeasurePreserving shift (ν.withDensity (μ.rnDeriv ν)) (ν.withDensity (μ.rnDeriv ν)) := by
  intro h
  have := h.measure_preimage (s := {(0, false)}) (by measurability)
  rw [preimage_shift, insert_eq, measure_union (by simp) .of_discrete] at this
  simp only [withDensity_rnDeriv_singleton_true, withDensity_rnDeriv_singleton_false] at this
  norm_num [μ_singleton] at this

theorem not_rnDeriv_comp_aeEq : ¬ μ.rnDeriv ν ∘ shift =ᵐ[ν] μ.rnDeriv ν := by
  intro h
  have := ae_iff_of_countable.mp h (-1, false) (by simp [ν_singleton])
  norm_num [shift, rnDeriv_mk_false, μ_singleton] at this

end Counterexample.RadonNikodymInvariant
