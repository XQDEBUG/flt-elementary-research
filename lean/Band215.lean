import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field

/-! The radial S-limit in `en:samp-unscaled`, after the inner sample limit.
The outer division by `r` in each integral implements the measure `dr/r`. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Filter MeasureTheory Set Topology

def bandM0 (l u S r : ℝ) : ℝ :=
  min (S ^ 2 * (1 - l / r)) (S * (u / r - 1))

def bandNoise (g k h δ l u S r : ℝ) : ℝ :=
  min (g * max (bandM0 l u S r - h - δ / r) 0) (k / r)

variable {g k l u : ℝ}

/-- Each interior radius has its own threshold, which can depend on `g`. -/
theorem bandNoise_eventually_eq (k h δ : ℝ) (hg : 0 < g) (hl : 0 < l)
    {r : ℝ} (hr : r ∈ Ioo l u) :
    ∀ᶠ S : ℝ in atTop, bandNoise g k h δ l u S r = k / r := by
  have hr0 := hl.trans hr.1
  have hL : Tendsto (fun S : ℝ => S ^ 2 * (1 - l / r)) atTop atTop :=
    Tendsto.atTop_mul_const (sub_pos.mpr ((div_lt_one hr0).mpr hr.1))
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hU : Tendsto (fun S : ℝ => S * (u / r - 1)) atTop atTop :=
    Tendsto.atTop_mul_const (sub_pos.mpr ((one_lt_div hr0).mpr hr.2)) tendsto_id
  let C := k / r / g + δ / r + h
  filter_upwards [hL.eventually_ge_atTop C, hU.eventually_ge_atTop C] with S hSL hSU
  have hm : C ≤ bandM0 l u S r := le_min hSL hSU
  have hcut : k / r / g ≤ bandM0 l u S r - h - δ / r :=
    le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr hm)
  unfold bandNoise
  exact min_eq_right ((div_le_iff₀' hg).mp (hcut.trans (le_max_left _ _)))

private theorem band_cap_continuousOn (k : ℝ) (hl : 0 < l) :
    ContinuousOn (fun r : ℝ => k / r / r) (Icc l u) := by
  have hne : ∀ r ∈ Icc l u, r ≠ 0 := fun _ hr => (hl.trans_le hr.1).ne'
  exact ((continuousOn_const (c := k)).div continuousOn_id hne).div continuousOn_id hne

theorem band_cap_integral (k : ℝ) (hl : 0 < l) (hlu : l < u) :
    (∫ r in Ioo l u, k / r / r) = k * (1 / l - 1 / u) := by
  have hd : ∀ r ∈ uIcc l u, HasDerivAt (fun t : ℝ => -k * t⁻¹) (k / r / r) r := by
    rw [uIcc_of_le hlu.le]
    intro r hr
    have hne : r ≠ 0 := (hl.trans_le hr.1).ne'
    rw [div_div, ← pow_two, div_eq_mul_inv]
    simpa only [neg_mul_neg] using (hasDerivAt_inv hne).const_mul (-k)
  have hi : IntervalIntegrable (fun r : ℝ => k / r / r) volume l u :=
    ContinuousOn.intervalIntegrable_of_Icc hlu.le (band_cap_continuousOn k hl)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [one_div, mul_sub, neg_mul, neg_sub_neg]

/-- For any fixed offsets, the integrated cap is independent of the fixed positive dilation. -/
theorem band_noise_tendsto (h δ : ℝ) (hg : 0 < g) (hk : 0 ≤ k) (hl : 0 < l)
    (hlu : l < u) :
    Tendsto (fun S : ℝ => ∫ r in Ioo l u, bandNoise g k h δ l u S r / r)
      atTop (𝓝 (k * (1 / l - 1 / u))) := by
  rw [← band_cap_integral k hl hlu]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo l u)) (l := (atTop : Filter ℝ))
    (F := fun S r => bandNoise g k h δ l u S r / r) (f := fun r => k / r / r)
    (fun r => k / r / r) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun S => ?_
    apply Measurable.aestronglyMeasurable
    unfold bandNoise bandM0
    fun_prop
  · refine Eventually.of_forall fun S => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := (hl.trans hr.1).le
    have hn : 0 ≤ bandNoise g k h δ l u S r := by
      unfold bandNoise
      exact le_min (mul_nonneg hg.le (le_max_right _ _)) (div_nonneg hk hr0)
    rw [Real.norm_of_nonneg (div_nonneg hn hr0)]
    unfold bandNoise
    exact div_le_div_of_nonneg_right (min_le_right _ _) hr0
  · have hi : IntegrableOn (fun r : ℝ => k / r / r) (Icc l u) volume :=
      (band_cap_continuousOn k hl).integrableOn_Icc
    exact hi.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [bandNoise_eventually_eq k h δ hg hl hr] with S hS
    exact congrArg (fun x : ℝ => x / r) hS.symm

/-- Specialization to the natural-number scale in the finite-list passage. -/
theorem band_noise_tendsto_nat (h δ : ℝ) (hg : 0 < g) (hk : 0 ≤ k) (hl : 0 < l)
    (hlu : l < u) :
    Tendsto (fun S : ℕ => ∫ r in Ioo l u, bandNoise g k h δ l u S r / r)
      atTop (𝓝 (k * (1 / l - 1 / u))) :=
  (band_noise_tendsto h δ hg hk hl hlu).comp tendsto_natCast_atTop_atTop

end FLT215

#print axioms FLT215.bandNoise_eventually_eq
#print axioms FLT215.band_cap_integral
#print axioms FLT215.band_noise_tendsto
#print axioms FLT215.band_noise_tendsto_nat
