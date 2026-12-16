import Band215
import Audit215
import Mathlib.MeasureTheory.Integral.Prod

/-! The two valuations in the original and dilated columns. We first
integrate the angular density and then take the radial integral. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Filter MeasureTheory Set Topology

structure Sector where
  ω : Measure ℝ
  finite : IsFiniteMeasure ω
  c : ℝ → ℝ
  mc : Measurable c
  positive : ∀ᵐ x ∂ω, 0 < c x
  φ : ℝ → ℝ
  mφ : Measurable φ
  bound : ∀ y, ‖φ y‖ ≤ 1
  cont : ContinuousAt φ 0
  one : φ 0 = 1

attribute [instance] Sector.finite

namespace Sector
variable (J : Sector)

def density (n : ℕ) (r : ℝ) : ℝ := ∫ x, J.φ (r / (n * J.c x)) ∂J.ω

theorem density_measurable (n : ℕ) : Measurable (J.density n) := by
  have h : Measurable (fun p : ℝ × ℝ => J.φ (p.1 / (n * J.c p.2))) :=
    J.mφ.comp (measurable_fst.div (measurable_const.mul (J.mc.comp measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := J.ω)).measurable

theorem density_bound (n : ℕ) (r : ℝ) : ‖J.density n r‖ ≤ J.ω.real univ := by
  unfold density
  exact (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun _ =>
    J.bound _)).trans_eq (one_mul _)

theorem density_tendsto (r : ℝ) : Tendsto (fun n => J.density n r) atTop (𝓝 (J.ω.real univ)) := by
  have h : (∫ _ : ℝ, (1 : ℝ) ∂J.ω) = J.ω.real univ := by
    rw [integral_const, smul_eq_mul, mul_one]
  rw [← h]
  refine tendsto_integral_of_dominated_convergence (μ := J.ω)
    (F := fun (n : ℕ) x => J.φ (r / (n * J.c x))) (f := fun _ => (1 : ℝ))
    (fun _ => (1 : ℝ)) (fun n => ?_) (integrable_const _)
    (fun n => Eventually.of_forall fun _ => J.bound _) ?_
  · exact (J.mφ.comp (measurable_const.div (measurable_const.mul J.mc))).aestronglyMeasurable
  · filter_upwards [J.positive] with x hx
    have hz : Tendsto (fun n : ℕ => r / (n * J.c x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const hx tendsto_natCast_atTop_atTop)
    simpa only [J.one, Function.comp_def] using J.cont.tendsto.comp hz

def capped (g h δ l u S k : ℝ) (n : ℕ) : ℝ :=
  ∫ r in Ioo l u, J.density n r * (bandNoise g k h δ l u S r / r)

variable {g l u k : ℝ}

/-- Both the fixed local valuation and a varying reference valuation are allowed. -/
theorem capped_tendsto (h δ S : ℝ) (hg : 0 < g) (hl : 0 < l)
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (ht : Tendsto v atTop (𝓝 k)) :
    Tendsto (fun n => J.capped g h δ l u S (v n) n) atTop
      (𝓝 (J.ω.real univ * ∫ r in Ioo l u, bandNoise g k h δ l u S r / r)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo l u)) (l := (atTop : Filter ℕ))
    (F := fun n r => J.density n r * (bandNoise g (v n) h δ l u S r / r))
    (f := fun r => J.ω.real univ * (bandNoise g k h δ l u S r / r))
    (fun r => J.ω.real univ * ((k + 1) / r / r)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    refine (J.density_measurable n).mul ?_
    unfold bandNoise bandM0
    fun_prop
  · filter_upwards [ht.eventually_lt_const (lt_add_one k)] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 := (hl.trans hr.1).le
    have hpos : 0 ≤ bandNoise g (v n) h δ l u S r :=
      le_min (mul_nonneg hg.le (le_max_right _ _)) (div_nonneg (hv n) hr0)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg hpos hr0)]
    refine mul_le_mul (J.density_bound n r) ?_ (div_nonneg hpos hr0) (measureReal_nonneg)
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right hn.le hr0)) hr0
  · have hne : ∀ r ∈ Icc l u, r ≠ 0 := fun _ hr => (hl.trans_le hr.1).ne'
    have hcont : ContinuousOn (fun r : ℝ => J.ω.real univ * ((k + 1) / r / r)) (Icc l u) :=
      continuousOn_const.mul (((continuousOn_const (c := k + 1)).div continuousOn_id hne).div
        continuousOn_id hne)
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    exact (J.density_tendsto r).mul ((tendsto_const_nhds.min (ht.div_const r)).div_const r)

def correction (g h δ l u k : ℝ) (a : ℕ → ℕ → ℝ) (S n : ℕ) : ℝ :=
  -J.capped g h δ l u S k n + g * J.capped 1 h δ l u S (a S n) n

theorem correction_limit (h δ : ℝ) (hg : 0 < g) (hk : 0 ≤ k) (hl : 0 < l) (hlu : l < u)
    (a : ℕ → ℕ → ℝ) (ha : ∀ S n, 0 ≤ a S n) (ht : ∀ S, Tendsto (a S) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ => J.correction g h δ l u k a z.1 z.2)
      ((atTop : Filter ℕ).curry atTop) (𝓝 (-(J.ω.real univ * (k * (1 / l - 1 / u))))) := by
  have outer := ((band_noise_tendsto_nat h δ hg hk hl hlu).const_mul (J.ω.real univ)).neg
  have inner (S : ℕ) : Tendsto (fun n => J.correction g h δ l u k a S n) atTop
      (𝓝 (-(J.ω.real univ * ∫ r in Ioo l u, bandNoise g k h δ l u S r / r))) := by
    have loc := J.capped_tendsto (u := u) h δ S hg hl (fun _ => k) (fun _ => hk) tendsto_const_nhds
    have aux := J.capped_tendsto (u := u) h δ S one_pos hl (a S) (ha S) (ht S)
    have hz : ∀ r : ℝ, bandNoise 1 0 h δ l u S r = 0 := by
      intro r
      unfold bandNoise
      rw [zero_div, one_mul, min_eq_right (le_max_right _ _)]
    unfold correction
    simpa only [hz, zero_div, integral_zero, mul_zero, add_zero] using
      loc.neg.add (aux.const_mul g)
  refine tendsto_nhds.mpr fun U ho hu => ?_
  exact mem_curry_iff.mpr ((outer.eventually (ho.mem_nhds hu)).mono fun S hs =>
    (inner S) (ho.mem_nhds hs))

end Sector
end FLT215

#print axioms FLT215.Sector.density_tendsto
#print axioms FLT215.Sector.capped_tendsto
#print axioms FLT215.Sector.correction_limit
