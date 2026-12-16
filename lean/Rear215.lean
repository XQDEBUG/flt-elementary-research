import Tables215
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence

/-! Power and rear limits in the original reserve comparison. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology Set
open scoped Classical

/-- A convex function bounded on a positive ray has a finite limit there.
The bounds will be used after subtraction of the common linear rear cost. -/
theorem rear_limit (f : ℝ → ℝ) (lo hi : ℝ) (hc : ConvexOn ℝ (Ioi 0) f)
    (hb : ∀ r : ℝ, 0 < r → f r ∈ Icc lo hi) : ∃ x, Tendsto f atTop (𝓝 x) := by
  have dec : AntitoneOn f (Ioi 0) := by
    intro a ha b hb' hab
    rcases hab.eq_or_lt with h | h
    · exact (congrArg f h).ge
    by_contra! bad
    let s := (f b - f a) / (b - a)
    have hs : 0 < s := div_pos (sub_pos.mpr bad) (sub_pos.mpr h)
    obtain ⟨u,hu⟩ := exists_gt (max 0 ((hi - f b) / s))
    have hu0 := (le_max_left _ _).trans_lt hu
    have ht := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hu)
    have hbu := lt_add_of_pos_right b hu0
    have hp : 0 < b + u := lt_trans hb' hbu
    have hz : s ≤ (f (b+u) - f b) / (b+u-b) := hc.slope_mono_adjacent ha hp h hbu
    have he := (le_div_iff₀ (sub_pos.mpr hbu)).mp hz
    linarith only [he, ht, (hb _ hp).2]
  let g (r : ℝ) := f (max 1 r)
  have pos (r : ℝ) : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have anti : Antitone g := fun a b h => dec (pos a) (pos b) (max_le_max_left _ h)
  have low : BddBelow (range g) := by
    refine ⟨lo,?_⟩
    rintro _ ⟨r,rfl⟩
    exact (hb _ (pos r)).1
  refine ⟨_,(tendsto_atTop_ciInf anti low).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact congrArg f (max_eq_right hr)

variable {A K : Type} [Field A] [Field K] [NumberField K]
    {H : ColdPrice A} {ι : K →+* A} {v : FinPlace K} {t : ℝ}

def Coeffs.close (C : Coeffs A) (S : H.Sample ι t v) (η : ℝ) : Prop :=
  ∀ a, H.real C.layout (C.table a) - S.price.real C.layout (C.table a) ≤ η

theorem score_close (C : Coeffs A) (S : H.Sample ι t v) {η : ℝ} (hη : 0 ≤ η)
    (hc : C.close S η) {k : ℕ} (hk : 0 < k) :
    |C.score H.toPrice.toFlexPrice k - C.score S.price.toFlexPrice k| ≤ η := by
  rw [abs_of_nonneg (sub_nonneg.mpr (score_upper S C k))]
  unfold Coeffs.score
  rw [← sub_div, div_le_iff₀ (Nat.cast_pos.mpr hk)]
  have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ (le_mul_of_one_le_right hη h₁)
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hm := Finset.le_sup' (fun j => S.price.real C.layout (C.table j) - C.charge j) hi
  linarith only [hm, hc i]

/-- For each *pair* of powers, use one auxiliary draw for both coefficient
lists. Its temperature and its grid center may depend on the pair. -/
theorem cold_power_limit (H : ColdPrice A) (ι : K →+* A) (v : FinPlace K)
    (C : ℕ → Coeffs A) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (joint : ∀ m n : ℕ, 0 < m → 0 < n → ∀ η : ℝ, 0 < η →
      ∃ (t : ℝ) (S : H.Sample ι t v) (x : ℝ), (C m).close S η ∧ (C n).close S η ∧
        |(C m).score S.price.toFlexPrice m - x| ≤ e m ∧
        |(C n).score S.price.toFlexPrice n - x| ≤ e n) :
    ∃ b, Tendsto (fun k => (C k).score H.toPrice.toFlexPrice k) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℕ)).and
    (he.eventually_lt_const hη))
  refine ⟨N,fun m hm n hn => ?_⟩
  obtain ⟨hm0,hme⟩ := hN m hm
  obtain ⟨hn0,hne⟩ := hN n hn
  obtain ⟨t,S,x,hcm,hcn,hxm,hxn⟩ := joint m n hm0 hn0 _ hη
  rw [Real.dist_eq]
  have em := abs_le.mp (score_close _ S hη.le hcm hm0)
  have en := abs_le.mp (score_close _ S hη.le hcn hn0)
  rw [abs_lt]
  constructor <;> linarith only [em.1,em.2,en.1,en.2,(abs_le.mp hxm).1,
    (abs_le.mp hxm).2,(abs_le.mp hxn).1,(abs_le.mp hxn).2,hme,hne]

/-- Domination on the coefficients, the local grid estimate and two
controlled net rear curves suffice. No prescribed limiting prices occur. -/
theorem reserve_from_estimates (S : H.Sample ι t v) (C : ℝ → ℕ → Coeffs A)
    (e : ℝ → ℕ → ℝ) (he : ∀ r, Tendsto (e r) atTop (𝓝 0))
    (joint : ∀ r, ∀ m n : ℕ, 0 < m → 0 < n → ∀ η : ℝ, 0 < η →
      ∃ (t' : ℝ) (P : H.Sample ι t' v) (x : ℝ), (C r m).close P η ∧ (C r n).close P η ∧
        |(C r m).score P.price.toFlexPrice m - x| ≤ e r m ∧
        |(C r n).score P.price.toFlexPrice n - x| ≤ e r n)
    (warm : ℝ → ℝ) (grid : ∀ r, ∀ᶠ k in atTop,
      |(C r k).score S.price.toFlexPrice k - warm r| ≤ e r k)
    (rear : ℝ → ℝ) (lo hi : ℝ)
    (control : ∀ f : ℝ → ℝ, (f = warm ∨ ∀ r, Tendsto (fun k =>
        (C r k).score H.toPrice.toFlexPrice k) atTop (𝓝 (f r))) →
      ConvexOn ℝ (Ioi 0) (fun r => f r - rear r) ∧
        ∀ r : ℝ, 0 < r → f r - rear r ∈ Icc lo hi) :
    ∃ cold : ℝ → ℝ, ∃ b₀ bv : ℝ,
      (∀ r, Tendsto (fun k => (C r k).score H.toPrice.toFlexPrice k) atTop (𝓝 (cold r))) ∧
      Tendsto (fun r => cold r - rear r) atTop (𝓝 b₀) ∧
      Tendsto (fun r => warm r - rear r) atTop (𝓝 bv) ∧ 0 ≤ b₀ - bv := by
  choose cold hc using fun r => cold_power_limit H ι v (C r) _ (he r) (joint r)
  have hw (r : ℝ) : Tendsto (fun k => (C r k).score S.price.toFlexPrice k) atTop
      (𝓝 (warm r)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [grid r,(he r).eventually_lt_const hε] with k h hk
    exact (Real.dist_eq ..).trans_lt (h.trans_lt hk)
  obtain ⟨cc,bc⟩ := control cold (.inr hc)
  obtain ⟨cw,bw⟩ := control warm (.inl rfl)
  obtain ⟨b₀,h₀⟩ := rear_limit _ lo hi cc bc
  obtain ⟨bv,hv⟩ := rear_limit _ lo hi cw bw
  exact ⟨cold,b₀,bv,hc,h₀,hv,raw_reserve S C rear cold warm b₀ bv hc hw h₀ hv⟩

end FLT215.Tables

#print axioms FLT215.Tables.rear_limit
#print axioms FLT215.Tables.score_close
#print axioms FLT215.Tables.cold_power_limit
#print axioms FLT215.Tables.reserve_from_estimates
