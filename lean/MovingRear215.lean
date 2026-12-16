import GridLimit215

/-! The one-sided passage of Proposition 13.6 when both the weights and
the draws change with the rear distance. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology Set

variable {J D A : Type} [Fintype D] [Field A] {l : Filter J} [l.NeBot]

/-- Write the signed comparison as H minus the local average. The index
can include both a place and a draw, with zero weights for padding. -/
theorem moving_rear (R H : J → ℝ) (w : J → D → ℝ) (B : J → D → ℝ → ℝ)
    (W : D → ℝ) (F : D → ℝ → ℝ) (L : D → ℝ) (a c : ℝ)
    (hR : Tendsto R l atTop) (hH : Tendsto H l (𝓝 a))
    (hw : ∀ j d, 0 ≤ w j d) (hwlim : ∀ d, Tendsto (fun j => w j d) l (𝓝 (W d)))
    (dec : ∀ j d, AntitoneOn (B j d) (Ioi 0))
    (fixed : ∀ d r, 0 < r → Tendsto (fun j => B j d r) l (𝓝 (F d r)))
    (rear : ∀ d, Tendsto (F d) atTop (𝓝 (L d)))
    (bound : ∀ᶠ j in l, H j - ∑ d, w j d * B j d (R j) ≤ c) :
    a - ∑ d, W d * L d ≤ c := by
  have endSum : Tendsto (fun r => ∑ d, W d * F d r) atTop (𝓝 (∑ d, W d * L d)) :=
    tendsto_finsetSum Finset.univ fun d _ => (rear d).const_mul (W d)
  refine le_of_tendsto (endSum.const_sub a) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have fixedSum : Tendsto (fun j => ∑ d, w j d * B j d r) l (𝓝 (∑ d, W d * F d r)) :=
    tendsto_finsetSum Finset.univ fun d _ => (hwlim d).mul (fixed d r hr)
  refine le_of_tendsto (hH.sub fixedSum) ?_
  filter_upwards [bound, hR.eventually (eventually_ge_atTop r)] with j hj hRj
  exact le_trans (sub_le_sub_left (Finset.sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (dec j d hr (hr.trans_le hRj) hRj) (hw j d)) (H j)) hj

/-- A limiting rational-function price computed from the limiting samples
agrees at every fixed distance with the limit of the changing prices. -/
theorem identify_grid (C : ℕ → Coeffs A) {v : J → AbsoluteValue A ℝ}
    (P : ∀ j, FlexPrice Plane (v j)) {av : AbsoluteValue A ℝ} (Q : FlexPrice Plane av)
    (W : ℝ) (s D₀ : ℕ) (z : J → ℝ) (y : ℝ)
    (grid : ∀ k : ℕ, 0 < k → ∀ᶠ j in l,
      |(C k).score (P j) k - z j| ≤ gridError W s D₀ k)
    (coeff : ∀ k : ℕ, 0 < k → ∀ i, Tendsto (fun j => (P j).real (C k).layout ((C k).table i))
      l (𝓝 (Q.real (C k).layout ((C k).table i))))
    (limGrid : ∀ k : ℕ, 0 < k → |(C k).score Q k - y| ≤ gridError W s D₀ k) :
    Tendsto z l (𝓝 y) := by
  obtain ⟨x,hx,hz,_⟩ := grid_limit_of_coefficients C P Q W s D₀ z grid coeff
  rwa [← hx.eq_of_bound (gridError_tendsto W s D₀) limGrid]

/-- Apply both passages with the actual coefficient tables. The width may
grow with the rear distance. No diagonal convergence of the draws is used. -/
theorem moving_grid_rear (R H : J → ℝ) (w : J → D → ℝ) (p : J → D → ℝ → ℝ)
    (W : D → ℝ) (q : D → ℝ → ℝ) (rear : D → ℝ → ℝ) (L : D → ℝ) (a c : ℝ)
    (C : D → ℝ → ℕ → Coeffs A) (width : D → ℝ → ℝ) (s deg : D → ℕ)
    {v : J → D → AbsoluteValue A ℝ} (P : ∀ j d, FlexPrice Plane (v j d))
    {av : D → AbsoluteValue A ℝ} (Q : ∀ d, FlexPrice Plane (av d))
    (hR : Tendsto R l atTop) (hH : Tendsto H l (𝓝 a))
    (hw : ∀ j d, 0 ≤ w j d) (hwlim : ∀ d, Tendsto (fun j => w j d) l (𝓝 (W d)))
    (dec : ∀ j d, AntitoneOn (fun r => p j d r - rear d r) (Ioi 0))
    (grid : ∀ d r, 0 < r → ∀ k : ℕ, 0 < k → ∀ᶠ j in l,
      |(C d r k).score (P j d) k - p j d r| ≤ gridError (width d r) (s d) (deg d) k)
    (coeff : ∀ d r, 0 < r → ∀ k : ℕ, 0 < k → ∀ i,
      Tendsto (fun j => (P j d).real (C d r k).layout ((C d r k).table i)) l
        (𝓝 ((Q d).real (C d r k).layout ((C d r k).table i))))
    (limGrid : ∀ d r, 0 < r → ∀ k : ℕ, 0 < k →
      |(C d r k).score (Q d) k - q d r| ≤ gridError (width d r) (s d) (deg d) k)
    (net : ∀ d, Tendsto (fun r => q d r - rear d r) atTop (𝓝 (L d)))
    (bound : ∀ᶠ j in l, H j - ∑ d, w j d * (p j d (R j) - rear d (R j)) ≤ c) :
    a - ∑ d, W d * L d ≤ c := by
  refine moving_rear R H w (fun j d r => p j d r - rear d r) W
    (fun d r => q d r - rear d r) L a c hR hH hw hwlim dec ?_ net bound
  intro d r hr
  exact (identify_grid (C d r) (fun j => P j d) (Q d) (width d r) (s d) (deg d)
    (fun j => p j d r) (q d r) (grid d r hr) (coeff d r hr) (limGrid d r hr)).sub_const (rear d r)

end FLT215.Tables

#print axioms FLT215.Tables.moving_rear
#print axioms FLT215.Tables.identify_grid
#print axioms FLT215.Tables.moving_grid_rear
