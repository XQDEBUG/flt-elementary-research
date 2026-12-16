import Passage215
import Retained215
import Mathlib.Analysis.Convex.Slope

/-! Finite, signed operations in Sections 13, 14, 16, 21.
The two columns always use the very same reference subtraction. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Filter Set Topology

namespace Readings
variable {B R : Type} (P : Readings B R)

/-- Compare two requests over one attachment by mutual supply. -/
theorem cut_identity (b : B) (x y d : R)
    (hxy : P.inc (P.attach (P.attach b d) x) y = 0)
    (hyx : P.inc (P.attach (P.attach b d) y) x = 0) :
    P.inc b d + P.inc (P.attach b d) y - P.inc b x = P.inc (P.attach b x) d := by
  have eq := P.exchange (P.attach b d) x y
  linarith only [eq, hxy, hyx, P.exchange b d x]

/-- The endpoints can have a nonzero supply error, paid in opposite directions. -/
theorem common_cut (b : B) (x y d : R) (Ω ε e₁ e₂ : ℝ) (hΩ : 0 < Ω)
    (hd : P.Bound b d (Ω * ε))
    (hxy : P.inc (P.attach (P.attach b d) x) y ≤ e₁)
    (hyx : P.inc (P.attach (P.attach b d) y) x ≤ e₂) :
    let diff := (P.inc b d + P.inc (P.attach b d) y - P.inc b x) / Ω
    (-e₂ / Ω ≤ diff ∧ diff ≤ ε + e₁ / Ω) := by
  have hu : P.inc (P.attach b x) d ≤ Ω * ε := hd [x]
  have hl := P.inc_nonneg (P.attach b x) d
  have h1 := P.directed (P.attach b d) x y hxy
  have h2 := P.directed (P.attach b d) y x hyx
  have he := P.exchange b d x
  dsimp only
  constructor
  · apply (div_le_div_iff_of_pos_right hΩ).mpr
    linarith only [he, h2, hl]
  · rw [div_le_iff₀ hΩ, add_mul, div_mul_cancel₀ _ hΩ.ne']
    linarith only [he, h1, hu]

end Readings

namespace Noise

theorem correction (g M a : ℝ) (hg : 0 ≤ g) (ha : 0 ≤ a) :
    max (g * M - a) 0 - g * max M 0 = -min (g * max M 0) a := by
  rcases le_total M 0 with hm | hm
  · have hx := mul_nonpos_of_nonneg_of_nonpos hg hm
    rw [max_eq_right hm, mul_zero, min_eq_left ha, max_eq_right (sub_nonpos.mpr (hx.trans ha))]
    ring
  rw [max_eq_left hm]
  rcases le_total (g*M) a with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- The auxiliary sample has its own valuation, even at finite n. -/
theorem two_valuations (g M a b : ℝ) (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (g * M - a) 0 - g * max (M - b) 0 =
      -min (g * max M 0) a + g * min (max M 0) b := by
  have h := correction 1 M b zero_le_one hb
  simp only [one_mul] at h
  linarith only [correction g M a hg ha, congrArg (fun t : ℝ => g * t) h]

theorem dilation_counterexample :
    max ((1/2 : ℝ) * 3 - 1) 0 ≠ (1/2 : ℝ) * max (3 - 1) 0 := by norm_num

/-- Secant proof of (13.23). Domination is needed on the full ray. -/
theorem shrink (p : ℝ → ℝ) (H g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (hc : ConvexOn ℝ (Ioi 0) p) (dom : ∀ r : ℝ, 0 < r → p r ≤ r * H) :
    g * H - p g ≤ H - p 1 := by
  rcases hg1.eq_or_lt with rfl | h
  · simp
  by_contra! bad
  let m := (p 1 - p g) / (1 - g)
  have hm : H < m := (lt_div_iff₀ (sub_pos.mpr h)).mpr (by linarith only [bad])
  obtain ⟨u,hu⟩ := exists_gt (max 0 ((H - p 1) / (m - H)))
  have hp : 0 < u := (le_max_left _ _).trans_lt hu
  have far := (div_lt_iff₀ (sub_pos.mpr hm)).mp ((le_max_right _ _).trans_lt hu)
  have h1 : 1 < 1 + u := lt_add_of_pos_right _ hp
  have hz := zero_lt_one.trans h1
  have slope : m ≤ (p (1 + u) - p 1) / (1 + u - 1) := hc.slope_mono_adjacent hg hz h h1
  have le := (le_div_iff₀ (sub_pos.mpr h1)).mp slope
  linarith only [le, far, dom _ hz]

/-- The auxiliary and local raw columns can have unbounded common deductions. -/
theorem cancel (H L Lg K Ω c C s g Δ d e₁ e₂ : ℝ) (hg : 0 ≤ g) (hΩ : 0 ≤ Ω)
    (hs : g * H - Lg ≤ H - L)
    (h0 : K + Ω * (c + s) - e₁ ≤ H)
    (hv : Lg ≤ g * K + Ω * g * (C + s) + Δ + e₂) (hd : C - c ≤ d) :
    -(Ω * g * d) - g * e₁ - e₂ ≤ H - L + Δ := by
  linarith only [hs, hv, mul_le_mul_of_nonneg_left h0 hg,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hΩ hg)]

/-- Average the shrink inequalities before using the mean upper bound.
No homogeneity of the local column or of K is assumed. -/
theorem extra_place {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (p : J → ℝ → ℝ) (H K Ω c C s g Δ d e₁ e₂ : ℝ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hΩ : 0 ≤ Ω)
    (hc : ∀ j, ConvexOn ℝ (Ioi 0) (p j)) (dom : ∀ j r, 0 < r → p j r ≤ r * H)
    (h0 : K + Ω * (c + s) - e₁ ≤ H)
    (hv : ∑ j, w j * p j g ≤ g * K + Ω * g * (C + s) + Δ + e₂)
    (hd : C - c ≤ d) :
    -(Ω * g * d) - g * e₁ - e₂ ≤ H - (∑ j, w j * p j 1) + Δ := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (shrink (p j) H g hg hg1 (hc j) (dom j)) (hw j)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul] at hs
  exact cancel H _ _ K Ω c C s g Δ d e₁ e₂ hg.le hΩ hs h0 hv hd

/-- Only net price differences and correction terms need limits. -/
theorem limit {J : Type} {F : Filter J} [F.NeBot] (H L Lg K c C s Δ e₁ e₂ : J → ℝ)
    (Ω g d D R : ℝ) (hg : 0 ≤ g) (hΩ : 0 ≤ Ω)
    (bounds : ∀ᶠ j in F, g * H j - Lg j ≤ H j - L j ∧
      K j + Ω * (c j + s j) - e₁ j ≤ H j ∧
      Lg j ≤ g * K j + Ω * g * (C j + s j) + Δ j + e₂ j ∧ C j - c j ≤ d)
    (hΔ : Tendsto Δ F (𝓝 D)) (hr : Tendsto (fun j => H j - L j) F (𝓝 R))
    (h₁ : Tendsto e₁ F (𝓝 0)) (h₂ : Tendsto e₂ F (𝓝 0)) :
    -(Ω * g * d) ≤ R + D := by
  have hl := ((tendsto_const_nhds (x := -(Ω * g * d))).sub (h₁.const_mul g)).sub h₂
  simp only [mul_zero, sub_zero] at hl
  exact le_of_tendsto_of_tendsto hl (hr.add hΔ) (bounds.mono fun j b =>
    cancel _ _ _ _ _ _ _ _ _ _ _ _ _ hg hΩ b.1 b.2.1 b.2.2.1 b.2.2.2)

end Noise

end FLT215

#print axioms FLT215.Readings.cut_identity
#print axioms FLT215.Readings.common_cut
#print axioms FLT215.Noise.two_valuations
#print axioms FLT215.Noise.dilation_counterexample
#print axioms FLT215.Noise.shrink
#print axioms FLT215.Noise.extra_place
#print axioms FLT215.Noise.limit
