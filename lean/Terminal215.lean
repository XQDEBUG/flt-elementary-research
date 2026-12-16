import Passage215
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp

/-! The terminal three-height argument of Sections 20 and 21. The
small-height calculation and the window approximation have separate
hypotheses. All three heights use one set of representatives. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Filter Set Topology

/-- Positions move affinely. Only the full price requires convexity.
The fixed old price and the affine zero-input price are subtracted here. -/
theorem fixed_representatives {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gross : E → ℝ) (hc : ConvexOn ℝ univ gross) (x v : E) (old u w : ℝ) :
    ConvexOn ℝ univ (fun t : ℝ => gross (x + t • v) - old - (u + t * w)) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  have h := hc.2 (mem_univ (x + s • v)) (mem_univ (x + t • v)) ha hb hab
  have he : a • (x + s • v) + b • (x + t • v) = x + (a * s + b * t) • v := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
      smul_smul, smul_smul, ← add_smul]
  rw [he] at h
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, congrArg (fun r : ℝ => r * (old + u)) hab]

theorem terminal_bound (a c : ℝ → ℝ) (s t D e : ℝ) (hs : 0 < s) (hst : s < t)
    (conv : ConvexOn ℝ univ a) (hzero : a 0 ≤ e)
    (hlow : c s - e ≤ a s) (hhigh : a t ≤ c t + e) (hupper : c t ≤ 2*t*D + e) :
    -e ≤ 2*t*D - c t ∧ 2*t*D - c t ≤ t/s * (2*s*D - c s + 2*e) := by
  have ht := hs.trans hst
  have hb := (div_pos hs ht).le
  have ha := sub_nonneg.mpr ((div_le_one ht).mpr hst.le)
  have he := conv.2 (mem_univ 0) (mem_univ t) ha hb (sub_add_cancel 1 (s/t))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ht.ne'] at he
  have hm : c s - 2*e ≤ s/t * c t := by
    linarith only [he, hlow, mul_le_mul_of_nonneg_left hzero ha,
      mul_le_mul_of_nonneg_left hhigh hb]
  refine ⟨by linarith only [hupper], ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ht] at hm
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [hm]

/-- The error need only go to zero along the ordered filter. We never
take a separate limit of the translated bodies or their deductions. -/
theorem terminal_limit {J : Type*} {F : Filter J} (a c : J → ℝ → ℝ) (e : J → ℝ)
    (s t D : ℝ) (hs : 0 < s) (hst : s < t)
    (local_data : ∀ᶠ j in F, ConvexOn ℝ univ (a j) ∧ a j 0 ≤ e j ∧
      c j s - e j ≤ a j s ∧ a j t ≤ c j t + e j ∧ c j t ≤ 2*t*D + e j)
    (small : Tendsto (fun j => c j s) F (𝓝 (2*s*D))) (err : Tendsto e F (𝓝 0)) :
    Tendsto (fun j => c j t) F (𝓝 (2*t*D)) := by
  have bound := local_data.mono fun j h => terminal_bound (a j) (c j) s t D (e j)
    hs hst h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have low : Tendsto (fun j => -e j) F (𝓝 0) := by simpa only [neg_zero] using err.neg
  have high : Tendsto (fun j => t/s * (2*s*D - c j s + 2*e j)) F (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := 2*s*D)).sub small).add (err.const_mul 2)).const_mul (t/s)
  have diff : Tendsto (fun j => 2*t*D - c j t) F (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
      (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := 2*t*D)).sub diff

end FLT215

#print axioms FLT215.fixed_representatives
#print axioms FLT215.terminal_bound
#print axioms FLT215.terminal_limit
