import Auxiliary215
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Section 13. Real weights, the error at each positive power, and passage
from convergence of the coefficient prices to convergence of grid prices. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology Set
open scoped Classical

def gridError (W : ℝ) (s D k : ℕ) : ℝ :=
  W * (s : ℝ) * Real.log ((k : ℝ) * D + 1) / (k : ℝ)

/-- Split log(kD+1)/k into log(x)/x and D+1/k, with x = kD+1. -/
theorem gridError_tendsto (W : ℝ) (s D : ℕ) :
    Tendsto (gridError W s D) atTop (𝓝 0) := by
  by_cases hD : D = 0
  · subst D
    unfold gridError
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.log_one, zero_div]
    exact tendsto_const_nhds
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have hx : Tendsto (fun k : ℕ => (k : ℝ) * D + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (Tendsto.atTop_mul_const hd tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun k : ℕ => Real.log ((k : ℝ) * D + 1) / ((k : ℝ) * D + 1))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
  have hr := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (D : ℝ)
  have h := (hl.mul hr).const_mul (W * (s : ℝ))
  rw [zero_mul, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx' : 0 < (k : ℝ) * D + 1 := by positivity
  have he : (D : ℝ) + 1 / (k : ℝ) = ((k : ℝ) * D + 1) / (k : ℝ) := by
    rw [add_div, mul_div_cancel_left₀ _ hk'.ne']
  rw [he, div_mul_div_cancel₀ hx'.ne', gridError, mul_div_assoc]

/-- At power zero the normalized score has no grid interpretation. -/
structure GridLimit (b e : ℕ → ℝ) (x : ℝ) : Prop where
  tendsto : Tendsto b atTop (𝓝 x)
  bound : ∀ k : ℕ, 0 < k → |b k - x| ≤ e k

variable {b e : ℕ → ℝ} {x : ℝ}

theorem GridLimit.of_bound (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ k : ℕ, 0 < k → |b k - x| ≤ e k) : GridLimit b e x := by
  refine ⟨Metric.tendsto_nhds.mpr (fun ε hε => ?_),hx⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), he.eventually_lt_const hε] with k hk hke
  exact (Real.dist_eq ..).trans_lt ((hx k hk).trans_lt hke)

theorem GridLimit.eq_of_bound (h : GridLimit b e x) (he : Tendsto e atTop (𝓝 0))
    {y : ℝ} (hy : ∀ k : ℕ, 0 < k → |b k - y| ≤ e k) : x = y :=
  tendsto_nhds_unique h.tendsto (GridLimit.of_bound he hy).tendsto

private theorem grid_pair {u v z r t : ℝ} (hu : |u - z| ≤ r) (hv : |v - z| ≤ t) :
    |u - v| ≤ r + t :=
  (abs_sub_le u z v).trans (add_le_add hu ((abs_sub_comm z v).trans_le hv))

/-- Freeze k before taking the second power to infinity. This retains e k
even for powers far below the Cauchy threshold. -/
theorem grid_limit_of_pairs (he : Tendsto e atTop (𝓝 0))
    (pair : ∀ m n : ℕ, 0 < m → 0 < n → |b m - b n| ≤ e m + e n) :
    ∃ x, GridLimit b e x := by
  have hc : CauchySeq b := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℕ)).and
      (he.eventually_lt_const (half_pos hε)))
    refine ⟨N,fun m hm n hn => ?_⟩
    obtain ⟨hm',h₁⟩ := hN m hm
    obtain ⟨hn',h₂⟩ := hN n hn
    rw [Real.dist_eq]
    exact (pair m n hm' hn').trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,hx,fun k hk => ?_⟩
  have h := he.const_add (e k)
  rw [add_zero] at h
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := b k)).sub hx).abs h
    ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => pair k n hk hn)

/-- Only the two finite scores enter the closed inequality. In particular,
no continuity or extension of the centers on the dense set is assumed. -/
theorem grid_limit_of_dense {X : Type*} [TopologicalSpace X] {S : Set X} (hd : Dense S)
    (B : ℕ → X → ℝ) (hc : ∀ k : ℕ, 0 < k → Continuous (B k))
    (he : Tendsto e atTop (𝓝 0))
    (grid : ∀ w ∈ S, ∃ z : ℝ, ∀ k : ℕ, 0 < k → |B k w - z| ≤ e k) :
    ∃ p : X → ℝ, Continuous p ∧ TendstoUniformly B p atTop ∧
      ∀ w, GridLimit (fun k => B k w) e (p w) := by
  have pair (w : X) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      |B m w - B n w| ≤ e m + e n := by
    refine hd.induction (P := fun u => |B m u - B n u| ≤ e m + e n) ?_
      (isClosed_le ((hc m hm).sub (hc n hn)).abs continuous_const) w
    intro u hu
    obtain ⟨z,hz⟩ := grid u hu
    exact grid_pair (hz m hm) (hz n hn)
  choose p hp using fun w => grid_limit_of_pairs (b := fun k => B k w) he (pair w)
  have hu : TendstoUniformly B p atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), he.eventually_lt_const hε] with k hk hke
    intro w
    rw [dist_comm, Real.dist_eq]
    exact ((hp w).bound k hk).trans_lt hke
  have hcont : ∀ᶠ k in atTop, Continuous (B k) :=
    (eventually_gt_atTop (0 : ℕ)).mono hc
  exact ⟨p,hu.continuous hcont.frequently,hu,hp⟩

/-- Rational multiples of any nonzero valuation step, coordinate by coordinate. -/
theorem dense_scaled_rat_weights (s : ℕ) {c : ℝ} (hc : c ≠ 0) :
    DenseRange (fun q : Fin s → ℚ => fun j => (q j : ℝ) * c) := by
  have hs : Function.Surjective (fun y : ℝ => y * c) :=
    fun y => ⟨y / c, div_mul_cancel₀ _ hc⟩
  have hd : DenseRange (fun q : ℚ => (q : ℝ) * c) :=
    hs.denseRange.comp (Rat.denseRange_cast (𝕜 := ℝ)) (continuous_mul_const c)
  exact DenseRange.piMap (X := fun _ : Fin s => ℚ) (Y := fun _ => ℝ)
    (f := fun _ q => (q : ℝ) * c) (fun _ => hd)

variable {A : Type} [Field A] {av : AbsoluteValue A ℝ} {s : ℕ}

/-- Retain the nonzero coefficient tables and replace their charges by w.a. -/
def Coeffs.atWeight (C : Coeffs A) (a : C.idx → Fin s → ℕ) (w : Fin s → ℝ) : Coeffs A :=
  { C with charge := fun i => ∑ j, w j * (a i j : ℝ) }

theorem weighted_score_continuous (C : Coeffs A) (a : C.idx → Fin s → ℕ)
    (P : FlexPrice Plane av) (k : ℕ) :
    Continuous (fun w => (C.atWeight a w).score P k) := by
  let f (i : C.idx) (w : Fin s → ℝ) :=
    P.real C.layout (C.table i) - ∑ j, w j * (a i j : ℝ)
  have hf (i : C.idx) : Continuous (f i) := by
    unfold f
    exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const)
  exact (Continuous.finset_sup'_apply (f := f) Finset.univ_nonempty
    (fun i _ => hf i)).div_const (k : ℝ)

/-- The loss from a change of weights has no dependence on the power. -/
theorem weighted_score_variation (C : Coeffs A) (a : C.idx → Fin s → ℕ)
    (P : FlexPrice Plane av) {k D : ℕ} (hk : 0 < k) (deg : ∀ i j, a i j ≤ k * D)
    (u v : Fin s → ℝ) :
    |(C.atWeight a u).score P k - (C.atWeight a v).score P k| ≤
      (D : ℝ) * ∑ j, |u j - v j| := by
  let f (w : Fin s → ℝ) (i : C.idx) :=
    P.real C.layout (C.table i) - ∑ j, w j * (a i j : ℝ)
  let M (w : Fin s → ℝ) := Finset.univ.sup' Finset.univ_nonempty (f w)
  have one (w z : Fin s → ℝ) : M w / (k : ℝ) - M z / k ≤ (D : ℝ) * ∑ j, |w j - z j| := by
    rw [← sub_div, div_le_iff₀ (Nat.cast_pos.mpr hk), sub_le_iff_le_add]
    unfold M
    refine Finset.sup'_le _ _ fun i hi => ?_
    refine le_trans ?_ (add_le_add le_rfl (Finset.le_sup' (f z) hi))
    rw [← sub_le_iff_le_add]
    unfold f
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul]
    have hd : (a i j : ℝ) ≤ (k : ℝ) * D := by exact_mod_cast deg i j
    have hw : z j - w j ≤ |w j - z j| := (le_abs_self _).trans_eq (abs_sub_comm _ _)
    exact (mul_le_mul hw hd (Nat.cast_nonneg _) (abs_nonneg _)).trans_eq (by ring)
  change |M u / (k : ℝ) - M v / k| ≤ _
  refine abs_sub_le_iff.mpr ⟨one u v,?_⟩
  have hs : (∑ j, |v j - u j|) = ∑ j, |u j - v j| :=
    Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [← hs]
  exact one v u

def weightedScores (C : ℕ → Coeffs A) (a : ∀ k, (C k).idx → Fin s → ℕ)
    (P : FlexPrice Plane av) (k : ℕ) (w : Fin s → ℝ) : ℝ :=
  ((C k).atWeight (a k) w).score P k

/-- The local grid for realizable weights determines a continuous price
on all real weights. The degree bound is needed only for the variation law. -/
theorem real_weight_grid (C : ℕ → Coeffs A) (a : ∀ k, (C k).idx → Fin s → ℕ)
    (P : FlexPrice Plane av) (W : ℝ) (D : ℕ) {S : Set (Fin s → ℝ)} (hd : Dense S)
    (grid : ∀ w ∈ S, ∃ z : ℝ, ∀ k : ℕ, 0 < k →
      |weightedScores C a P k w - z| ≤ gridError W s D k) :
    ∃ p : (Fin s → ℝ) → ℝ, Continuous p ∧ TendstoUniformly (weightedScores C a P) p atTop ∧
      ∀ w, GridLimit (fun k => weightedScores C a P k w) (gridError W s D) (p w) :=
  grid_limit_of_dense hd (weightedScores C a P)
    (fun k _ => weighted_score_continuous (C k) (a k) P k) (gridError_tendsto W s D) grid

/-- For rational powers of a fixed element, c is the valuation of the
element. The extension recovers every original grid center exactly. -/
theorem real_weight_grid_of_scaled_rat (C : ℕ → Coeffs A)
    (a : ∀ k, (C k).idx → Fin s → ℕ) (P : FlexPrice Plane av)
    (W : ℝ) (D : ℕ) {c : ℝ} (hc : c ≠ 0) (z : (Fin s → ℚ) → ℝ)
    (grid : ∀ q : Fin s → ℚ, ∀ k : ℕ, 0 < k →
      |weightedScores C a P k (fun j => (q j : ℝ) * c) - z q| ≤ gridError W s D k) :
    ∃ p : (Fin s → ℝ) → ℝ, Continuous p ∧ TendstoUniformly (weightedScores C a P) p atTop ∧
      (∀ q : Fin s → ℚ, p (fun j => (q j : ℝ) * c) = z q) ∧
      ∀ w, GridLimit (fun k => weightedScores C a P k w) (gridError W s D) (p w) := by
  let R (q : Fin s → ℚ) (j : Fin s) := (q j : ℝ) * c
  have hd : Dense (range R) := dense_scaled_rat_weights s hc
  have hg : ∀ w ∈ range R, ∃ y : ℝ, ∀ k : ℕ, 0 < k →
      |weightedScores C a P k w - y| ≤ gridError W s D k := by
    rintro _ ⟨q,rfl⟩
    exact ⟨z q,grid q⟩
  obtain ⟨p,hp,hu,hl⟩ := real_weight_grid C a P W D hd hg
  exact ⟨p,hp,hu,fun q => (hl (R q)).eq_of_bound (gridError_tendsto W s D) (grid q),hl⟩

theorem weight_limit_variation (C : ℕ → Coeffs A) (a : ∀ k, (C k).idx → Fin s → ℕ)
    (P : FlexPrice Plane av) {D : ℕ} (deg : ∀ k : ℕ, 0 < k → ∀ i j, a k i j ≤ k * D)
    (u v : Fin s → ℝ) {y : ℝ}
    (hu : Tendsto (fun k => weightedScores C a P k u) atTop (𝓝 x))
    (hv : Tendsto (fun k => weightedScores C a P k v) atTop (𝓝 y)) :
    |x - y| ≤ (D : ℝ) * ∑ j, |u j - v j| := by
  refine le_of_tendsto (hu.sub hv).abs ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact weighted_score_variation (C k) (a k) P hk (deg k hk) u v

section Passage
variable {I : Type*} {l : Filter I}

/-- A fixed power uses only finitely many nonzero coefficient readings. -/
theorem score_tendsto_of_coefficients (C : Coeffs A) (k : ℕ)
    {v : I → AbsoluteValue A ℝ} (P : ∀ i, FlexPrice Plane (v i)) (Q : FlexPrice Plane av)
    (h : ∀ j, Tendsto (fun i => (P i).real C.layout (C.table j)) l
      (𝓝 (Q.real C.layout (C.table j)))) :
    Tendsto (fun i => C.score (P i) k) l (𝓝 (C.score Q k)) := by
  unfold Coeffs.score
  exact (Tendsto.finset_sup'_nhds_apply
    (f := fun j i => (P i).real C.layout (C.table j) - C.charge j)
    (g := fun j => Q.real C.layout (C.table j) - C.charge j)
    Finset.univ_nonempty (fun j _ => (h j).sub tendsto_const_nhds)).div_const (k : ℝ)

/-- At each fixed k the grid estimate may start at its own index. Take the
sample limit first, then k to infinity. The moving centers converge as well. -/
theorem grid_limit_of_fixed_powers [l.NeBot] (B : I → ℕ → ℝ) (z : I → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (grid : ∀ k : ℕ, 0 < k → ∀ᶠ i in l, |B i k - z i| ≤ e k)
    (fixed : ∀ k : ℕ, 0 < k → Tendsto (fun i => B i k) l (𝓝 (b k))) :
    ∃ y, GridLimit b e y ∧ Tendsto z l (𝓝 y) ∧
      Tendsto (fun p : ℕ × I => B p.2 p.1) ((atTop : Filter ℕ).curry l) (𝓝 y) := by
  have pair (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : |b m - b n| ≤ e m + e n := by
    refine le_of_tendsto ((fixed m hm).sub (fixed n hn)).abs ?_
    filter_upwards [grid m hm, grid n hn] with i hi hj
    exact grid_pair hi hj
  obtain ⟨y,hy⟩ := grid_limit_of_pairs he pair
  refine ⟨y,hy,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hδ : 0 < ε / 3 := by positivity
    obtain ⟨k,hk,hke⟩ := ((eventually_gt_atTop (0 : ℕ)).and (he.eventually_lt_const hδ)).exists
    filter_upwards [grid k hk, Metric.tendsto_nhds.mp (fixed k hk) _ hδ] with i hi hi'
    rw [Real.dist_eq] at hi' ⊢
    have h₂ := abs_sub_le (z i) (B i k) (b k)
    have h₃ := abs_sub_le (z i) (b k) y
    rw [abs_sub_comm (z i) (B i k)] at h₂
    linarith only [h₂,h₃,hi,hi',hke,hy.bound k hk]
  · refine tendsto_nhds.mpr fun U ho hu => ?_
    refine mem_curry_iff.mpr ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),hy.tendsto.eventually (ho.mem_nhds hu)]
      with k hk hU
    exact (fixed k hk) (ho.mem_nhds hU)

/-- Only coefficient prices are required to converge along the sample
filter. The polynomial prices and their limit are recovered from the grids. -/
theorem grid_limit_of_coefficients [l.NeBot] (C : ℕ → Coeffs A)
    {v : I → AbsoluteValue A ℝ} (P : ∀ i, FlexPrice Plane (v i)) (Q : FlexPrice Plane av)
    (W : ℝ) (s D : ℕ) (z : I → ℝ)
    (grid : ∀ k : ℕ, 0 < k → ∀ᶠ i in l, |(C k).score (P i) k - z i| ≤ gridError W s D k)
    (coeff : ∀ k : ℕ, 0 < k → ∀ j,
      Tendsto (fun i => (P i).real (C k).layout ((C k).table j)) l
        (𝓝 (Q.real (C k).layout ((C k).table j)))) :
    ∃ y, GridLimit (fun k => (C k).score Q k) (gridError W s D) y ∧ Tendsto z l (𝓝 y) ∧
      Tendsto (fun p : ℕ × I => (C p.1).score (P p.2) p.1)
        ((atTop : Filter ℕ).curry l) (𝓝 y) :=
  grid_limit_of_fixed_powers (b := fun k => (C k).score Q k)
    (fun i k => (C k).score (P i) k) z (gridError_tendsto W s D) grid
    (fun k hk => score_tendsto_of_coefficients (C k) k P Q (coeff k hk))

end Passage

/-- First take powers at fixed positive rear distance, then let the distance
grow. The grid widths need no uniform bound in the rear parameter. -/
theorem grid_rear_limit (B : ℝ → ℕ → ℝ) (p rear W : ℝ → ℝ) (s D : ℕ) (lo hi : ℝ)
    (grid : ∀ r : ℝ, 0 < r → ∀ k : ℕ, 0 < k → |B r k - p r| ≤ gridError (W r) s D k)
    (hc : ConvexOn ℝ (Ioi 0) (fun r => p r - rear r))
    (hb : ∀ r : ℝ, 0 < r → p r - rear r ∈ Icc lo hi) :
    ∃ y, Tendsto (fun r => p r - rear r) atTop (𝓝 y) ∧
      Tendsto (fun q : ℝ × ℕ => B q.1 q.2 - rear q.1)
        ((atTop : Filter ℝ).curry atTop) (𝓝 y) := by
  obtain ⟨y,hy⟩ := rear_limit _ lo hi hc hb
  refine ⟨y,hy,tendsto_nhds.mpr fun U ho hu => ?_⟩
  refine mem_curry_iff.mpr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),hy.eventually (ho.mem_nhds hu)] with r hr hU
  have hp := GridLimit.of_bound (b := B r) (x := p r) (gridError_tendsto (W r) s D) (grid r hr)
  exact (hp.tendsto.sub (tendsto_const_nhds (x := rear r))) (ho.mem_nhds hU)

section Cold
variable {K : Type} [Field K] [NumberField K]

/-- Quantitative version of `cold_power_limit`. Eliminate the auxiliary
loss for each pair separately, before sending either power to infinity. -/
theorem cold_grid_limit_of_joint (H : ColdPrice A) (ι : K →+* A) (v : FinPlace K)
    (C : ℕ → Coeffs A) (he : Tendsto e atTop (𝓝 0))
    (joint : ∀ m n : ℕ, 0 < m → 0 < n → ∀ η : ℝ, 0 < η →
      ∃ (t : ℝ) (S : H.Sample ι t v) (z : ℝ), (C m).close S η ∧ (C n).close S η ∧
        |(C m).score S.price.toFlexPrice m - z| ≤ e m ∧
        |(C n).score S.price.toFlexPrice n - z| ≤ e n) :
    ∃ y, GridLimit (fun k => (C k).score H.toPrice.toFlexPrice k) e y := by
  refine grid_limit_of_pairs he fun m n hm hn => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t,S,z,hcm,hcn,hzm,hzn⟩ := joint m n hm hn _ (half_pos hε)
  have em := abs_le.mp (score_close _ S (half_pos hε).le hcm hm)
  have en := abs_le.mp (score_close _ S (half_pos hε).le hcn hn)
  have ez := abs_le.mp (grid_pair hzm hzn)
  rw [abs_le]
  constructor <;> linarith only [em.1,em.2,en.1,en.2,ez.1,ez.2]

/-- The dense set may depend on the sample and temperature. Obtain the two
local estimates at the required real weight from the very same sample. -/
theorem cold_weight_grid {H : ColdPrice K} (pf : H.ProductFormulaAt (RingHom.id K))
    (v : FinPlace K) (C : ℕ → Coeffs K) (a : ∀ k, (C k).idx → Fin s → ℕ)
    (W : ℝ) (D : ℕ)
    (grid : ∀ t : ℝ, 0 < t → ∀ S : H.Sample (RingHom.id K) t v,
      ∃ E : Set (Fin s → ℝ), Dense E ∧ ∀ w ∈ E, ∃ z : ℝ, ∀ k : ℕ, 0 < k →
        |weightedScores C a S.price.toFlexPrice k w - z| ≤ gridError W s D k) :
    ∃ p : (Fin s → ℝ) → ℝ, Continuous p ∧
      TendstoUniformly (weightedScores C a H.toPrice.toFlexPrice) p atTop ∧
      ∀ w, GridLimit (fun k => weightedScores C a H.toPrice.toFlexPrice k w)
        (gridError W s D) (p w) := by
  refine real_weight_grid C a H.toPrice.toFlexPrice W D dense_univ ?_
  intro w _
  let T (k : ℕ) := (C k).atWeight (a k) w
  have joint (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (η : ℝ) (hη : 0 < η) :
      ∃ (t : ℝ) (S : H.Sample (RingHom.id K) t v) (z : ℝ),
        (T m).close S η ∧ (T n).close S η ∧
        |(T m).score S.price.toFlexPrice m - z| ≤ gridError W s D m ∧
        |(T n).score S.price.toFlexPrice n - z| ≤ gridError W s D n := by
    obtain ⟨t,ht,S,hcm,hcn⟩ := close_pair pf v (T m) (T n) hη
    obtain ⟨E,hd,hE⟩ := grid t ht S
    obtain ⟨p,_,_,hp⟩ := real_weight_grid C a S.price.toFlexPrice W D hd hE
    exact ⟨t,S,p w,hcm,hcn,(hp w).bound m hm,(hp w).bound n hn⟩
  obtain ⟨y,hy⟩ := cold_grid_limit_of_joint H (RingHom.id K) v T (gridError_tendsto W s D) joint
  exact ⟨y,hy.bound⟩

end Cold

end FLT215.Tables

#print axioms FLT215.Tables.gridError_tendsto
#print axioms FLT215.Tables.GridLimit.of_bound
#print axioms FLT215.Tables.GridLimit.eq_of_bound
#print axioms FLT215.Tables.grid_limit_of_pairs
#print axioms FLT215.Tables.grid_limit_of_dense
#print axioms FLT215.Tables.dense_scaled_rat_weights
#print axioms FLT215.Tables.weighted_score_continuous
#print axioms FLT215.Tables.weighted_score_variation
#print axioms FLT215.Tables.real_weight_grid
#print axioms FLT215.Tables.real_weight_grid_of_scaled_rat
#print axioms FLT215.Tables.weight_limit_variation
#print axioms FLT215.Tables.score_tendsto_of_coefficients
#print axioms FLT215.Tables.grid_limit_of_fixed_powers
#print axioms FLT215.Tables.grid_limit_of_coefficients
#print axioms FLT215.Tables.grid_rear_limit
#print axioms FLT215.Tables.cold_grid_limit_of_joint
#print axioms FLT215.Tables.cold_weight_grid
