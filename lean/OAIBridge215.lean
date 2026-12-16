module

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
public import OAI.NumberTheory.Beal.Gauss.Core
public import OAI.NumberTheory.Beal.Gauss.Calm
public import OAI.NumberTheory.Beal.WindowPrice.Candidate
public import OAI.NumberTheory.Beal.WindowPrice.Existence
public import OAI.NumberTheory.Beal.WindowPrice.Recession
public import OAI.NumberTheory.Beal.Calibration.TreeSelect
public import OAI.NumberTheory.Beal.Calibration.TaperThermal
public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.SpectralBound.Setup
public import OAI.NumberTheory.Beal.SpectralBound.TotalCost
public import OAI.NumberTheory.Beal.NeutralSubstitution.Rule
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Degree.Segre
import OAI.NumberTheory.Beal.Gauss.Extend
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Beal.Width.Result
import OAI.NumberTheory.Beal.Calibration.MoveCosts
import OAI.NumberTheory.Beal.Calibration.PrimedEval
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.Calibration.PolarProof
import OAI.NumberTheory.Beal.Calibration.Sweep
import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.NeutralSubstitution
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import OAI.NumberTheory.Beal.Rate.Tactic
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import all OAI.NumberTheory.Beal.Gauss.MeanFormula
import all OAI.NumberTheory.Beal.Gauss.Existence
import all OAI.NumberTheory.Beal.WindowPrice.Candidate
import all OAI.NumberTheory.Beal.WindowPrice.Reduce
import all OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
import all OAI.NumberTheory.Beal.Calibration.Taper
import all OAI.NumberTheory.Beal.Calibration.TreePrice
import all OAI.NumberTheory.Beal.Calibration.TreeSelect
import all OAI.NumberTheory.Beal.SpectralBound.WarmComparisons
import all OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate

/-!
# The OAI price construction relevant to Proposition 21.5

The input here is a specified `ColdPrice` with `ProductFormula`. The final
statement concerns OAI tests, packets and spectral inputs. The correspondence
still required for `cond:tree` in the English manuscript is listed below.

The `import all` lines access proof lemmas of the supplied OAI revision.
The public conclusions of `core_of_prices`, `Frame.reduce` and `source`
forget respectively the original price, the frame and the warm ordinates.
We retain those witnesses. No arithmetic solution is an input to this file.
-/

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open WindowPrice Cone Filter
open scoped Classical BigOperators Topology

namespace OAIBridge215

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {i : K →+* F} {H : ColdPrice F}

/-- The original price survives on constant tensors, including the zero tensor. -/
@[expose] public def Preserves (H : ColdPrice F) (S : Gauss.System i) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → F),
    S.cold.price.val L (S.arena.emb ∘ T) = H.val L T

section Base
variable [Algebra.IsAlgebraic ℚ F]

-- Clear a single denominator for all entries before using exactness on integers.
private theorem preserves_of_integral (S : Gauss.System i)
    (h : ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → F},
      (∀ x, IsIntegral ℤ (T x)) → S.cold.price.real L (S.arena.emb ∘ T) = H.real L T) :
    Preserves H S := by
  intro X _ L T
  letI := Fintype.ofFinite X
  choose d hd hi using fun x => Gauss.denominator (T x)
  let c : ℤ := ∏ x, d x
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hd x
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have hint (x : X) : IsIntegral ℤ (((c : F) • T) x) := by
    obtain ⟨k, hk⟩ : d x ∣ c := Finset.dvd_prod_of_mem d (Finset.mem_univ x)
    change IsIntegral ℤ ((c : F) * T x)
    rw [hk, Int.cast_mul, mul_comm (d x : F), mul_assoc]
    exact (isIntegral_intCast k).mul (hi x)
  have integral (U : X → F) (hu : ∀ x, IsIntegral ℤ (U x)) :
      S.cold.price.val L (S.arena.emb ∘ U) = H.val L U := by
    rcases eq_or_ne U 0 with rfl | hn
    · rw [show S.arena.emb ∘ (0 : X → F) = 0 from funext fun _ => map_zero _]
      simp
    have he : S.arena.emb ∘ U ≠ 0 := by simpa [funext_iff] using hn
    rw [S.cold.price.val_eq_real _ he, H.val_eq_real _ hn, h L hu]
  have he := integral ((c : F) • T) hint
  have map : S.arena.emb ∘ ((c : F) • T) = S.arena.emb (c : F) • (S.arena.emb ∘ T) :=
    funext fun x => map_mul S.arena.emb (c : F) (T x)
  simp only [map, S.cold.price.val_smul, H.val_smul, S.cold_emb, trivAV_eq_one hc',
    logBot_one, zero_add] at he
  exact he

/-- Keep the equality witness in `Gauss.core_of_prices` when assembling the core. -/
public theorem core_from_base (pf : H.ProductFormula) (i : K →+* F) :
    ∃ S : Gauss.System i, Gauss.Core S ∧ Preserves H S := by
  obtain ⟨B, _, _, a, ha⟩ := Gauss.exists_extending F
  obtain ⟨p, hp, eq⟩ := Gauss.cold pf ha i
  choose b M hr hm using Gauss.thermal pf ha i
  let S : Gauss.System i := {
    B := B
    arena := a
    cold := p
    Ω := fun v t => (b t v).Ω
    lab := fun {v t} => (b t v).lab
    mean := fun v t => M t v
    cold_emb := eq.av
    av_base := fun ht => (hm _ ht).1 _
    generic_cold := hp.generic
    generic_lab := fun {v t} s => ((b t v).good s).generic }
  refine ⟨S, ?_, preserves_of_integral S eq⟩
  refine ⟨hp, fun {v t} => (b t v).good, ?_, ?_, ?_, ?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (eq L hT).ge
  · intro X _ L T hT g hg
    change (p.scale hg).price.real L (a.emb ∘ T) = p.price.real _ _
    rw [PriceAt.scale_real, eq _ hT, eq _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn, H.val_eq_real _ hn, scaleBot_coe, WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X, L, T, hn, hi, m, h⟩ V

end Base

-- The induction in Frame.reduce, with the stronger conclusion BEFORE assembly.
private theorem all_tests [Profiles] (F₀ : WindowPrice.Frame K)
    (literal : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F₀.OK t) :
    ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), F₀.OK t := by
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact literal t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact F₀ t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow F₀ t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg

/-- One arena, one zoom and the actual averages used to price every test. -/
public structure Realization (H : ColdPrice F) (i : K →+* F) (v₀ : FinPlace K) where
  S : Gauss.System i
  core : Gauss.Core S
  preserves : Preserves H S
  valid : S.Valid
  Z : Gauss.Zoom S
  sheet : Z.WindowProtocol
  P : WindowPrice.System K
  base : P.v₀ = v₀
  cold : P.C = TestPrice.mean factorMean (fun g => (Pool.frozen Z v₀ g).testPrice)
  warm (v : FinPlace K) {κ : ℝ} (hk : 0 < κ) :
    P.W v κ = TestPrice.mean factorMean (Pool.thermal Z v hk)
  same (g : Factor) : (Pool.frozen Z v₀ g).testPrice.SameTaps P.C

private theorem assemble [Profiles] {S : Gauss.System i} (hc : Gauss.Core S)
    (he : Preserves H S) (hs : S.Valid) (Z : Gauss.Zoom S) (hz : Z.WindowProtocol)
    (v₀ : FinPlace K) : Nonempty (Realization H i v₀) := by
  let F₀ := Pool.frame Z v₀
  have h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), F₀.OK t :=
    all_tests F₀ (fun _ => Pool.literal Z v₀ hz)
  let P : WindowPrice.System K := {
    C := F₀.C
    W := F₀.W
    v₀ := F₀.v₀
    C_transfer' := F₀.ice.reindex (fun j => ⟨F₀.lab j, fun ht => (h _).same j ht⟩)
      (fun _ => rfl)
    W_transfer := F₀.warm
    C_scale := fun hg t => (h t).hom hg
    dom := fun v _ hk _ ht => (h _).dom v hk ht
    pf := fun hk _ _ ht => (h _).pf hk ht }
  refine ⟨⟨S, hc, he, hs, Z, hz, P, rfl, rfl, ?_, ?_⟩⟩
  · intro v κ hk
    change (Pool.frame Z v₀).W v κ = _
    simp only [Pool.frame, dif_pos hk]
  · intro g X _ _ A t ht
    exact (h t).same g ht

/-- No additional analytic typeclasses are assumptions of this construction. -/
public theorem from_base [Algebra.IsAlgebraic ℚ F] (pf : H.ProductFormula)
    (i : K →+* F) (v₀ : FinPlace K) : Nonempty (Realization H i v₀) := by
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨S, hc, he⟩ := core_from_base pf i
  have hs := Gauss.valid hc
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  exact assemble hc he hs Z (Z.sheet hs sensorFormula) v₀

/-! ## Comparisons on a finite list of OAI requests -/

public theorem window_laws {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    L.WindowLaws := by
  have := Cone.costs
  have := bose
  have := profiles
  exact inferInstance

-- A coordinate may stand for an entire affine expression of joint costs.
-- In particular a repeated price can occur with either sign in that expression.
private theorem sum_transfer {J : Type} {Y : J → Type} (ne : ∀ j, Nonempty (Y j))
    (b : J → TestPrice K) (lab : ∀ j, Y j → TestPrice K)
    (tr : ∀ j, (b j).Transfer (lab j)) (f : J → TestPrice K → ℝ)
    (hf : ∀ j, TestPrice.Aff (f j)) (s : Finset J) (c : ℝ)
    (h : ∀ y : ∀ j, Y j, ∑ j ∈ s, f j (lab j (y j)) ≤ c) :
    ∑ j ∈ s, f j (b j) ≤ c := by
  induction s using Finset.induction_on generalizing c with
  | empty => simpa only [Finset.sum_empty] using h (fun j => Classical.choice (ne j))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← le_sub_iff_add_le]
    refine (tr j).le (hf j) (.const _) fun yj => ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine ih _ fun y => ?_
    have hu := h (Function.update y j yj)
    rw [Finset.sum_insert hj, Function.update_self] at hu
    rw [le_sub_iff_add_le']
    refine le_trans (le_of_eq (congrArg (fun t => f j (lab j yj) + t) ?_)) hu
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]

/-- A joint affine bound with ONE outer factor and a tuple of inner samples.
Group occurrences at a common place and temperature in one `f j`. Both the
finite index set and all the affine forms are chosen after the realization.
Only the final affine expressions have to survive the averaging. -/
public theorem Realization.joint_affine {v₀ : FinPlace K} (R : Realization H i v₀)
    {J : Type} [Fintype J] (v : J → FinPlace K) (κ : J → ℝ) (hk : ∀ j, 0 < κ j)
    (f₀ : TestPrice K → ℝ) (f : J → TestPrice K → ℝ)
    (hf₀ : TestPrice.Aff f₀) (hf : ∀ j, TestPrice.Aff (f j)) {c : ℝ}
    (h : ∀ (g : Factor) (z : ∀ j, R.Z.Z (v j) (κ j)),
      f₀ (Pool.frozen R.Z v₀ g).testPrice +
        ∑ j, f j (Pool.scaledWarm R.Z (v j) (hk j) g (z j)).testPrice ≤ c) :
    f₀ R.P.C + ∑ j, f j (R.P.W (v j) (κ j)) ≤ c := by
  have := Cone.costs
  have := bose
  have := profiles
  let cold := fun g => (Pool.frozen R.Z v₀ g).testPrice
  let warm := fun j => Pool.thermal R.Z (v j) (hk j)
  have ec : f₀ R.P.C = factorMean (fun g => f₀ (cold g)) := by
    rw [R.cold]
    exact hf₀.mean_eq _ _
  have ew (j) : f j (R.P.W (v j) (κ j)) = factorMean (fun g => f j (warm j g)) := by
    rw [R.warm _ (hk j)]
    exact (hf j).mean_eq _ _
  have es : (∑ j, f j (R.P.W (v j) (κ j))) =
      ∑ j, factorMean (fun g => f j (warm j g)) :=
    Finset.sum_congr rfl fun j _ => ew j
  rw [ec, es,
    ← factorMean.sum Finset.univ (fun j g => f j (warm j g)), ← factorMean.add]
  have bc : Mean.Bdd (fun g => f₀ (cold g)) :=
    hf₀.bdd (fun g => (Pool.frozen R.Z v₀ g).testPrice_at)
  have bw : Mean.Bdd (fun g => ∑ j, f j (warm j g)) :=
    Mean.Bdd.sum Finset.univ (fun j g => f j (warm j g)) fun j _ =>
      (hf j).bdd (Pool.thermal_at R.Z (v j) (hk j))
  refine factorMean.le_const (bc.add bw) fun g => ?_
  change f₀ (cold g) + (∑ j, f j (warm j g)) ≤ c
  rw [← le_sub_iff_add_le']
  refine sum_transfer (Y := fun j => R.Z.Z (v j) (κ j))
    (fun j => (R.Z.mean (v j) (κ j)).nonempty) (fun j => warm j g)
    (fun j z => (Pool.scaledWarm R.Z (v j) (hk j) g z).testPrice)
    (fun j => TestPrice.mean_transfer _ (fun z =>
      (Pool.scaledWarm R.Z (v j) (hk j) g z).testPrice_at)) f hf _ _ ?_
  exact fun z => le_sub_iff_add_le'.mpr (h g z)

private theorem linear_affine {I : Type} [Fintype I] (L : StrongDual ℝ (I → ℝ))
    (f : TestPrice K → I → ℝ) (hf : ∀ a, TestPrice.Aff (fun b => f b a)) :
    TestPrice.Aff (fun b => L (f b)) := by
  have expand (b : TestPrice K) : L (f b) = ∑ a, f b a * L (Pi.single a 1) := by
    have he : (∑ a, f b a • (Pi.single a 1 : I → ℝ)) = f b := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← he]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [expand]
  exact TestPrice.Aff.sum Finset.univ fun a _ => (hf a).mul_const _

/-- Finite simultaneous passage on OAI laboratory prices. For any finite
list of affine observables (coordinates `I`), a single probability vector
of support size at most `card I + 1` approximates all coordinates in sup
distance. Each draw uses one
scale for all observations, and one thermal sample per index in `J`.
All these labs still use the same underlying ultrafilter `R.Z.U`. -/
public theorem Realization.finite_draws {v₀ : FinPlace K} (R : Realization H i v₀)
    {I J : Type} [Fintype I] [Fintype J] (v : J → FinPlace K) (κ : J → ℝ)
    (hk : ∀ j, 0 < κ j) (f₀ : TestPrice K → I → ℝ) (f : J → TestPrice K → I → ℝ)
    (hf₀ : ∀ a, TestPrice.Aff (fun b => f₀ b a))
    (hf : ∀ j a, TestPrice.Aff (fun b => f j b a)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : Type) (_ : Fintype D) (w : D → ℝ) (g : D → Factor)
      (z : D → ∀ j, R.Z.Z (v j) (κ j)),
      Fintype.card D ≤ Fintype.card I + 1 ∧ (∀ d, 0 < w d) ∧ ∑ d, w d = 1 ∧
      dist (f₀ R.P.C + ∑ j, f j (R.P.W (v j) (κ j)))
        (∑ d, w d • (f₀ (Pool.frozen R.Z v₀ (g d)).testPrice +
          ∑ j, f j (Pool.scaledWarm R.Z (v j) (hk j) (g d) (z d j)).testPrice)) < ε := by
  let draw (p : Factor × (∀ j, R.Z.Z (v j) (κ j))) :=
    f₀ (Pool.frozen R.Z v₀ p.1).testPrice +
      ∑ j, f j (Pool.scaledWarm R.Z (v j) (hk j) p.1 (p.2 j)).testPrice
  let target := f₀ R.P.C + ∑ j, f j (R.P.W (v j) (κ j))
  have hc : target ∈ closure (convexHull ℝ (Set.range draw)) := by
    by_contra hout
    obtain ⟨L,c,hl,ht⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull _ _).closure isClosed_closure hout
    apply ht.not_ge
    unfold target
    rw [map_add, map_sum]
    refine R.joint_affine v κ hk (fun b => L (f₀ b)) (fun j b => L (f j b))
      (linear_affine L f₀ hf₀) (fun j => linear_affine L (f j) (hf j)) ?_
    intro g z
    have hin : draw (g,z) ∈ closure (convexHull ℝ (Set.range draw)) :=
      subset_closure (subset_convexHull ℝ _ (Set.mem_range_self _))
    simpa only [draw, map_add, map_sum] using (hl _ hin).le
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hc ε hε
  obtain ⟨D,fin,b,w,hb,hi,hw,hs,rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hcard : Fintype.card D ≤ Fintype.card I + 1 := by
    have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range b)) ≤
        Module.finrank ℝ (I → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_pi] at hdim
    exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)
  choose p hp using fun d => Set.mem_range.mp (hb (Set.mem_range_self d))
  refine ⟨D,fin,w,fun d => (p d).1,fun d => (p d).2,hcard,hw,hs,?_⟩
  have eq : b = fun d => draw (p d) := funext fun d => (hp d).symm
  rw [eq] at he
  exact he

section Tests
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {κ : ℝ}

/-- The comparison subset may omit denominator places. The extra charge
is the weighted sum of `cut.J.mass * (slope * band.width)` per omitted
window occurrence. This is the OAI version of `en:samp-inequality`. -/
public theorem pf_subset (P : WindowPrice.System K) (hk : 0 < κ)
    {V U : Finset (FinPlace K)} (hu : U ⊆ V) {t : Test K A} (ht : t.Covered V) :
    (∑ v ∈ U, v.place.weight * (P.C.cost t - (P.W v κ).cost t)) +
        P.C.cost t - P.C.cost (t.discount κ) ≤
      κ * t.fee + ∑ v ∈ V \ U, v.place.weight * t.premium v κ := by
  have := Cone.costs
  have := bose
  have := profiles
  have h := P.pf hk ht
  rw [← Finset.sum_sdiff hu] at h
  have e : -(∑ v ∈ V \ U, v.place.weight * (P.C.cost t - (P.W v κ).cost t)) ≤
      ∑ v ∈ V \ U, v.place.weight * t.premium v κ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (P.dom_premium v hk t))
      v.place.weight_pos.le
  linarith only [h, e]

/-- Joint background retained. This also works at the limiting cold oracle. -/
public theorem exact_tap {v : FinPlace K} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (d : ℝ) (ha : a.m = 0) :
    Tendsto (fun n : ℕ => b.cost (t + Test.tap {a with m := n+1} d)) atTop
      (𝓝 (b.cost (t + Test.tap a d))) := by
  have := Cone.costs
  have := bose
  have := profiles
  exact tap_limit hb t a d ha

/-- Every price here has OAI's reading laws, including joint interpolation,
independent products, and equality on all tap-only tests across temperatures. -/
public theorem local_prices (P : WindowPrice.System K) (v : FinPlace K) (hk : 0 < κ) :
    P.C.At P.v₀ 0 ∧ (P.W v κ).At v κ ∧ (P.W v κ).SameTaps P.C :=
  ⟨P.C_transfer, P.W_transfer v hk, fun ht => P.taps v hk ht⟩

/-- The independent copy uses the product environment. -/
public theorem independent {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    {v : FinPlace K} {b : TestPrice K} (hb : b.At v κ) (t : Test K A) (u : Test K B) :
    b.cost (t.pull Env.local_fst + u.pull Env.local_snd) = b.cost t + b.cost u := by
  have := Cone.costs
  have := bose
  have := profiles
  exact hb.cost_prod t u

-- Leave the markers at full depth on the doubled endpoint. Their depths
-- in the residual are (1 - 2r) + r, and the remaining r is charged warm.
private theorem split_markers (P : WindowPrice.System K) (v : FinPlace K) (hk : 0 < κ)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1/2)) (m : Test K A)
    {u t t₂ : Test K A} (ht : t.Pure) (hm : Test.Mix (1/2) (1/2) u t₂ t) :
    (P.W v κ).cost (m + t) ≤ (P.W v κ).cost (m.scale r) +
      (1-2*r) * P.C.cost (m+t) + r * P.C.cost (m+t₂) + r * P.C.cost u := by
  have := Cone.costs
  have := bose
  have := profiles
  have h₁ : Test.Mix 1 1 (m.scale r) (m.scale (1-r)) m := by
    simpa using Test.Mix.scale (a := 1) (b := 1) (r := r) (s := 1-r) (t := 1) m (by ring)
  have h₂ : Test.Mix (1-2*r) (2*r) m (m.scale (1/2)) (m.scale (1-r)) := by
    simpa using Test.Mix.scale (a := 1-2*r) (b := 2*r)
      (r := 1) (s := 1/2) (t := 1-r) m (by ring)
  have h₃ : Test.Mix (1/2) (1/2) (m.scale 0) m (m.scale (1/2)) := by
    simpa using Test.Mix.scale (a := 1/2) (b := 1/2) (r := 0) (s := 1) (t := 1/2) m (by ring)
  have e : (P.W v κ).cost (m.scale r + t.scale 0) = (P.W v κ).cost (m.scale r) :=
    (P.W_transfer v hk).cost_congr fun L => by
      rw [Test.read_add, ht.read_scale_zero, sup_bot_eq]
  have h₄ := P.C_mix (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (h₃.add hm)
  rw [P.C_scale_zero_add] at h₄
  have h₅ := P.C_mix (by linarith [hr.2] : 0 ≤ 1-2*r) (by linarith [hr.1])
    (h₂.add (Test.Mix.refl t (2*r)))
  refine (P.recession v hk (h₁.add (Test.Mix.pad_left t))).trans ?_
  rw [e]
  linarith only [h₅, mul_le_mul_of_nonneg_left h₄ hr.1]

end Tests

/-! ## One fixed system for every input and every ready state -/

open Calibration Spectral SpectralBound

section Interpolation
open ProbeCalculus NumberField Matrix
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

private theorem mix_taps {a b c : Act K s.m} {u w : ℝ} (hw : u + w = 1)
    (ha : a.mat = c.mat) (hb : b.mat = c.mat)
    (hh : ∀ i, c.h i = u * a.h i + w * b.h i) :
    Test.Mix u w (S.taps a) (S.taps b) (S.taps c) := by
  simp only [State.taps_eq, State.resp, ha, hb, State.ask]
  refine Test.Mix.sum fun j _ => Test.Mix.sum fun i _ => .run ?_
  apply le_of_eq
  rw [hh i]
  linear_combination -(S.d j.1) * hw

/-- Exact basal coordinates supply the zero-increment cipher, in each lab. -/
public theorem basal_le {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ) :
    b.cost (S.taps (.pure s 0 0)) ≤ b.cost (S.taps .idle) := by
  have := Cone.costs
  have := bose
  have := profiles
  refine hb.cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  rw [State.sees_taps] at hx ⊢
  refine ⟨hx.1, fun j i => ?_⟩
  have h := hx.2 j
  simp only [State.resp_idle] at h
  simp only [Act.idle, add_zero] at h
  have hi : (Act.pure s 0 0).h i = 0 := by
    rcases i with ((i | i) | i) <;> rfl
  rw [hi, add_zero]
  exact World.hasTapMod_mulVec (x := fun n w => S.primed j (x n w))
    (Act.pure s 0 0).mat h i

/-- The far inequality in `eq:interpolation`, for the actual OAI states.
Only increments are doubled. No marker or basal depth is doubled. -/
public theorem far_interpolation [Nonempty A] (hq : 0 < q) (P : WindowPrice.System K)
    (v : FinPlace K) (U t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1/2)) :
    S.cost (P.W v S.κ) (S.pureTest U t) ≤
      S.cost (P.W v S.κ) (S.marks.scale r) + (1-2*r) * S.cost P.C (S.pureTest U t) +
      r * S.cost P.C (S.pureTest (2*U) (2*t)) + r * S.cost P.C (S.taps .idle) := by
  have hm : Test.Mix (1/2) (1/2) (S.taps (.pure s 0 0))
      (S.taps (.pure s (2*U) (2*t))) (S.taps (.pure s U t)) := by
    refine mix_taps S (by norm_num) rfl rfl ?_
    rintro ((i | i) | i) <;> simp [Act.pure, Act.xOnly, pureH] <;> ring
  simp only [State.cost, State.pureTest, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (S.denom_pos hq).le
  exact (split_markers P v S.κ_pos hr S.marks (S.taps_taps _).pure hm).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (basal_le S P.C_transfer) hr.1))

/-- Vary the weight while keeping the flag rows and both blocks of signals. -/
@[expose] public def mixedAt (s : Input K) (v : FinPlace K) (U t w : ℝ) : Act K s.m where
  mat := (Act.mix s U t v).mat
  h := Sum.elim (Sum.elim (fun _ => U) ![t + w/2, t - w/2]) (fun _ => 0)

-- At weight zero the two flag rows are read to exactly the same height.
-- Their integral change of basis therefore works inside any background.
private theorem zero_read {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (p p' : FinPlace K) (U t : ℝ) :
    (S.taps (mixedAt s p U t 0)).read L ≤ (S.taps (mixedAt s p' U t 0)).read L := by
  refine Read.le_iff.mpr fun W x hx => ?_
  rw [State.sees_taps] at hx ⊢
  refine ⟨hx.1, fun j => ?_⟩
  have resp (v : FinPlace K) (a : S.P.Assign) :
      S.resp (mixedAt s v U t 0) j a = Sum.elim
        (Sum.elim (cipherVal s (S.X j a + S.Z j a)) (flagVal s v (S.X j a + S.Z j a)))
        (S.Z j a) := S.resp_mix j a U t v
  have height (v : FinPlace K) (i : Fin 2) :
      (mixedAt s v U t 0).h (.inl (.inr i)) = t := by
    fin_cases i <;> simp [mixedAt]
  have h := hx.2 j
  simp only [resp] at h ⊢
  rintro ((i | i) | i)
  · exact h (.inl (.inl i))
  · let M (v : FinPlace K) := (s.flag v).mat.map fun z => (z : 𝓞 K)
    let Y : W.Val (fun _ => Fin 2 → 𝓞 K) :=
      fun n w k => (S.X j (x n w) + S.Z j (x n w)) (.inr k)
    have hu : IsUnit (M p') := by
      rw [isUnit_iff_isUnit_det]
      change IsUnit ((Int.castRingHom (𝓞 K)).mapMatrix (s.flag p').mat).det
      rw [← RingHom.map_det, (s.flag p').det, _root_.map_one]
      exact isUnit_one
    have hy (k) : W.HasTapMod S.P.angle.cut (S.d j.1 + t) 0
        (fun n w => (M p' *ᵥ Y n w) k) := by
      have hk := h (.inl (.inr k))
      rw [height] at hk
      simpa only [M, Y, mulVec, dotProduct, Matrix.map_apply, Sum.elim_inl,
        Sum.elim_inr, flagVal, zsmul_eq_mul] using hk
    rw [height]
    simpa only [M, Y, mulVec, dotProduct, Matrix.map_apply, Sum.elim_inl,
      Sum.elim_inr, flagVal, zsmul_eq_mul] using
      World.hasTapMod_mulVec (x := Y) (M p) ((World.hasTapMod_mulVec_iff (x := Y) hu).mp hy) i
  · exact h (.inr i)

/-- A common zero-weight endpoint, with arbitrary retained background. -/
public theorem common_zero {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ)
    (B : Test K S.P.env) (p p' : FinPlace K) (U t : ℝ) :
    b.cost (B + S.taps (mixedAt s p U t 0)) = b.cost (B + S.taps (mixedAt s p' U t 0)) := by
  refine hb.cost_congr fun L => ?_
  rw [Test.read_add, Test.read_add, le_antisymm (zero_read S L p p' U t) (zero_read S L p' p U t)]

/-- The interpolation in a fixed flag basis is valid before any calibration. -/
public theorem mixed_interpolation [Nonempty A] (hq : 0 < q) (P : WindowPrice.System K)
    (v : FinPlace K) (U t W γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hw : (s.flag v).w = γ * W) :
    S.cost (P.W v S.κ) (S.mixTest U t v) ≤
      (1-γ) * S.cost P.C (S.marks + S.taps (mixedAt s P.v₀ U t 0)) +
      γ * S.cost P.C (S.marks + S.taps (mixedAt s v U t W)) := by
  have := Cone.costs
  have := bose
  have := profiles
  have hm : Test.Mix (1-γ) γ (S.taps (mixedAt s v U t 0))
      (S.taps (mixedAt s v U t W)) (S.taps (.mix s U t v)) := by
    refine mix_taps S (by ring) rfl rfl ?_
    rintro ((i | i) | i)
    · simp [mixedAt, Act.mix, flagH] <;> ring
    · fin_cases i <;> simp [mixedAt, Act.mix, flagH, hw] <;> ring
    · simp [mixedAt, Act.mix]
  have hp : (S.mixTest U t v).Pure :=
    (Test.all_add ..).mpr ⟨S.marks_pure, (S.taps_taps _).pure⟩
  simp only [State.cost, ← mul_div_assoc, ← add_div]
  rw [common_zero S P.C_transfer S.marks P.v₀ v U t]
  exact div_le_div_of_nonneg_right ((P.dom v S.κ_pos hp).trans
    (P.C_transfer.mix hγ ((Test.Mix.refl S.marks γ).add hm))) (S.denom_pos hq).le

end Interpolation

/-- `Record` contains neutral substitution, archive dominance, the archive
with reserve, recession, near and far savings, and exchange. Its `W` here
is fixed by the system even when the state or reserve modulus changes. -/
public structure Comparisons (P : WindowPrice.System K) (s : Input K) : Prop where
  saturated {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    L.testPrice.SameTaps P.C → Segre.Saturated L.series
  width : Width.API P.C.cost
  sweep : ∀ᶠ g : Rate in atTop, SweepUpper K g P.C.cost
  moves : MovesAPI s
  polar : Polar s P.C
  taper : Taper s P.C.cost
  selection : Calibration.Tree.Selection s P.C
  calibrated : Calibrated s P.C
  rule : NeutralSubstitution.Rule P s
  prepared : ∃ z : Scene s, Prepared z
  records {z : Scene s} (hz : Prepared z) {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) (m : ℕ) (Y : ℝ) :
    Ready z S m Y → Record z S m Y P.C (fun v => P.W v S.κ)

public theorem comparisons [IsGalois ℚ K] (P : WindowPrice.System K) (s : Input K) :
    Comparisons P s := by
  have := Cone.costs
  have := bose
  have := profiles
  have := Jets.jets K
  have := Degree.segreTheory
  have width := Width.of_saturated P (fun L h => Segre.saturated P L h)
  have sweep := Calibration.sweepUpper K P
  have selection := Calibration.Tree.selection (C := P.C) s width sweep
  have moves := Calibration.movesAPI s
  have polar := Calibration.polar s P
  have taper := Calibration.taper P s
  have rule := NeutralSubstitution.rule PrimeEstimate.result P s
  exact {
    saturated := fun L h => Segre.saturated P L h
    width := width
    sweep := sweep
    moves := moves
    polar := polar
    taper := taper
    selection := selection
    calibrated := Calibration.Tree.calibration_of_selection selection moves polar taper
    rule := rule
    prepared := exists_prepared s
    records := by
      intro z hz q A _ _ S m Y hr
      exact SpectralBound.record P hz hr rule }

variable {P : WindowPrice.System K} {s : Input K}

public theorem Comparisons.source (h : Comparisons P s) : Source s P.C := by
  obtain ⟨z, hz⟩ := h.prepared
  exact ⟨z, fun S m Y hr => ⟨_, h.records hz S m Y hr⟩⟩

/-- Combine the neutral comparison with the product formula on the whole
archive-plus test. The old-marker fee occurs only once for the full set
of near places, even though `Record.archivePlus` is stated pointwise. -/
public theorem Comparisons.joint (h : Comparisons P s) {z : Scene s} (hz : Prepared z)
    {q m : ℕ} {Y : ℝ} {A : Type} [Fintype A] [Nonempty A] {S : State s q A}
    (hr : Ready z S m Y) (V : Finset (FinPlace K)) (hd : Disjoint z.small V) :
    (∑ v ∈ z.small, v.place.weight * (S.cost P.C (S.pureTest z.U z.t) -
      S.cost (P.W v S.κ) (S.flagTest z.U z.t v))) +
    (∑ v ∈ V, v.place.weight * (S.cost P.C (S.pureTest z.U z.t) -
      S.cost (P.W v S.κ) (S.pureTest z.U z.t))) +
    (∑ v ∈ z.small, v.place.weight * (S.cost P.C (S.archivePlus m Y) -
      S.cost (P.W v S.κ) (S.archivePlus m Y))) ≤
    S.cost P.C (S.pureTest z.U (z.t - s.band.width)) - S.cost P.C (S.pureTest z.U z.t) +
      S.κ * S.marks.fee / S.denom + S.κ * S.oldMarks.fee / S.denom := by
  refine add_le_add ((h.records hz S m Y hr).neutral V hd) ?_
  simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (S.denom_pos hr.q_pos).le
  simpa only [State.fee_archivePlus] using P.pf_pure S.κ_pos z.small (S.archivePlus_pure m Y)

section Nodes
open Calibration.Tree

variable {D l : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]

public theorem letters (m : ℕ) : Fintype.card (Letter m) = 2 * (m + 4) := by
  simp only [Letter, Coord, XCoord, Fintype.card_sum, Fintype.card_fin]
  omega

/-- A constraint on mapping every marked conjugate to the first letter.
Coincident slots force equality of the corresponding conjugated signals. -/
public theorem slot_signal (s : Input K) (τ σ : K ≃ₐ[ℚ] K) (h : s.slot τ = s.slot σ)
    (j : Fin 2) : τ (s.x j : K) = σ (s.x j : K) := by
  rw [← s.slot_eq τ j, ← s.slot_eq σ j, h]

/-- The identical cold system prices an edge and its erased version. The
normalization changes by the alphabet size, which is 16 when `s.m = 4`. -/
public theorem edge_prices (r : Run s P.C D g ε) (l : ℕ) (x : Node K A J) (a : Move s D) :
    (r.snap l x).cost P.C (a.test (r.snap l x)) =
        Fintype.card (Letter s.m) * r.price (r.child l x a) ∧
    (r.snap l x).cost P.C ((r.snap l x).taps a.act) =
        Fintype.card (Letter s.m) * r.price (r.child l x a).erase :=
  ⟨Run.price_child (r := r) (l := l) (x := x) (a := a),
   Run.price_child_erase (r := r) (l := l) (x := x) (a := a)⟩

/-- The family and the sweep bounds coexist before choosing a node. -/
public theorem Comparisons.runs (h : Comparisons P s) (D : ℕ) (hD : 1 < D)
    (hlog : 1 ≤ Real.log D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g : Rate in atTop, Nonempty (Run s P.C D g ε) := by
  filter_upwards [Calibration.Tree.eventual_bounds s D, h.sweep,
    h.width.eventual D hD ε hε] with g b sw hf
  obtain ⟨fam, good⟩ := hf
  exact ⟨⟨fam, good, hD, hlog, b, h.width, sw⟩⟩

variable [IsGalois ℚ K]

/-- This sweep estimate includes the terminal level. -/
public theorem node_sweep [Nonempty A] {r : Run s P.C D g ε} {x : Node K A J}
    (hx : r.Valid l x) : (r.data x).Valid g ∧ r.gap x ≤ g.r 7500 :=
  ⟨hx.data_valid, hx.gap_le⟩

/-- `Chosen.next` is unused in the regularity proof of `TreeSelect`. -/
public theorem node_regular {r : Run s P.C D g ε} {x : Node K A J}
    (hx : r.Valid l x) (room : l < g.n 10000) : (r.snap l x).Regular g ε where
  d_bounds i := by
    obtain ⟨h,h'⟩ := Run.depth hx.level (hx.h i)
    exact ⟨(g.r_pos _).le.trans h,h'⟩
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds room (Run.ix_step (hx.ix i.1) i.2)).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    rw [h]
    exact r.freq_bounds ht hx.level

/-- For a fixed scene the threshold is uniform in runs, nodes, moves used to
reach the nodes, and multiples of the reserve modulus. Every node at level
`l` uses the very same warm prices at `freq g l`. -/
public theorem Comparisons.all_nodes (h : Comparisons P s) {z : Scene s} (hz : Prepared z) :
    ∀ᶠ g : Rate in atTop, ∀ {D : ℕ} {ε : ℝ} (r : Run s P.C D g ε)
      {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
      {l : ℕ} (x : Node K A J), r.Valid l x → l < g.n 10000 →
      ∀ {m : ℕ}, 0 < m → z.M ∣ m →
        Ready z (r.snap l x) m (g.r 500000) ∧
        Record z (r.snap l x) m (g.r 500000) P.C (fun v => P.W v (freq g l)) := by
  filter_upwards [SpectralBound.eventually_ready z] with g ready
  intro D ε r A J _ _ _ _ l x hx room m hm hd
  have hr := ready (r.snap l x) (node_regular (P := P) hx room) hm hd
  exact ⟨hr, h.records hz _ _ _ hr⟩

open NumberField

/-- The three cold comparisons in `eq:base-three` for a specified auxiliary
place. For residue prime 11 the ordinary reserve is exactly 121. The wider
reserve is `D^2`. The hypotheses on this particular place matter. -/
public theorem Comparisons.base_three (h : Comparisons P s) {v : FinPlace K} {y : Fin 2}
    (hv : Taper.Aux s v y) :
    ∀ᶠ g : Rate in atTop, ∀ {D : ℕ} {ε : ℝ} (r : Run s P.C D g ε)
      {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
      {l : ℕ} (x : Node K A J), r.Valid l x → l < g.n 10000 → ε ≤ 1 →
      ∀ (T : Trans s) (U t : ℝ), 0 ≤ t → t ≤ U → U ≤ g.r 12000 →
      v.resPrime.val ^ 2 * T.N ∣ D^2 →
      let S := r.snap l x
      let Y := g.r 500000
      let R₀ := S.resNet P.C .idle (D^2) Y
      let Rplus := S.resNet P.C (.pure s U t) (v.resPrime.val ^ 2) Y
      r.refPrice x - Fintype.card (Letter s.m) * (2 * g.r (-10000)) ≤ R₀ ∧
      2 * R₀ + (U-t) * 2 * Module.finrank ℚ K * Real.log T.N ≤
        Rplus + S.cost P.C (S.oldMarks + S.taps (.neg s U t T)) ∧
      Rplus + 2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 a, S.d a) - t) -
        g.r (-10000) ≤ S.cost P.C (S.pureTest U t) := by
  have := Cone.costs
  have := bose
  have := profiles
  have := Jets.jets K
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n (Module.finrank ℚ K), Rate.big_r s.band.len] with g hold hw he hlen
  intro D ε r A J _ _ _ _ l x hx room hε T U t ht htU hU hdvd S Y R₀ Rplus
  have hr : S.Regular g ε := node_regular (P := P) hx room
  have hY : ∀ a, S.d a + U ≤ Y := fun a => by rates [hr.d_bounds a]
  have : NeZero r.fam.q := ⟨hr.q_pos.ne'⟩
  have hD := (Nat.zero_lt_one.trans r.one).ne'
  refine ⟨r.idle_lower x l hx.sound (fun a => ?_),
    h.polar S U t T _ _ Y ht htU hY (pow_ne_zero _ hD) hdvd, ?_⟩
  · exact (Run.depth hx.level (hx.h a)).2.trans (g.r_strictMono.monotone (by decide))
  have hp : v.resPrime.val ∣ D := v.resPrime.property.dvd_of_dvd_pow
    ((dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) T.N).trans hdvd)
  have hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ := by
    obtain ⟨n,hn⟩ := r.good.dvd_pow
    exact hv.radical n _ ((Nat.cast_dvd_cast hp).trans hn)
  have hd (a : A) (j : Letter s.m) :
      S.d a + (Act.pure s U t).h j ∈ Set.Icc 0 Y := by
    have hj := Act.pure_h_mem s ht htU j
    exact ⟨add_nonneg (hr.d_bounds a).1 hj.1, (add_le_add le_rfl hj.2).trans (hY a)⟩
  have err : Taper.waste S.P.angle s.band (Module.finrank ℚ K) Y S.top r.fam.q +
      Y / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) ≤ g.r (-10000) := by
    unfold Taper.waste
    rates [hr.top, hr.q_lo, hr.eta, hold S hr hε]
  have : NeZero (v.resPrime.val ^ 2) := ⟨pow_ne_zero _ v.resPrime.property.ne_zero⟩
  have est := Taper.cold P S (g.r_pos 500000) hr.q_pos hr.top_pos.le hv hδ
    (dvd_refl (v.resPrime.val ^ 2)) hd
  dsimp only [Taper.gain] at est
  change P.C.cost (S.oldMarks + S.taps (.pure s U t) +
    S.reserve (.pure s U t) (v.resPrime.val ^ 2) Y) / S.denom -
    S.resCost (.pure s U t) (v.resPrime.val ^ 2) Y +
    2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 a, S.d a) - t) -
    g.r (-10000) ≤ P.C.cost (S.marks + S.taps (.pure s U t)) / S.denom
  linear_combination est + err

/-- Retain the actual selected node, its price and the comparison against
every valid node at the next level, including erased children. -/
public theorem chosen_node (r : Run s P.C D g ε) :
    ∃ (l : ℕ) (A J : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (_ : Fintype J) (x : Node K A J), r.Chosen l x ∧
        Sharp (r.snap l x) P.C D g ε (r.refPrice x) := by
  have h₀ : ∃ y ∈ r.heights 0, -g.r (-10000) ≤ y :=
    ⟨r.gap r.root, ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩
  have hn : ∀ y ∈ r.heights (g.n 10000),
      y < -g.r (-10000) + g.n 10000 * g.r (-2000) := by
    rintro _ ⟨A,J,f,d,ne,fj,x,hx,rfl⟩
    refine hx.gap_le.trans_lt ?_
    rw [g.cast_n, ← g.r_add, neg_add_eq_sub, lt_sub_iff_add_lt]
    exact Calibration.Tree.step_sum (by decide) (by decide)
  obtain ⟨l,hl,_,⟨A,J,f,d,ne,fj,x,hx,rfl⟩,h⟩ := Run.bottleneck _ _ _ _ h₀ hn
  have hc : r.Chosen l x := ⟨hx,hl,h⟩
  exact ⟨l,A,J,f,d,ne,fj,x,hc,hc.sharp⟩

/-- The chosen node permits arbitrary nonnegative weights on any finite
family of small OAI moves. Here the predictor is `Move.charge`. -/
public theorem weighted_moves [Nonempty A] {r : Run s P.C D g ε} {x : Node K A J}
    (hx : r.Chosen l x) {I : Type} [Fintype I] (a : I → Move s D)
    (ha : ∀ j, (a j).Small g) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * ((r.snap l x).cost P.C ((a j).test (r.snap l x)) -
      r.refPrice x - (a j).charge (r.snap l x))) ≤
      (∑ j, w j) * (Fintype.card (Letter s.m) * g.r (-2000)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
  have hu := Run.upper_exact (a j) hx (hx.toValid.child hx.room (ha j))
  linarith only [hu]

end Nodes

/-- Keep both eventual quantifiers. One may prescribe an additional divisor
of the reserve modulus, for example 121. Equality to that modulus is stronger. -/
public theorem Comparisons.settled [IsGalois ℚ K] (h : Comparisons P s)
    {z : Scene s} (hz : Prepared z) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
      ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A) (S : State s q A) (m : ℕ),
        d ∣ m ∧ Settled z S g (r.r (-500)) m P.C (fun v => P.W v S.κ) := by
  filter_upwards [h.calibrated z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small (z.M * d) (Nat.mul_pos z.M_pos hd)] with r hr
  filter_upwards [hr, Rate.small (r.r_pos (-500)), SpectralBound.eventually_ready z,
    SpectralBound.eventually_balanced z PrimeEstimate.result] with g hg he ready balance
  obtain ⟨q, A, f, ne, S, m, hm, hM, good⟩ := hg
  have hrdy := ready S good.toRegular hm ((dvd_mul_right z.M d).trans hM)
  have he' : r.r (-500) ≤ 1 := r.r_zero ▸ r.r_strictMono.monotone (by decide)
  exact ⟨q, A, f, ne, S, m, (dvd_mul_left d z.M).trans hM,
    hrdy, h.records hz S m _ hrdy, good, balance S ⟨he, he'⟩ good.toRegular⟩

/-- The numerical consequence of these comparisons in OAI's normalization. -/
public theorem Comparisons.bound [IsGalois ℚ K] (h : Comparisons P s) : s.Bound :=
  SpectralBound.bound PrimeEstimate.result h.source h.calibrated

/-- OAI analogue of 21.5. The price, arena and zoom precede every spectral
input, every scene, and the two asymptotic parameters in the calibration. -/
public theorem proposition215 [Algebra.IsAlgebraic ℚ F] [IsGalois ℚ K]
    (pf : H.ProductFormula) (i : K →+* F) (v₀ : FinPlace K) :
    ∃ R : Realization H i v₀, ∀ s : Input K, Comparisons R.P s := by
  obtain ⟨R⟩ := from_base pf i v₀
  exact ⟨R, comparisons R.P⟩

/-- One possible raw price can itself be chosen before the number field. -/
public theorem exists_uniform (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] :
    ∃ H : ColdPrice F, H.ProductFormula ∧
      ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
        (i : K →+* F) (v₀ : FinPlace K),
        ∃ R : Realization H i v₀, ∀ s : Input K, Comparisons R.P s := by
  obtain ⟨H, pf⟩ := ColdPrice.exists_pf F
  refine ⟨H, pf, ?_⟩
  intro K _ _ _ i v₀
  exact proposition215 pf i v₀

/-- Specialize to an arbitrary Galois number field without supplying an embedding. -/
public theorem exists_system (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ P : WindowPrice.System K, ∀ s : Input K, Comparisons P s := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨H, pf⟩ := ColdPrice.exists_pf (AlgebraicClosure K)
  let v : PPlace K 2 := Classical.ofNonempty
  obtain ⟨R, h⟩ := proposition215 pf (algebraMap K (AlgebraicClosure K)) v.val
  exact ⟨R.P, h⟩

/-!
## Scope relative to the English manuscript

`thm:joint-tree` (Proposition 21.5, main.tex 15025) asks for `cond:tree`
(Condition 21.1, 14611) for a specified tree, a specified reference price
and all sufficiently large integers G. The quantifier over OAI systems in
`proposition215` precedes the spectral input. This gives simultaneous
comparisons within the OAI language. The following identifications remain
necessary to apply them to that particular construction.

* Base (`hyp:base`, 1621). The manuscript takes a price on placed K-tables
  with `en:pr-gap` for integral powers approximated in Euclidean norm by
  tables of unrestricted denominator. Here `H.ProductFormula` quantifies
  over embeddings of number fields into F, finite sets of places and
  nonzero integral tensors. It supplies thermal samples on F dominated on
  locally integral tensors. One needs an extension of the prescribed price
  with that property and equality on the manuscript tables. `exists_uniform`
  chooses a price independently. `Preserves` starts only after that input
  has been supplied. Its equality is on constant tensors in the Gauss arena.

* Clause 1 (`en:prod-windows`, `en:prod-price`, `en:prod-records`). OAI's
  `WindowLaws` supply restrictions, shifts, capacity against a measure,
  energy-controlled bilinear products, Frobenius and interpolation of views.
  `Realization.sheet` works on multiplexed OAI requests and `independent`
  uses genuinely separate inputs. A translation must still identify the
  corrected polynomial columns and the auxiliary reference approximation
  with these `Env`, `Tap`, `Win`, `Mux` and `Read` objects. It must preserve
  each signed change of origins, rear records, masks, noise, powers and
  zero-input deductions on the same finite rings in the allowed extensions.
  `SameTaps` concerns tap-only tests. It gives no license to cancel a tap in
  two different correlated backgrounds.

* Clause 2 (`hyp:joint`, `en:samp-realize`, `lem:finite-passage`). In
  `finite_draws` the observables are affine in prices of already formed
  scaled labs, with one common weight vector for the finite list. The bound
  counts retained affine coordinates plus one. The manuscript bounds draws
  using only its first list of polynomial tables. A common place and scale
  should be grouped into one index of `J`.
  It remains to realize these draws at finite precision in the prescribed
  order of limits, including the original and changed lists, the independent
  archive-plus copy, both endpoints, all dilations, and the ordinary cut
  tests for `en:aux-deductions`. In particular we need the actual two-cut
  input for `en:samp-exact`, the full denominator-place union and uniform
  supplies whose accumulated errors vanish in every required extension.
  `exact_tap` proves convergence in each retained OAI background. `pf_subset`
  retains the charge for omitted places.

* Data (`eq:final-scales`, 14551). `Spectral.Input` requires `fits`,
  `stable`, finite support, conjugate slot equations and two zero rows.
  Taking `s.m = 4` gives the 16 letters and `edge_prices` gives precisely
  the normalization change. The manuscript puts the new pair on letter
  one. OAI marks `s.slot τ` for each conjugate, subject to `slot_signal`.
  One must match the signals and the pretransformation, beyond the counts.
  A `Run` uses `freq g l` by level and `g.n 10000000 ≤ q ≤ g.n 100000000`.
  The given choices of `κ_x`, prime sets, leaf alphabet, batch transform
  and `q = 2 ceil(G^10000000 / 2)` require separate compatibility proofs.

* Numerical comparisons (`def:cert`, `eq:interpolation`, `eq:joint`,
  `eq:base-three`, `eq:weighted`). The two interpolation bounds above use
  the actual OAI increments, with a common weight-zero price. `all_nodes`
  requires `Prepared`, including `LeafReady` and `HasOverlap`, and a multiple
  of the scene modulus. `exists_prepared` chooses its own t, U and small
  set. The choices t = W+1 and U = 2t+1 need these same witnesses. OAI's
  `Record.near` uses the shallow depth `z.low`. `Scene.gain` includes delta,
  discriminant and `-4 * z.loss v` terms. The English list explicitly omits
  that near layer. The transfer of those charges, far rebates and errors to
  its budget remains to be proved. `weighted_moves` requires actual small
  moves with volume and inverse-row certificates. The identification of
  their charges (including erasure) with the prescribed predictor and tree
  weights is additional. Only a selected node has the `Chosen.next` bound.

* Auxiliary place (`en:mark-data`, `en:mark-convolution`). `base_three`
  at 11 requires a place over 11 with unit discriminant, a unit coordinate,
  `band.hi ≤ 11 * band.lo`, `band.hi ≤ log 11` and `121 * T.N ∣ D^2`.
  This uses the OAI packet and its stage divisibility. `Taper.exists_aux`
  allows the prime to vary. Asking for `121 ∣ m` in `settled` alone gives
  neither that place nor the wrapped convolution identity modulo 121.

* Terminal return (`en:term-frame`, 14082). `node_sweep` gives the OAI
  sweep estimate. The manuscript needs a common integer port modulo P₀^m,
  the two witness operations B₁ and B₂, the free-port capacity 2t|D| and
  positional convexity for the actual centered representatives with affine
  deductions. No equality of free capacity with a conditional increment is
  used here. These are outstanding translation obligations, without any
  assertion that the manuscript's hypotheses are inconsistent.
-/

end OAIBridge215
