import Base215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! A fixed complex wire contraction can be approximated at arbitrarily
high accuracy over a subfield containing i. Hypothesis 7.2 allows arbitrary
denominators in the approximants. Use the finite sum and wire bounds of
the hypothesis before applying this gap to tensor powers. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Filter NumberField Topology
open scoped Classical

variable {K : Subfield ℂ} {X : Type}

theorem complex_approx (hi : Complex.I ∈ K) (z : ℂ) :
    ∃ u : ℕ → K, Tendsto (fun j => K.subtype (u j)) atTop (𝓝 z) := by
  obtain ⟨a,_,_,ha⟩ := Real.exists_seq_rat_strictMono_tendsto z.re
  obtain ⟨b,_,_,hb⟩ := Real.exists_seq_rat_strictMono_tendsto z.im
  let i : K := ⟨Complex.I,hi⟩
  refine ⟨fun j => (a j : K) + (b j : K) * i, ?_⟩
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hb).mul_const Complex.I)
  simpa only [Function.comp_def, map_add, map_mul, map_ratCast, Complex.ofReal_ratCast,
    Complex.re_add_im, show K.subtype i = Complex.I from rfl] using h

/-- Use the same scalar approximation function on every site, so that
equal entries stay equal. There is no bound on the output denominators. -/
theorem approx_supply (hi : Complex.I ∈ K) {L : Layout Plane X}
    {U : X → ℂ} {p : ℝ} (h : Supply L U p) (c : K) :
    ∃ (W : Wires Plane) (Z : ℕ → X → K), W.cost ≤ p ∧
      (∀ j, W.layout.Res (W.tensor K) L (Z j)) ∧
      ∀ x, Tendsto (fun j => K.subtype (Z j x)) atTop (𝓝 (K.subtype c * U x)) := by
  obtain ⟨W,hw,hres⟩ := h
  obtain ⟨f,⟨s,a,g,hg,hf⟩,he⟩ := (W.layout.res_iff L _ _).mp hres
  choose u hu using complex_approx hi
  let A (j : ℕ) (z : W.Index × X) := c * u a j * ∏ i ∈ s, u (g i z) j
  let Z (j : ℕ) (x : X) := ∑ y, W.tensor K y * A j (y,x)
  refine ⟨W,Z,hw,fun j => (W.layout.res_iff L _ _).mpr ?_,fun x => ?_⟩
  · refine ⟨A j,⟨s,c * u a j,fun i z => u (g i z) j,?_,fun _ => rfl⟩,fun _ => rfl⟩
    intro i x y h
    exact congrArg (fun z => u z j) (hg i x y h)
  · have hwc (y : W.Index) : K.subtype (W.tensor K y) = W.tensor ℂ y := by
      simp [Wires.tensor,tpi,wire,map_prod,apply_ite K.subtype]
    simp only [Z,map_sum,map_mul,hwc,he x,Finset.mul_sum]
    refine tendsto_finsetSum _ fun y _ => ?_
    have hg' := tendsto_finsetProd s (fun i _ => hu (g i (y,x)))
    have ha := ((hu a).const_mul (K.subtype c)).mul hg'
    rw [hf,← mul_assoc, mul_comm (K.subtype c) (W.tensor ℂ y),mul_assoc,← mul_assoc (K.subtype c)]
    simpa only [A,map_mul,map_prod] using ha.const_mul (W.tensor ℂ y)

/-- The finite consequences of 7.2 used below. The sum overhead is
uniform in n because every power has the same set of positions. -/
structure WireBounds (H : ColdPrice K) : Prop where
  wires : ∀ W : Wires Plane, H.val W.layout (W.tensor K) ≤ ↑(W.cost * Real.log 2)
  fold : ∀ {Y : Type} [Finite Y] (L : Layout Plane Y), ∃ w : ℝ, 0 ≤ w ∧
    ∀ (n : ℕ) {I : Type} [Fintype I] (A : I → (Fin n → Y) → K) (b : ℝ),
    (∀ i, H.val (L.pow n) (A i) ≤ ↑b) →
    H.val (L.pow n) (∑ i, A i) ≤ ↑(b + w * Real.log (Fintype.card I))

theorem price_supply (hi : Complex.I ∈ K) {H : ColdPrice K} (bound : WireBounds H)
    [Finite X] {L : Layout Plane X} {U : X → ℂ} {p : ℝ} (h : Supply L U p) (c : K) :
    ∃ Z : ℕ → X → K, (∀ j, H.val L (Z j) ≤ ↑(p * Real.log 2)) ∧
      ∀ x, Tendsto (fun j => K.subtype (Z j x)) atTop (𝓝 (K.subtype c * U x)) := by
  obtain ⟨W,Z,hw,hr,hz⟩ := approx_supply hi h c
  refine ⟨Z,fun j => ?_,hz⟩
  obtain ⟨f,hf,he⟩ := (W.layout.res_iff L _ _).mp (hr j)
  refine (H.mono_kernel hf ?_ he).trans ((bound.wires W).trans ?_)
  · intro i
    by_cases hx : f i = 0
    · rw [hx, map_zero]; exact zero_le_one
    · exact (show trivAV K (f i) = 1 from ite_eq_right hx).le
  · exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num)))

variable [NumberField K]

private theorem denominator [Finite X] (T : X → K) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, IsIntegral ℤ (c * T x) := by
  let := Fintype.ofFinite X
  have halg (x : X) : IsAlgebraic ℤ (T x) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _)
  choose d hd h using fun x => (halg x).exists_integral_multiple
  let c : ℤ := ∏ x, d x
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hd x
  refine ⟨(c : K), by exact_mod_cast hc, fun x => ?_⟩
  obtain ⟨k,hk⟩ : d x ∣ c := Finset.dvd_prod_of_mem d (Finset.mem_univ x)
  have ha : IsIntegral ℤ ((d x : K) * T x) := by simpa only [zsmul_eq_mul] using h x
  rw [hk, Int.cast_mul, mul_comm (d x : K),mul_assoc]
  exact (isIntegral_intCast (R := ℤ) k).mul ha

omit [NumberField K] in
private theorem approx_eu [Finite X] {T : X → K} {Z : ℕ → X → K}
    (h : ∀ x, Tendsto (fun j => K.subtype (Z j x)) atTop (𝓝 (K.subtype (T x))))
    {δ : ℝ} (hd : 0 < δ) : ∃ j, Price.archEu (.mk K.subtype) (T - Z j) ≤ δ := by
  let := Fintype.ofFinite X
  have hx (x : X) : Tendsto (fun j => ‖K.subtype (T x - Z j x)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((tendsto_const_nhds (x := K.subtype (T x))).sub (h x)).norm.pow 2)
  have hh := (tendsto_finsetSum Finset.univ (fun x _ => hx x)).sqrt
  simp only [Finset.sum_const_zero, Real.sqrt_zero] at hh
  obtain ⟨j,hj⟩ := (hh.eventually_lt_const hd).exists
  refine ⟨j,?_⟩
  rw [Price.archEu, finsum_eq_sum_of_fintype]
  exact hj.le

theorem gap_tpUpper (hi : Complex.I ∈ K) {H : ColdPrice K} (bound : WireBounds H)
    (gap : PowerGap H (.mk K.subtype)) : H.tpUpper := by
  intro X _ L T p hp
  by_cases hT : T = 0
  · rw [H.val_eq_bot.mpr hT]; exact bot_le
  obtain ⟨c,hc,ht⟩ := denominator T
  have hnz : c • T ≠ 0 := smul_ne_zero hc hT
  have hs : H.val L (c • T) = H.val L T := by
    rw [H.val_smul, show trivAV K c = 1 from ite_eq_right hc]
    simp [logBot]
  have hr : H.val L T = ↑(H.real L (c • T)) := by
    rw [← hs, FlexPrice.real]
    have h : H.val L (c • T) ≠ ⊥ := H.val_eq_bot.not.mpr hnz
    cases e : H.val L (c • T)
    · exact (h e).elim
    · rfl
  rw [hr, WithBot.coe_le_coe]
  obtain ⟨w,hw,fold⟩ := bound.fold L
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra! bad
  have he : ∃ ε : ℝ, 0 < ε ∧
      p * Real.log 2 + ε * (1 + Real.log 2 + w * Real.log 2) < H.real L (c • T) := by
    let B := 1 + Real.log 2 + w * Real.log 2
    have hb : 0 < B := by unfold B; positivity
    obtain ⟨ε,hε,h⟩ := exists_between (div_pos (sub_pos.mpr bad) hb)
    exact ⟨ε,hε,by linarith only [(lt_div_iff₀ hb).mp h]⟩
  obtain ⟨ε,hε,margin⟩ := he
  obtain ⟨n,⟨hn,hh⟩,hg⟩ := ((eventually_gt_atTop (0 : ℕ) |>.and (hp ε hε)).and
    (gap L hnz ht 1 ε one_pos hε)).exists
  obtain ⟨I,_,U,hi',hu,heq⟩ := hh
  choose Z hz hlim using fun i => price_supply hi bound (hu i) (c^n)
  let A (j : ℕ) := ∑ i, Z i j
  have ha (x : Fin n → X) : Tendsto (fun j => K.subtype (A j x)) atTop
      (𝓝 (K.subtype (tpow (c • T) n x))) := by
    have he : K.subtype (tpow (c • T) n x) = K.subtype (c^n) * tpow (K.subtype ∘ T) n x := by
      simp only [tpow_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
        Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_mul,map_prod,Function.comp_apply]
    rw [he,heq,Finset.sum_apply,Finset.mul_sum]
    simpa only [A,Finset.sum_apply,map_sum] using tendsto_finsetSum Finset.univ
      (fun i _ => hlim i x)
  obtain ⟨j,hj⟩ := approx_eu ha (Real.exp_pos (-(1 : ℝ) * n))
  have hh := (hg (A j) hj).trans_le (fold n (fun i => Z i j) _ fun i => hz i j)
  rw [WithBot.coe_lt_coe] at hh
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcard : Real.log (Fintype.card I) ≤ ε * n * Real.log 2 := by
    rcases eq_or_lt_of_le (Nat.zero_le (Fintype.card I)) with h | h
    · rw [← h, Nat.cast_zero, Real.log_zero]; positivity
    have h' := Real.log_le_log (Nat.cast_pos.mpr h) hi'
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h'
  linarith only [hh,mul_lt_mul_of_pos_right margin hn',mul_le_mul_of_nonneg_left hcard hw]

end FLT215

#print axioms FLT215.approx_supply
#print axioms FLT215.gap_tpUpper
