import QueryTail215
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-! A fixed label column with all other factors retained. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical

theorem geometric_zero {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (hs : x < 1) :
    Tendsto (fun k : ℕ => geometric d (x ^ (k+1))) atTop (𝓝 0) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [geometric]
  let r := Real.exp (d⁻¹ * Real.log x)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (inv_pos.mpr hd) (Real.log_neg hx hs))
  have he (k : ℕ) : Real.exp (d⁻¹ * Real.log (x ^ (k+1))) = r ^ k * r := by
    rw [← pow_succ, Real.log_pow, mul_left_comm, Real.exp_nat_mul]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).mul_const r
  have h₁ : Tendsto (fun k : ℕ => 1 - r ^ k * r) atTop (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using h.const_sub 1
  simpa only [geometric,he,inv_one,Real.log_one,mul_zero] using
    ((h₁.inv₀ one_ne_zero).log (inv_ne_zero one_ne_zero)).const_mul d

variable {S V E K R : Type} [Finite V] [Finite E] [Field K] [CommRing R]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (P : Price W v) (a b : S) (L : Layout S V) (T : V → E → K)

def gross (u η : K) (l : E → K) (n : ℕ) : ℝ :=
  P.real (L.prod (layout a b E n)) (column T u η l n)

theorem column_ne (hT : T ≠ 0) (u η : K) (l : E → K) (n : ℕ) :
    column T u η l n ≠ 0 := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hT
  obtain ⟨e,he⟩ := Function.ne_iff.mp hw
  refine Function.ne_iff.mpr ⟨(w,0,e,0),?_⟩
  simpa [column,row] using he

theorem gross_mono (hT : T ≠ 0) (u η : K) (l : E → K) :
    Monotone (gross P a b L T u η l) := by
  intro k m h
  let e : Idx k → Idx m := Fin.castLE (Nat.succ_le_succ h)
  let f : V × Slot E k → V × Slot E m := fun z => (z.1, e z.2.1, z.2.2.1, e z.2.2.2)
  have hf : (L.prod (layout a b E k)).Local (L.prod (layout a b E m)) f := by
    intro s x y hxy
    exact ⟨hxy.1,fun hs => congrArg e (hxy.2.1 hs),
      fun hs => congrArg (fun z : E × Idx k => (z.1,e z.2)) (hxy.2.2 hs)⟩
  have hh : P.val (L.prod (layout a b E k)) (column T u η l k) ≤
      P.val (L.prod (layout a b E m)) (column T u η l m) :=
    P.val_le_of_pull hf (fun _ => rfl)
  rwa [P.val_eq_real _ (column_ne T hT u η l k),P.val_eq_real _ (column_ne T hT u η l m),
    WithBot.coe_le_coe] at hh

variable (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1) {u : K}
  (hu : 0 < v u) (hs : v u < 1) (η : R) (l : E → R)

include hφ hu hs in
theorem gross_limit (hT : T ≠ 0) :
    let f := gross P a b L T u (φ η) (φ ∘ l)
    Tendsto f atTop (𝓝 (⨆ n, f n)) ∧ ∀ k, 0 ≤ (⨆ n, f n) - f k ∧
      (⨆ n, f n) - f k ≤ geometric (W {a,b}) (v u ^ (k+1)) := by
  intro f
  have upper (k m : ℕ) : f m ≤ f k + geometric (W {a,b}) (v u ^ (k+1)) := by
    have h := retained_tail P a b φ hφ hu hs L T η l k m
    rwa [P.val_eq_real _ (column_ne T hT _ _ _ m), P.val_eq_real _ (column_ne T hT _ _ _ k),
      ← WithBot.coe_add, WithBot.coe_le_coe] at h
  have hb : BddAbove (Set.range f) := by
    refine ⟨f 0 + geometric (W {a,b}) (v u ^ (0+1 : ℕ)),?_⟩
    rintro _ ⟨n,rfl⟩
    exact upper 0 n
  exact ⟨tendsto_atTop_ciSup (gross_mono P a b L T hT _ _ _) hb,
    fun k => ⟨sub_nonneg.mpr (le_ciSup hb k), sub_le_iff_le_add'.mpr (ciSup_le (upper k))⟩⟩

include hφ hu hs in
/-- The gross and the zero-input increases both lie in [0,b].
The change in their difference therefore has absolute value at most b. -/
theorem net_tail {U : Type} [Finite U] (L₀ : Layout S U) (T₀ : U → E → K)
    (hT : T ≠ 0) (h₀ : T₀ ≠ 0) (old : ℝ) :
    let f := gross P a b L T u (φ η) (φ ∘ l)
    let g := gross P a b L₀ T₀ u (φ η) (φ ∘ l)
    let net := (⨆ n, f n) - old - (⨆ n, g n)
    Tendsto (fun n => f n - old - g n) atTop (𝓝 net) ∧
      ∀ k, |net - (f k - old - g k)| ≤ geometric (W {a,b}) (v u ^ (k+1)) := by
  intro f g net
  obtain ⟨hf,bf⟩ := gross_limit P a b L T φ hφ hu hs η l hT
  obtain ⟨hg,bg⟩ := gross_limit P a b L₀ T₀ φ hφ hu hs η l h₀
  refine ⟨(hf.sub_const old).sub hg,fun k => ?_⟩
  change |((⨆ n, f n) - old - (⨆ n, g n)) - (f k - old - g k)| ≤ _
  have h₁ : 0 ≤ (⨆ n, f n) - f k ∧ (⨆ n, f n) - f k ≤ _ := bf k
  have h₂ : 0 ≤ (⨆ n, g n) - g k ∧ (⨆ n, g n) - g k ≤ _ := bg k
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end FLT215.PowerShear

#print axioms FLT215.PowerShear.geometric_zero
#print axioms FLT215.PowerShear.column_ne
#print axioms FLT215.PowerShear.gross_mono
#print axioms FLT215.PowerShear.gross_limit
#print axioms FLT215.PowerShear.net_tail
