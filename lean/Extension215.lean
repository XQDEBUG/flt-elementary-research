import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
import Mathlib.LinearAlgebra.Basis.Defs

/-! The coordinate construction for the finite field-extension step of
Section 9. The extracted multiplicative function agrees with the prescribed
price on every base-field tensor. The scalar and local map estimates over
the extension are separate obligations. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open scoped Classical

variable {S K A J X Y : Type} [Field K] [Field A] [Algebra K A]
  [Fintype J] [Finite X] [Finite Y]
  {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (w : ℝ) (b : Module.Basis J K A)

def rate (L : Layout S X) (T : X → K) : ℝ := expBot (scaleBot w⁻¹ (P.val L T))

theorem rate_nonneg (L : Layout S X) (T : X → K) : 0 ≤ rate P w L T := expBot_nonneg _

theorem rate_tmul (L : Layout S X) (M : Layout S Y) (T : X → K) (U : Y → K) :
    rate P w (L.prod M) (tmul T U) = rate P w L T * rate P w M U := by
  rw [rate, P.val_tmul, scaleBot_add, expBot_add]
  rfl

def coords (L : Layout S X) (T : X → A) : ℝ :=
  ∑ j, rate P w L (fun x => b.coord j (T x))

theorem coords_zero (L : Layout S X) : coords P w b L 0 = 0 := by
  have h (j : J) : (fun x : X => b.coord j ((0 : X → A) x)) = 0 :=
    funext fun _ => map_zero _
  simp only [coords, h, rate, P.val_zero, scaleBot_bot, expBot_bot, Finset.sum_const_zero]

theorem coords_base (L : Layout S X) (M : Layout S Y) (T : X → K) (U : Y → A) :
    coords P w b (L.prod M) (tmul (algebraMap K A ∘ T) U) =
      rate P w L T * coords P w b M U := by
  unfold coords
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← rate_tmul]
  apply congrArg (rate P w (L.prod M))
  funext z
  rw [tmul_apply, Function.comp_apply, ← Algebra.smul_def, map_smul, smul_eq_mul, tmul_apply]

def gauge : Obj A S → ℝ :=
  Quotient.lift (fun r : Raw A S => coords P w b r.lay r.val) (by
    intro r s h
    rcases (show Raw.Rel r s from h) with ⟨e,he,hv⟩ | ⟨hr,hs⟩
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold rate
      rw [P.val_equiv (T := fun x => b.coord j (r.val x))
        (U := fun y => b.coord j (s.val y)) e he (fun x => congrArg (b.coord j) (hv x))]
    · rw [hr,hs,coords_zero,coords_zero])

theorem gauge_nonneg (x : Obj A S) : 0 ≤ gauge P w b x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Finset.sum_nonneg (fun _ _ => rate_nonneg ..)

theorem gauge_one (j₀ : J) (h : b j₀ = 1) : gauge P w b 1 = 1 := by
  let L := Layout.subsingle S Unit
  change (∑ j, rate P w L (fun _ : Unit => b.coord j 1)) = 1
  rw [Finset.sum_eq_single j₀]
  · have h1 : (fun _ : Unit => b.coord j₀ 1) = fun _ => 1 := by
      funext x
      rw [← h, Module.Basis.coord_apply, b.repr_self_apply, ite_eq_left rfl]
    rw [h1, rate, P.val_one, scaleBot_zero, expBot_zero]
  · intro j _ hj
    have hz : (fun _ : Unit => b.coord j 1) = 0 := by
      funext x
      rw [← h, Module.Basis.coord_apply, b.repr_self_apply, ite_eq_right (Ne.symm hj)]
      rfl
    rw [hz, rate, P.val_zero, scaleBot_bot, expBot_bot]
  · simp

omit [Finite X] [Finite Y] in
theorem coord_product (T : X → A) (U : Y → A) (j : J) :
    (fun z => b.coord j (tmul T U z)) = ∑ i : J,
      tmul (fun x => b.coord j (T x * b i)) (fun y => b.coord i (U y)) := by
  funext z
  rw [tmul_apply, Finset.sum_apply]
  conv_lhs => rw [← b.sum_repr (U z.2), Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, tmul_apply, mul_comm]
  rfl

def factor (L : Layout S X) (T : X → A) : ℝ :=
  ∑ j, ∑ i, rate P w L (fun x => b.coord j (T x * b i))

section FiniteSites
variable [Fintype S] [Nonempty S] {W : Finset S → ℝ} (R : Price W v)

def workingWidth (W : Finset S → ℝ) : ℝ :=
  if W Finset.univ = 0 then 1 else W Finset.univ

local notation "width" => workingWidth W

include R in
theorem workingWidth_pos : 0 < width := by
  unfold workingWidth
  split
  · exact one_pos
  · rename_i h
    exact (R.width_nonneg _ Finset.univ_nonempty).lt_of_ne (Ne.symm h)

theorem rate_sum {I : Type} [Fintype I] (hw : 0 < width) (L : Layout S X) (T : I → X → K) :
    rate R.toFlexPrice width L (∑ j, T j) ≤ ∑ j, rate R.toFlexPrice width L (T j) := by
  have h := R.val_sum_le_soft (s := Finset.univ) (L := L) Finset.univ_nonempty
    (fun _ _ => Finset.mem_univ _) T
  have hs : soft (W Finset.univ) (fun j => R.val L (T j)) ≤
      soft width (fun j => R.val L (T j)) := by
    by_cases hz : W Finset.univ = 0
    · rw [hz,soft_zero]
      exact Finset.sup_le fun j _ => le_soft hw.le (fun i => R.val L (T i)) j
    · simp only [workingWidth,ite_eq_right hz,le_refl]
  exact (expBot_strictMono.monotone (scaleBot_mono (inv_pos.mpr hw).le (h.trans hs))).trans_eq
    (expBot_soft hw.ne' _)

theorem coords_sum {I : Type} [Fintype I] (hw : 0 < width) (L : Layout S X)
    (T : I → X → A) :
    coords R.toFlexPrice width b L (∑ i, T i) ≤ ∑ i, coords R.toFlexPrice width b L (T i) := by
  unfold coords
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : (fun x => b.coord j ((∑ i, T i) x)) = ∑ i, (fun x => b.coord j (T i x)) := by
    funext x
    simp only [Finset.sum_apply, map_sum]
  rw [e]
  exact rate_sum R hw L _

theorem coords_bound (hw : 0 < width) (L : Layout S X) (M : Layout S Y)
    (T : X → A) (U : Y → A) :
    coords R.toFlexPrice width b (L.prod M) (tmul T U) ≤
      factor R.toFlexPrice width b L T * coords R.toFlexPrice width b M U := by
  unfold factor
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coord_product, Finset.sum_mul]
  refine (rate_sum R hw _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rate_tmul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun a _ => rate_nonneg R.toFlexPrice width M
      (fun y => b.coord a (U y))) (Finset.mem_univ i)) (rate_nonneg ..)

/-- One character for the entire collection of old tensors, with no
selection depending on an old test or a power. -/
theorem simultaneous_old (hw : 0 < width) (j₀ : J) (hj : b j₀ = 1) :
    ∃ q : Obj A S →* ℝ, OrbitCone (gauge R.toFlexPrice width b) q ∧
      (∀ x, 0 ≤ q x) ∧ ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
        scaleBot width (logBot (q (Raw.of L (algebraMap K A ∘ T)).obj)) = R.val L T := by
  let p := gauge R.toFlexPrice width b
  have bound (x : Obj A S) : ∃ C, ∀ t, p (x*t) ≤ C * p t := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    refine ⟨factor R.toFlexPrice width b r.lay r.val,fun t => ?_⟩
    obtain ⟨s,rfl⟩ := t.exists_rep
    exact coords_bound b R hw r.lay s.lay r.val s.val
  obtain ⟨q,hq,_⟩ := OrbitCone.extract (gauge_nonneg R.toFlexPrice width b)
    (gauge_one R.toFlexPrice width b j₀ hj) bound 1
  refine ⟨q,hq,hq.nonneg (gauge_nonneg R.toFlexPrice width b),?_⟩
  intro Z _ L T
  let x := (Raw.of L (algebraMap K A ∘ T)).obj
  let a := rate R.toFlexPrice width L T
  have base (t : Obj A S) : p (x*t) = a * p t := by
    obtain ⟨s,rfl⟩ := t.exists_rep
    exact coords_base R.toFlexPrice width b L s.lay T s.val
  have eq : q x = a := by
    refine le_antisymm (hq.bound (map_one q) (fun t => (base t).le)) ?_
    have low : a * q 1 ≤ 1 * q x := hq.coeff_le (fun t => by
      change a * p (1*t) ≤ 1 * p (x*t)
      rw [one_mul,one_mul,base])
    simpa only [map_one,mul_one,one_mul] using low
  change scaleBot width (logBot (q x)) = _
  rw [eq]
  unfold a rate
  rw [logBot_expBot,scaleBot_scaleBot,mul_inv_cancel₀ hw.ne',scaleBot_one]

end FiniteSites
end FLT215.Extension

#print axioms FLT215.Extension.coords_base
#print axioms FLT215.Extension.coords_bound
#print axioms FLT215.Extension.workingWidth_pos
#print axioms FLT215.Extension.simultaneous_old
