import Rear215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! The small-temperature auxiliary draw for coefficients already in the
base number field. This uses one product formula query, with a tensor
containing every nonzero coefficient of both powers. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
open scoped Classical

variable {K : Type} [Field K]

theorem Cyclo.isIntegral {z : K} (hz : Cyclo z) : IsIntegral ℤ z := by
  induction hz with
  | zero => exact isIntegral_zero
  | @root x n hn hx =>
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    rw [hx]
    exact isIntegral_one
  | add _ _ h g => exact h.add g
  | neg _ h => exact h.neg
  | mul _ _ h g => exact h.mul g

variable [NumberField K] {H : ColdPrice K} {v : FinPlace K} {t : ℝ}

theorem close_at_one_place (pf : H.ProductFormulaAt (RingHom.id K))
    (v : FinPlace K) {X : Type} [Finite X] (L : Layout Plane X) {T : X → K}
    (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∃ S : H.Sample (RingHom.id K) t v,
      H.real L T - S.price.real L T ≤ η := by
  let b := |Price.arch T| + 1
  have hb : 0 < b := by unfold b; positivity
  have hw := v.place.weight_pos
  let t := v.place.weight * η / b
  have ht : 0 < t := div_pos (mul_pos hw hη) hb
  obtain ⟨P,hP⟩ := pf L hT hi {v} ht
  let a : ({v} : Finset (FinPlace K)) := ⟨v,Finset.mem_singleton_self v⟩
  have he : (Finset.univ : Finset ({v} : Finset (FinPlace K))) = {a} := by
    ext i
    have hh : i = a := Subtype.ext (Finset.mem_singleton.mp i.property)
    exact iff_of_true (Finset.mem_univ i) (Finset.mem_singleton.mpr hh)
  rw [he, Finset.sum_singleton] at hP
  change 0 ≤ v.place.weight * ((P a).price.real L T - H.real L T) + t * Price.arch T at hP
  have ht' : t * Price.arch T ≤ v.place.weight * η := by
    have h : Price.arch T ≤ b := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (div_mul_cancel₀ _ hb.ne')
  refine ⟨t,ht,P a,(mul_le_mul_iff_right₀ hw).mp ?_⟩
  linarith only [hP,ht']

theorem close_all (pf : H.ProductFormulaAt (RingHom.id K)) (v : FinPlace K)
    (C : Coeffs K) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∃ S : H.Sample (RingHom.id K) t v, C.close S η := by
  let L := Layout.pi (A := fun _ : C.idx => C.site) (fun _ => C.layout)
  let T := tpi (A := fun _ : C.idx => C.site) C.table
  have hi (x) : IsIntegral ℤ (T x) :=
    IsIntegral.prod _ (fun i _ => (C.integral i (x i)).isIntegral)
  obtain ⟨t,ht,S,hS⟩ := close_at_one_place pf v L (T := T) (tpi_ne_zero C.nonzero) hi hη
  have hsum : ∑ i, (H.real C.layout (C.table i) - S.price.real C.layout (C.table i)) ≤ η := by
    rw [Finset.sum_sub_distrib, ← H.real_tpi (fun _ => C.layout) C.nonzero,
      ← S.price.real_tpi (fun _ => C.layout) C.nonzero]
    exact hS
  refine ⟨t,ht,S,fun i => le_trans ?_ hsum⟩
  exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr
    (sample_upper S C.layout (C.nonzero j) (C.integral j))) (Finset.mem_univ i)

theorem close_pair (pf : H.ProductFormulaAt (RingHom.id K)) (v : FinPlace K)
    (C D : Coeffs K) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∃ S : H.Sample (RingHom.id K) t v, C.close S η ∧ D.close S η := by
  obtain ⟨t,ht,S,hS⟩ := close_all pf v (C.prod D) hη
  have each (i : C.idx) (j : D.idx) := hS (i,j)
  have pair (i : C.idx) (j : D.idx) :
      (H.real C.layout (C.table i) - S.price.real C.layout (C.table i)) +
      (H.real D.layout (D.table j) - S.price.real D.layout (D.table j)) ≤ η := by
    rw [← add_sub_add_comm, ← H.real_tmul C.layout D.layout (C.nonzero i) (D.nonzero j),
      ← S.price.real_tmul C.layout D.layout (C.nonzero i) (D.nonzero j)]
    exact each i j
  refine ⟨t,ht,S,?_,?_⟩
  · intro i
    obtain ⟨j⟩ := D.nz
    exact (le_add_of_nonneg_right (sub_nonneg.mpr
      (sample_upper S D.layout (D.nonzero j) (D.integral j)))).trans (pair i j)
  · intro j
    obtain ⟨i⟩ := C.nz
    exact (le_add_of_nonneg_left (sub_nonneg.mpr
      (sample_upper S C.layout (C.nonzero i) (C.integral i)))).trans (pair i j)

theorem cold_limit_of_grid (pf : H.ProductFormulaAt (RingHom.id K)) (v : FinPlace K)
    (C : ℕ → Coeffs K) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (grid : ∀ t : ℝ, 0 < t → ∀ S : H.Sample (RingHom.id K) t v,
      ∃ x : ℝ, ∀ k : ℕ, 0 < k → |(C k).score S.price.toFlexPrice k - x| ≤ e k) :
    ∃ b, Tendsto (fun k => (C k).score H.toPrice.toFlexPrice k) atTop (𝓝 b) := by
  apply cold_power_limit H (RingHom.id K) v C e he
  intro m n hm hn η hη
  obtain ⟨t,ht,S,hc,hd⟩ := close_pair pf v (C m) (C n) hη
  obtain ⟨x,hx⟩ := grid t ht S
  exact ⟨t,S,x,hc,hd,hx m hm,hx n hn⟩

end FLT215.Tables

#print axioms FLT215.Tables.close_at_one_place
#print axioms FLT215.Tables.close_all
#print axioms FLT215.Tables.close_pair
#print axioms FLT215.Tables.cold_limit_of_grid
