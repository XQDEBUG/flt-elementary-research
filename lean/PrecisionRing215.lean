import GridFinite215
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Data.ZMod.Basic

/-! A common precision quotient. Each strictly small generator becomes
nilpotent at the chosen precision. No uniform exponent is needed. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Precision
open Filter Topology
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {hv : IsNonarchimedean v}
  (η : integers hv)

abbrev Residues := (integers hv) ⧸ Ideal.span ({η} : Set (integers hv))
abbrev reduce := Ideal.Quotient.mk (Ideal.span ({η} : Set (integers hv)))

def Generator (v : AbsoluteValue A ℝ) (x : A) : Prop := v x < 1 ∨ IsIntegral ℤ x

theorem small_zero (hη : 0 < v η.val) {x : integers hv} (hx : v x.val ≤ v η.val) :
    reduce η x = 0 := by
  have h : v (x.val / η.val) ≤ 1 := by rw [map_div₀]; exact (div_le_one hη).mpr hx
  rw [reduce,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  refine ⟨⟨x.val / η.val,h⟩,Subtype.ext ?_⟩
  exact (mul_div_cancel₀ x.val (v.ne_zero_iff.mp hη.ne')).symm

theorem small_power (hη : 0 < v η.val) {x : integers hv} (hx : v x.val < 1) :
    ∃ n : ℕ, 0 < n ∧ (reduce η x)^n = 0 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) hx
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and (h.eventually_lt_const hη)).exists
  refine ⟨n,hn,?_⟩
  rw [← map_pow]
  apply small_zero η hη
  change v (x.val ^ n) ≤ _
  rw [map_pow]
  exact he.le

theorem residual_integral (hη : 0 < v η.val) {x : integers hv}
    (hx : v x.val < 1 ∨ IsIntegral ℤ x.val) : IsIntegral ℤ (reduce η x) := by
  rcases hx with hx | hx
  · obtain ⟨n,hn,he⟩ := small_power η hη hx
    exact IsIntegral.of_pow hn (by rw [he]; exact isIntegral_zero)
  · have hi : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B := A)).mp hx
    exact hi.map (IsScalarTower.toAlgHom ℤ (integers hv) (Residues η))

theorem positive_char (hη : 0 < v η.val) {p : ℕ} (hp : 0 < p) (hs : v p < 1) :
    0 < ringChar (Residues η) := by
  have hx : v (p : integers hv).val < 1 := by simpa using hs
  obtain ⟨n,_,hn⟩ := small_power η hη hx
  have hz : ((p ^ n : ℕ) : Residues η) = 0 := by
    rw [map_natCast] at hn
    rw [Nat.cast_pow]
    exact hn
  exact Nat.pos_of_dvd_of_pos ((CharP.cast_eq_zero_iff (Residues η) (ringChar (Residues η)) _).mp hz)
    (pow_pos hp n)

theorem finite_subring {R : Type} [CommRing R] (hc : 0 < ringChar R)
    {S : Set R} (hs : S.Finite) (hi : ∀ x ∈ S, IsIntegral ℤ x) :
    ∃ B : Subring R, Finite B ∧ S ⊆ B := by
  let k := ZMod (ringChar R)
  let _ : NeZero (ringChar R) := ⟨hc.ne'⟩
  let _ : Algebra k R := (ZMod.castHom (dvd_refl (ringChar R)) R).toAlgebra
  have hint (x) (hx : x ∈ S) : IsIntegral k x := (hi x hx).tower_top
  let B := Algebra.adjoin k S
  let _ : Module.Finite k B := Algebra.finite_adjoin_of_finite_of_isIntegral hs hint
  exact ⟨B.toSubring,show Finite B from Module.finite_of_finite k,Algebra.subset_adjoin⟩

theorem common_ring (hη : 0 < v η.val) {p : ℕ} (hp : 0 < p) (hs : v p < 1)
    {I : Type} [Finite I] (x : I → integers hv)
    (hx : ∀ i, Generator v (x i).val) :
    ∃ B : Subring (Residues η), Finite B ∧ (∀ i, reduce η (x i) ∈ B) ∧
      ∃ lift : B → integers hv, lift 0 = 0 ∧ ∀ b, reduce η (lift b) = b.val := by
  obtain ⟨B,hb,inc⟩ := finite_subring (positive_char η hη hp hs)
    (Set.finite_range (fun i => reduce η (x i))) (by
      rintro _ ⟨i,rfl⟩
      exact residual_integral η hη (hx i))
  choose l hl using fun b : B => Ideal.Quotient.mk_surjective b.val
  refine ⟨B,hb,fun i => inc (Set.mem_range_self i),fun b => if b = 0 then 0 else l b,by simp,?_⟩
  intro b
  dsimp only
  split
  · subst b
    simp
  · exact hl b

end FLT215.Tables.GridFinite.Precision

#print axioms FLT215.Tables.GridFinite.Precision.small_zero
#print axioms FLT215.Tables.GridFinite.Precision.small_power
#print axioms FLT215.Tables.GridFinite.Precision.residual_integral
#print axioms FLT215.Tables.GridFinite.Precision.positive_char
#print axioms FLT215.Tables.GridFinite.Precision.finite_subring
#print axioms FLT215.Tables.GridFinite.Precision.common_ring
