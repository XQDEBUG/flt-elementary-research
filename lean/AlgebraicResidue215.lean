import PrecisionRing215
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Algebraic.Integral

/-! A locally integral algebraic element need not be integral over Z.
Reduce a primitive equation first, then lift a repetition of powers. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Precision
open Polynomial
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {hv : IsNonarchimedean v}

theorem residue_small (x : integers hv) : IsLocalRing.residue (integers hv) x = 0 ↔ v x.val < 1 := by
  rw [← not_iff_not,← ne_eq,IsLocalRing.residue_ne_zero_iff_isUnit,not_lt]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h.exists_right_inv
    have he : x.val * y.val = 1 := congrArg Subtype.val hy
    calc
      1 = v (x.val * y.val) := by rw [he,map_one]
      _ ≤ v x.val := by rw [map_mul]; exact mul_le_of_le_one_right (v.nonneg _) y.property
  · intro h
    have hn : x.val ≠ 0 := v.ne_zero_iff.mp (zero_lt_one.trans_le h).ne'
    have hi : v x.val⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    exact isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹,hi⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem primitive_mod {p : ℕ} (hp : Nat.Prime p) (f : ℤ[X]) (hf : f.IsPrimitive) :
    f.map (algebraMap ℤ (ZMod p)) ≠ 0 := by
  intro he
  have hu := (isPrimitive_iff_isUnit_of_C_dvd.mp hf) (p : ℤ)
  refine (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p : ℤ)).not_unit
    (hu ((C_dvd_iff_dvd_coeff _ _).mpr (fun i => ?_)))
  have hz := congrArg (fun q : (ZMod p)[X] => q.coeff i) he
  apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
  simpa using hz

theorem repeat_mod {R L : Type} [CommRing R] [CharZero R] [IsDomain R] [Field L]
    (f : R →+* L) {p : ℕ} (hp : Nat.Prime p) [CharP L p] (x : R) (hx : IsAlgebraic ℤ x) :
    ∃ m n : ℕ, m < n ∧ (f x) ^ n = (f x) ^ m := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
  obtain ⟨g,hg,hxg⟩ := hx
  have h : IsAlgebraic (ZMod p) (f x) := by
    refine ⟨_,primitive_mod hp g.primPart g.isPrimitive_primPart,?_⟩
    have eq : (algebraMap (ZMod p) L).comp (algebraMap ℤ (ZMod p)) = f.comp (algebraMap ℤ R) :=
      Subsingleton.elim _ _
    rw [← map_aeval_eq_aeval_map eq,aeval_primPart_eq_zero hg hxg,map_zero]
  let B := Algebra.adjoin (ZMod p) ({f x} : Set L)
  let _ : Module.Finite (ZMod p) B := Algebra.finite_adjoin_simple_of_isIntegral h.isIntegral
  let _ : Finite B := Module.finite_of_finite (ZMod p)
  let z : B := ⟨f x,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => z ^ n)
  have he : (f x)^i = (f x)^j := congrArg Subtype.val heq
  rcases hne.lt_or_gt with hij|hji
  · exact ⟨i,j,hij,he.symm⟩
  · exact ⟨j,i,hji,he⟩

variable [CharZero A] (η : integers hv)

theorem algebraic_integral (hη : 0 < v η.val) {p : ℕ} (hp : Nat.Prime p) (hs : v p < 1)
    (x : integers hv) (hx : IsAlgebraic ℤ x) : IsIntegral ℤ (reduce η x) := by
  let f := IsLocalRing.residue (integers hv)
  have hz : f p = 0 := (residue_small _).mpr (by simpa using hs)
  rw [map_natCast] at hz
  let _ : CharP (Residue hv) p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  obtain ⟨m,n,hmn,he⟩ := repeat_mod f hp x hx
  have hd : v (x ^ n - x ^ m).val < 1 := (residue_small _).mp (by
    change f (x ^ n - x ^ m) = 0
    rw [map_sub,map_pow,map_pow,he,sub_self])
  obtain ⟨k,_,hk⟩ := small_power η hη hd
  have hmon : ((X : ℤ[X]) ^ n - X ^ m).Monic := monic_X_pow_sub (by simpa using hmn)
  refine ⟨_,hmon.pow k,?_⟩
  rw [← aeval_def,map_pow,map_sub,map_pow,map_pow,aeval_X]
  rwa [map_sub,map_pow,map_pow] at hk

end FLT215.Tables.GridFinite.Precision

#print axioms FLT215.Tables.GridFinite.Precision.residue_small
#print axioms FLT215.Tables.GridFinite.Precision.primitive_mod
#print axioms FLT215.Tables.GridFinite.Precision.repeat_mod
#print axioms FLT215.Tables.GridFinite.Precision.algebraic_integral
