import WindowRing215
import OAI.NumberTheory.Beal.LocalModel.Construction

/-! The principal precision ideal and the closed valuation ball give
the same equivalence relation. Identify a model ring with a finite
subring of the manuscript quotient and keep its original lifts. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Precision
open OAI.NumberTheory.Beal
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {hv : IsNonarchimedean v}
  (η : integers hv)

theorem reduce_eq (hη : 0 < v η.val) (x y : integers hv) :
    reduce η x = reduce η y ↔ v (x.val - y.val) ≤ v η.val := by
  rw [← sub_eq_zero,← map_sub]
  constructor
  · intro h
    rw [reduce,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at h
    obtain ⟨t,ht⟩ := h
    change v (x - y).val ≤ _
    rw [ht]
    change v (η.val * t.val) ≤ _
    rw [map_mul]
    exact mul_le_of_le_one_right hη.le t.property
  · exact fun h => small_zero η hη h

namespace Lab
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
  (i : LocalModel.ι B)

def level : integers L.ultra :=
  ⟨(p.val : B) ^ LocalModel.prec i,by
    change L.av (_ ^ _) ≤ 1
    rw [map_pow]
    exact (L.threshold_lt i).le⟩

theorem level_abs : L.av (level L i).val = L.threshold i := map_pow _ _ _

def integral (x : L.S i) : integers L.ultra := ⟨x.val,L.av_le_one_of_mem x.property⟩

def rep (x : L.R i) : integers L.ultra := ⟨L.lift i x,L.lift_av x⟩

def code (x : L.R i) := reduce (level L i) (rep L i x)

theorem code_red {x : B} (hx : x ∈ L.S i) :
    code L i (L.red i x) = reduce (level L i) (integral L i ⟨x,hx⟩) := by
  have hη := (L.threshold_pos i).trans_eq (level_abs L i).symm
  apply (reduce_eq _ hη _ _).mpr
  rw [level_abs]
  exact L.lift_red_sub hx

theorem code_inj : Function.Injective (code L i) := by
  intro x y h
  have hη := (L.threshold_pos i).trans_eq (level_abs L i).symm
  have e := (reduce_eq _ hη (rep L i x) (rep L i y)).mp h
  rw [level_abs] at e
  simpa only [L.red_lift] using (L.red_eq_iff (L.lift_mem x) (L.lift_mem y)).mpr e

def encode : L.R i →+* Residues (level L i) where
  toFun := code L i
  map_zero' := by
    rw [← L.red_zero i,code_red L i (L.S i).zero_mem]
    exact map_zero _
  map_one' := by
    rw [← L.red_one i,code_red L i (L.S i).one_mem]
    exact map_one _
  map_add' x y := by
    have h := code_red L i ((L.S i).add_mem (L.lift_mem x) (L.lift_mem y))
    rw [L.red_add (L.lift_mem x) (L.lift_mem y),L.red_lift,L.red_lift] at h
    exact h.trans (map_add _ (rep L i x) (rep L i y))
  map_mul' x y := by
    have h := code_red L i ((L.S i).mul_mem (L.lift_mem x) (L.lift_mem y))
    rw [L.red_mul (L.lift_mem x) (L.lift_mem y),L.red_lift,L.red_lift] at h
    exact h.trans (map_mul _ (rep L i x) (rep L i y))

def equiv : L.R i ≃+* (encode L i).range :=
  RingEquiv.ofLeftInverse (f := encode L i)
    (Function.leftInverse_invFun (show Function.Injective (encode L i) from code_inj L i))

def sectionData : SectionData (level L i) where
  B := (encode L i).range
  finite := Finite.of_equiv _ (equiv L i).toEquiv
  lift x := rep L i ((equiv L i).symm x)
  zero := by rw [map_zero]; exact Subtype.ext (L.lift_zero i)
  right x := congrArg Subtype.val ((equiv L i).apply_symm_apply x)

theorem same_lift (x : L.R i) :
    ((sectionData L i).lift (equiv L i x)).val = L.lift i x := by
  change L.lift i ((equiv L i).symm (equiv L i x)) = _
  rw [RingEquiv.symm_apply_apply]

theorem same_label {x : B} (hx : x ∈ L.S i) :
    (equiv L i (L.red i x)).val = reduce (level L i) (integral L i ⟨x,hx⟩) :=
  code_red L i hx

theorem allowed {x : B} (hx : x ∈ L.S i) : x ∈ (sectionData L i).allowed :=
  ((sectionData L i).mem (x := integral L i ⟨x,hx⟩)).mpr ⟨L.red i x,code_red L i hx⟩

end Lab
end FLT215.Tables.GridFinite.Precision

#print axioms FLT215.Tables.GridFinite.Precision.reduce_eq
#print axioms FLT215.Tables.GridFinite.Precision.Lab.code_inj
#print axioms FLT215.Tables.GridFinite.Precision.Lab.encode
#print axioms FLT215.Tables.GridFinite.Precision.Lab.sectionData
#print axioms FLT215.Tables.GridFinite.Precision.Lab.same_lift
#print axioms FLT215.Tables.GridFinite.Precision.Lab.same_label
#print axioms FLT215.Tables.GridFinite.Precision.Lab.allowed
