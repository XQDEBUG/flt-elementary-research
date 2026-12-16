import PrimeLetters215
import DrawLab215
import AlgebraicResidue215

/-! Replacing only the extra letter by zero distinguishes all letters of
   the selected slot in the residue field, hence at every deep stage. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PrimeLetters
open OAI.NumberTheory.Beal
open Tables.GridFinite Tables.GridFinite.Precision FLT215.Fourier Filter
open scoped Classical

theorem separate_roots {R F : Type} [CommRing R] [IsDomain R] [Field F]
    (f : R →+* F) {m : ℕ} (hm : 0 < m) (hf : (m : F) ≠ 0)
    {x y : R} (hx : x ^ m = 1) (hy : y ^ m = 1) (he : f x = f y) : x = y := by
  by_contra h
  have e := geom_sum₂_mul x y m
  rw [hx,hy,sub_self] at e
  have hz := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr h)
  have hsum := congrArg f hz
  rw [RingHom.map_geom_sum₂,he,geom_sum₂_self,map_zero] at hsum
  have hfy : f y ≠ 0 := by
    intro h0
    have hy' := congrArg f hy
    rw [map_pow,h0,zero_pow hm.ne',map_one] at hy'
    exact zero_ne_one hy'
  exact mul_ne_zero hf (pow_ne_zero _ hfy) hsum

variable {A B : Type} [Field A] [Field B] [CharZero B] {p : Nat.Primes}
  (L : LocalModel B p) (ι : A →+* B) (n : ℕ)

abbrev Symbol (A : Type) [Field A] (p : Nat.Primes) (n : ℕ) := Slot A (order p n)

def modified {m : ℕ} : Slot A m → A
  | none => 0
  | some z => z.val

theorem modified_eq {m : ℕ} (z : Slot A m) :
    slotValue z = modified z + if z = none then 1 else 0 := by
  cases z <;> simp [slotValue,modified]

theorem modified_fixed (z : Symbol A p n) : modified z ^ count p n = modified z := by
  rw [← order_succ]
  cases z with
  | none => simp [modified]
  | some z =>
    rw [pow_succ,modified,(Polynomial.mem_nthRootsFinset (order_pos p n) _).mp z.property,one_mul]

theorem modified_mem (z : Symbol A p n) : ι (modified z) ∈ L.O := by
  cases z with
  | none => simp [modified]
  | some z =>
    apply L.mem_O_of_isIntegral
    apply IsIntegral.of_pow (order_pos p n)
    rw [← map_pow,modified,(Polynomial.mem_nthRootsFinset (order_pos p n) _).mp z.property,map_one]
    exact isIntegral_one

def integerLetter (z : Symbol A p n) : integers L.ultra :=
  ⟨ι (modified z),L.av_le_one (modified_mem L ι n z)⟩

theorem integer_pow (z : ↥(Polynomial.nthRootsFinset (order p n) (1 : A))) :
    integerLetter L ι n (some z) ^ order p n = 1 := by
  apply Subtype.ext
  change ι z.val ^ order p n = 1
  rw [← map_pow,(Polynomial.mem_nthRootsFinset (order_pos p n) _).mp z.property,map_one]

def residueLetter (z : Symbol A p n) := IsLocalRing.residue (integers L.ultra) (integerLetter L ι n z)

theorem field_char : CharP (Residue L.ultra) p.val := by
  apply (CharP.charP_iff_prime_eq_zero p.property).mpr
  rw [← map_natCast (IsLocalRing.residue (integers L.ultra))]
  exact (residue_small _).mpr (by simpa using L.av_p_lt)

theorem residue_injective : Function.Injective (residueLetter L ι n) := by
  let f := IsLocalRing.residue (integers L.ultra)
  letI := field_char L
  have hn : (order p n : Residue L.ultra) ≠ 0 :=
    fun h => order_unit p n ((CharP.cast_eq_zero_iff _ p.val _).mp h)
  have hz : residueLetter L ι n none = 0 := by
    have e : integerLetter L ι n none = 0 := Subtype.ext (map_zero ι)
    rw [residueLetter,e,map_zero]
  have hu (z) : residueLetter L ι n (some z) ≠ 0 := by
    intro h
    have he := congrArg f (integer_pow L ι n z)
    rw [map_pow,map_one] at he
    change residueLetter L ι n (some z) ^ order p n = 1 at he
    rw [h,zero_pow (order_pos p n).ne'] at he
    exact zero_ne_one he
  rintro (_|x) (_|y) h
  · rfl
  · exact (hu y (h.symm.trans hz)).elim
  · exact (hu x (h.trans hz)).elim
  · have hxy := separate_roots f (order_pos p n) hn (integer_pow L ι n x) (integer_pow L ι n y) h
    exact congrArg some (Subtype.ext (ι.injective (congrArg Subtype.val hxy)))

theorem stage_injective : ∀ᶠ i in LocalModel.U B,
    (∀ z : Symbol A p n, ι (modified z) ∈ L.S i) ∧
    Function.Injective (fun z : Symbol A p n => L.red i (ι (modified z))) := by
  have hall : ∀ᶠ i in LocalModel.U B, ∀ z : Symbol A p n, ι (modified z) ∈ L.S i :=
    eventually_all.mpr fun z => L.eventually_mem_S (modified_mem L ι n z)
  refine hall.mono fun i hi => ⟨hi,fun x y he => residue_injective L ι n ?_⟩
  unfold residueLetter
  rw [← sub_eq_zero,← map_sub]
  exact (residue_small _).mpr (((L.red_eq_iff (hi x) (hi y)).mp he).trans_lt (L.threshold_lt i))

end FLT215.PrimeLetters

#print axioms FLT215.PrimeLetters.separate_roots
#print axioms FLT215.PrimeLetters.modified_eq
#print axioms FLT215.PrimeLetters.modified_fixed
#print axioms FLT215.PrimeLetters.field_char
#print axioms FLT215.PrimeLetters.residue_injective
#print axioms FLT215.PrimeLetters.stage_injective
