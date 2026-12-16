import PrimeResidue215

/-! The modified slot exhausts the Frobenius fixed points. We first
   count in the residue field, then use nilpotence for uniqueness. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PrimeLetters
open OAI.NumberTheory.Beal Polynomial
open Tables.GridFinite Tables.GridFinite.Precision
open scoped Classical

theorem exhaust {F Z : Type} [Field F] [Fintype Z] {m : ℕ} (hm : 1 < m)
    (f : Z → F) (hi : Function.Injective f) (hc : Fintype.card Z = m)
    (hf : ∀ z, f z ^ m = f z) {x : F} (hx : x ^ m = x) : ∃ z, f z = x := by
  let g : F[X] := X ^ m - X
  have hd : g.natDegree = m := by
    rw [show g = X ^ m - X from rfl,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    simpa using hm
  have hn : g ≠ 0 := fun e => by rw [e,natDegree_zero] at hd; omega
  have mem (u : F) (hu : u ^ m = u) : u ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [g,hu]
  have he : Finset.univ.image f = g.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      exact mem _ (hf z)
    · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,hc]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans_eq hd)
  have hh := mem x hx
  rw [← he] at hh
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hh
  exact ⟨z,hz⟩

theorem fixed_nil {R : Type} [CommRing R] {x : R} {m : ℕ} (hm : 1 < m)
    (hx : x ^ m = x) {a : ℕ} (ha : x ^ a = 0) : x = 0 := by
  have it (k : ℕ) : x ^ (m ^ k) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_mul,ih,hx]
  have e := pow_eq_zero_of_le (Nat.le_pow_clog hm a) ha
  exact (it _).symm.trans e

variable {A B : Type} [Field A] [Field B] [CharZero B] {p : Nat.Primes}
  (L : LocalModel B p) (ι : A →+* B) (n : ℕ)

def atPrime : integers L.ultra := ⟨(p.val : B),L.av_p_lt.le⟩

abbrev ModP := Residues (atPrime L)

theorem prime_eq (x y : integers L.ultra) :
    reduce (atPrime L) x = reduce (atPrime L) y ↔ L.av (x.val-y.val) ≤ L.av p.val :=
  reduce_eq _ L.av_p_pos _ _

theorem residue_of_eq {x y : integers L.ultra} (h : reduce (atPrime L) x = reduce (atPrime L) y) :
    IsLocalRing.residue (integers L.ultra) x = IsLocalRing.residue (integers L.ultra) y := by
  rw [← sub_eq_zero,← map_sub]
  exact (residue_small _).mpr (((prime_eq L x y).mp h).trans_lt L.av_p_lt)

theorem mod_char : CharP (ModP L) p.val := by
  haveI : Nontrivial (ModP L) := by
    refine ⟨0,1,fun h => zero_ne_one (α := Residue L.ultra) ?_⟩
    simpa using residue_of_eq L (x := 0) (y := 1) (by rw [map_zero,map_one]; exact h)
  apply (CharP.charP_iff_prime_eq_zero p.property).mpr
  rw [← map_natCast (reduce (atPrime L))]
  exact small_zero _ L.av_p_pos (by simp [atPrime])

def smallRing : Subring (ModP L) :=
  letI := mod_char L
  letI : Fact p.val.Prime := ⟨p.property⟩
  (iterateFrobenius (ModP L) p.val (Nat.clog p.val (target n))).eqLocus (RingHom.id _)

theorem small_iff (x : ModP L) : x ∈ smallRing L n ↔ x ^ count p n = x := Iff.rfl

theorem letter_fixed (z : Symbol A p n) : integerLetter L ι n z ^ count p n = integerLetter L ι n z := by
  apply Subtype.ext
  change ι (modified z) ^ count p n = ι (modified z)
  rw [← map_pow,modified_fixed]

def intoSmall (z : Symbol A p n) : smallRing L n :=
  ⟨reduce (atPrime L) (integerLetter L ι n z),(small_iff L n _).mpr (by rw [← map_pow,letter_fixed])⟩

theorem intoSmall_inj : Function.Injective (intoSmall L ι n) := fun _ _ h =>
  residue_injective L ι n (residue_of_eq L (congrArg Subtype.val h))

theorem unique_mod {x y : integers L.ultra} (hx : reduce (atPrime L) x ∈ smallRing L n)
    (hy : reduce (atPrime L) y ∈ smallRing L n)
    (he : IsLocalRing.residue (integers L.ultra) x = IsLocalRing.residue (integers L.ultra) y) :
    reduce (atPrime L) x = reduce (atPrime L) y := by
  have hs : L.av (x-y).val < 1 := (residue_small _).mp (by rw [map_sub,he,sub_self])
  obtain ⟨a,_,ha⟩ := small_power (atPrime L) L.av_p_pos hs
  rw [← sub_eq_zero,← map_sub]
  refine fixed_nil ((target_gt n).trans_le (count_bounds p n).1) ?_ ha
  rw [← small_iff,map_sub]
  exact (smallRing L n).sub_mem hx hy

variable [CharZero A] [IsAlgClosed A]

theorem symbol_card (p : Nat.Primes) : Fintype.card (Symbol A p n) = count p n :=
  slot_card {p} n A ⟨p,Finset.mem_singleton_self p⟩

theorem intoSmall_surj : Function.Surjective (intoSmall L ι n) := by
  intro y
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y.val
  change reduce (atPrime L) x = y.val at hx
  have hm : reduce (atPrime L) x ∈ smallRing L n := hx.symm ▸ y.property
  let f := IsLocalRing.residue (integers L.ultra)
  have hfx : f x ^ count p n = f x := by
    rw [← map_pow]
    exact residue_of_eq L (by rw [map_pow]; exact (small_iff L n _).mp hm)
  have hf (z) : residueLetter L ι n z ^ count p n = residueLetter L ι n z := by
    rw [residueLetter,← map_pow,letter_fixed]
  obtain ⟨z,hz⟩ := exhaust ((target_gt n).trans_le (count_bounds p n).1) _ (residue_injective L ι n)
    (symbol_card (A := A) n p) hf hfx
  exact ⟨z,Subtype.ext ((unique_mod L n (intoSmall L ι n z).property hm hz).trans hx)⟩

def smallEquiv : Symbol A p n ≃ smallRing L n :=
  Equiv.ofBijective _ ⟨intoSmall_inj L ι n,intoSmall_surj L ι n⟩

end FLT215.PrimeLetters

#print axioms FLT215.PrimeLetters.exhaust
#print axioms FLT215.PrimeLetters.fixed_nil
#print axioms FLT215.PrimeLetters.mod_char
#print axioms FLT215.PrimeLetters.unique_mod
#print axioms FLT215.PrimeLetters.smallEquiv
