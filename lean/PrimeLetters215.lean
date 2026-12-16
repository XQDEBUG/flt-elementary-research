import WindowLetters215
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! One alphabet for the union of the residue primes. The first term is
   padded so that the family is defined even at power one. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PrimeLetters
open FLT215.Fourier
open scoped Classical

def target (n : ℕ) := max 2 ((n+1)^2)

def count (p : Nat.Primes) (n : ℕ) := p.val ^ Nat.clog p.val (target n)

theorem target_gt (n : ℕ) : 1 < target n := by unfold target; omega

theorem target_eq {n : ℕ} (hn : 0 < n) : target n = (n+1)^2 := by
  exact max_eq_right (by nlinarith)

theorem count_bounds (p : Nat.Primes) (n : ℕ) :
    target n ≤ count p n ∧ count p n < p.val * target n := by
  have hp := p.property.one_lt
  have ht := target_gt n
  refine ⟨Nat.le_pow_clog hp _,?_⟩
  have hx := Nat.pow_pred_clog_lt_self hp ht
  have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos hp ht)
  calc
    count p n = p.val ^ ((Nat.clog p.val (target n)).pred + 1) :=
      congrArg (fun k : ℕ => p.val ^ k) he.symm
    _ = p.val * p.val ^ (Nat.clog p.val (target n)).pred := by rw [pow_succ']
    _ < _ := Nat.mul_lt_mul_of_pos_left hx p.property.pos

theorem least (p : Nat.Primes) (n k : ℕ) (h : target n ≤ p.val ^ k) :
    count p n ≤ p.val ^ k :=
  Nat.pow_le_pow_right p.property.pos (Nat.clog_le_of_le_pow h)

def order (p : Nat.Primes) (n : ℕ) := count p n - 1

theorem order_pos (p : Nat.Primes) (n : ℕ) : 0 < order p n :=
  Nat.sub_pos_of_lt ((target_gt n).trans_le (count_bounds p n).1)

theorem order_succ (p : Nat.Primes) (n : ℕ) : order p n + 1 = count p n :=
  Nat.sub_add_cancel ((target_gt n).le.trans (count_bounds p n).1)

theorem order_unit (p : Nat.Primes) (n : ℕ) : ¬ p.val ∣ order p n := by
  intro h
  have hp : p.val ∣ count p n := dvd_pow_self _ (Nat.clog_pos p.property.one_lt (target_gt n)).ne'
  rw [← order_succ] at hp
  exact p.property.not_dvd_one ((Nat.dvd_add_right h).mp hp)

variable (P : Finset Nat.Primes) (n : ℕ)

def modulus := 2 * ∏ p : P, order p.val n

theorem modulus_ge : 2 ≤ modulus P n := by
  have h : 0 < ∏ p : P, order p.val n := Finset.prod_pos fun p _ => order_pos _ _
  unfold modulus
  omega

instance modulus_ne : NeZero (modulus P n) := ⟨(lt_of_lt_of_le (by decide : 0 < 2) (modulus_ge P n)).ne'⟩

theorem order_dvd (p : P) : order p.val n ∣ modulus P n :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : P => order q.val n) (Finset.mem_univ p)) _

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

def root := (HasEnoughRootsOfUnity.exists_primitiveRoot A (modulus P n)).choose

def alphabet : Letters (root P n A) (modulus P n) where
  root := (HasEnoughRootsOfUnity.exists_primitiveRoot A (modulus P n)).choose_spec
  P := ↥P
  order p := order p.val n
  divides := order_dvd P n

theorem slot_card (p : P) : Fintype.card (Slot A (order p.val n)) = count p.val n := by
  letI : NeZero (order p.val n) := ⟨(order_pos p.val n).ne'⟩
  obtain ⟨_,hr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (order p.val n)
  rw [Fintype.card_option,Fintype.card_coe,hr.card_nthRootsFinset,order_succ]

theorem word_card : Nat.card (alphabet P n A).Word = ∏ p : P, count p.val n := by
  change Nat.card (∀ p : P, Slot A (order p.val n)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl fun p _ => slot_card P n A p

end FLT215.PrimeLetters

#print axioms FLT215.PrimeLetters.target_eq
#print axioms FLT215.PrimeLetters.count_bounds
#print axioms FLT215.PrimeLetters.least
#print axioms FLT215.PrimeLetters.order_unit
#print axioms FLT215.PrimeLetters.modulus_ge
#print axioms FLT215.PrimeLetters.alphabet
#print axioms FLT215.PrimeLetters.slot_card
#print axioms FLT215.PrimeLetters.word_card
