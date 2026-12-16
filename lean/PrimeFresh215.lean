import PrimeJoint215

/-! Splitting a fresh slot off the actual input space. No distribution
claim is made about a subsequent pullback of these inputs. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Tables Tables.RearWord PrimeLetters Filter Topology
open scoped Classical NumberField

namespace PrimeLetters
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {P : Finset Nat.Primes}
  {p : Nat.Primes} {n : ℕ} (hp : p ∈ P)

abbrev Remaining (A : Type) [Field A] (hp : p ∈ P) (n : ℕ) :=
  ∀ i : {j : P // j ≠ ⟨p,hp⟩}, Symbol A i.val.val n

def splitSlot : (alphabet P n A).Word ≃ Symbol A p n × Remaining A hp n :=
  Equiv.piSplitAt (⟨p,hp⟩ : P) (fun j => Symbol A j.val n)

theorem uniform {X Y Z : Type} [Finite X] [Finite Y] [Finite Z] [Nonempty Z]
    (e : X ≃ Y × Z) (g : Y → ℝ) :
    (∑' x, g (e x).1) / Nat.card X = (∑' y, g y) / Nat.card Y := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite Z
  have hz : (Fintype.card Z : ℝ) ≠ 0 := by positivity
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,tsum_fintype,tsum_fintype,
    Fintype.sum_equiv e _ (fun x => g x.1) (fun _ => rfl),Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    Nat.card_eq_fintype_card]
  rw [mul_comm (Fintype.card Y : ℝ),mul_div_mul_left _ _ hz]

def flag {p : Nat.Primes} {n : ℕ} (z : Symbol A p n) : Bool := z.isNone

theorem count_gt (p : Nat.Primes) (n : ℕ) : 1 < (count p n : ℝ) := by
  exact_mod_cast (target_gt n).trans_le (count_bounds p n).1

def code (m : ℝ) (q : Bool) : ℝ :=
  if q then Real.log m else Real.log (m / (m-1))

theorem code_sum {m : ℝ} (hm : 1 < m) : ∑ q : Bool, Real.exp (-code m q) = 1 := by
  have h0 : 0 < m := by linarith
  have h1 : 0 < m - 1 := by linarith
  rw [Fintype.sum_bool]
  simp only [code,if_true,Bool.false_eq_true,if_false,Real.exp_neg,Real.exp_log h0,
    Real.exp_log (div_pos h0 h1),inv_div]
  field_simp
  <;> ring

theorem code_bound {m : ℝ} (hm : 1 < m) (s : Finset Bool) :
    ∑ q ∈ s, Real.exp (-code m q) ≤ 1 := by
  rw [← code_sum hm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => (Real.exp_pos _).le)

theorem mean_flag (A : Type) [Field A] [CharZero A] [IsAlgClosed A] (p : Nat.Primes) (n : ℕ)
    (g : Bool → ℝ) :
    (∑' z : Symbol A p n, g (flag z)) / Nat.card (Symbol A p n) =
      (g true + ((count p n : ℝ) - 1) * g false) / count p n := by
  have hc := slot_card {p} n A ⟨p,Finset.mem_singleton_self _⟩
  change Fintype.card (Symbol A p n) = count p n at hc
  rw [tsum_fintype,Nat.card_eq_fintype_card,hc]
  rw [Fintype.card_option] at hc
  rw [← hc,Fintype.sum_option]
  simp [flag]

theorem mean_code_le {m : ℝ} (hm : 1 < m) :
    (code m true + (m - 1) * code m false) / m ≤ (1 + Real.log m) / m := by
  have hm' : 0 < m := by linarith
  have h1 : 0 < m - 1 := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm' h1)) h1.le
  rw [mul_sub,mul_div_cancel₀ _ h1.ne',mul_one] at h
  apply div_le_div_of_nonneg_right _ hm'.le
  simp only [code,if_true,Bool.false_eq_true,if_false]
  linarith

def flagError (p : Nat.Primes) (n : ℕ) := (1 + Real.log (count p n)) / count p n

theorem flagError_nonneg (p : Nat.Primes) (n : ℕ) : 0 ≤ flagError p n := by
  have hm := count_gt p n
  exact div_nonneg (add_nonneg zero_le_one (Real.log_nonneg hm.le)) (zero_le_one.trans hm.le)

theorem flagError_vanish (p : Nat.Primes) : Tendsto (flagError p) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (count p n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) cast_top
    apply Nat.cast_le.mpr
    have hc := (count_bounds p n).1
    unfold target at hc
    exact le_trans (by nlinarith : n + 1 ≤ (n+1)^2) ((le_max_right _ _).trans hc)
  have h₁ : Tendsto (fun n => 1 / (count p n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  unfold flagError
  simpa only [add_div,add_zero,Function.comp_def,id_eq] using h₁.add h₂

theorem finite_flagError_vanish (primes : Finset Nat.Primes) :
    Tendsto (fun n => ∑ p ∈ primes, flagError p n) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum primes (fun p _ => flagError_vanish p)

end PrimeLetters

namespace Windows
variable {K : Type} [Field K] [NumberField K] {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  {n : ℕ} {P : Finset Nat.Primes} {p : Nat.Primes}
  (D : Windows K (alphabet P n A) W T U) (hp : p ∈ P) (j : Σ i, Option (U i))

abbrev Rest := Remaining A hp n × (({l // l ≠ j} → (alphabet P n A).Word) × W.Inputs)

def splitFresh : D.all.Inputs ≃ Symbol A p n × Rest (A := A) (W := W) (n := n) hp j :=
  (W.separate D.copies).trans ((Equiv.prodComm ..).trans
    (((Equiv.funSplitAt j _).prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc ..).trans
      (((splitSlot hp).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc ..)))))

def symbol (y : D.all.Inputs) : Symbol A p n := slot hp (W.fresh D.copies y j)

theorem fresh_old (y : D.all.Inputs) :
    (D.splitFresh hp j y).1 = D.symbol hp j y ∧ (D.splitFresh hp j y).2.2.2 = W.input D.copies y :=
  ⟨rfl,rfl⟩

theorem fresh_mean (g : Bool → ℝ) :
    (∑' y : D.all.Inputs, g (flag (D.symbol hp j y))) / Nat.card D.all.Inputs =
      (g true + ((PrimeLetters.count p n : ℝ) - 1) * g false) / PrimeLetters.count p n := by
  exact (PrimeLetters.uniform (D.splitFresh hp j) (fun z => g (flag z))).trans (mean_flag A p n g)

theorem fresh_code :
    (∑' y : D.all.Inputs, code (PrimeLetters.count p n) (flag (D.symbol hp j y))) /
      Nat.card D.all.Inputs ≤ (1 + Real.log (PrimeLetters.count p n)) / PrimeLetters.count p n := by
  rw [D.fresh_mean hp j (code (PrimeLetters.count p n))]
  exact mean_code_le (count_gt p n)

theorem fresh_bound :
    (∑' y : D.all.Inputs, code (PrimeLetters.count p n) (flag (D.symbol hp j y))) /
      Nat.card D.all.Inputs ≤ ∑ r ∈ P, flagError r n :=
  (D.fresh_code hp j).trans (Finset.single_le_sum (f := fun r => flagError r n)
    (fun r _ => flagError_nonneg r n) hp)

end Windows
end FLT215

#print axioms FLT215.PrimeLetters.uniform
#print axioms FLT215.PrimeLetters.code_sum
#print axioms FLT215.PrimeLetters.code_bound
#print axioms FLT215.PrimeLetters.mean_flag
#print axioms FLT215.PrimeLetters.mean_code_le
#print axioms FLT215.PrimeLetters.flagError_vanish
#print axioms FLT215.PrimeLetters.finite_flagError_vanish
#print axioms FLT215.Windows.fresh_old
#print axioms FLT215.Windows.fresh_mean
#print axioms FLT215.Windows.fresh_code
#print axioms FLT215.Windows.fresh_bound
