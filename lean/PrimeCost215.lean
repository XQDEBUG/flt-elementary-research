import PrimeLetters215
import PlanPassage215

/-! The norm charge at the actual temperature of each window. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window
open Filter Topology
open scoped Classical NumberField

namespace PrimeLetters

theorem cast_top : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop := by
  simp only [Nat.cast_add,Nat.cast_one]
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem log_power : Tendsto (fun n : ℕ => Real.log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ))
    atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp cast_top

theorem log_count_le (p : Nat.Primes) {n : ℕ} (hn : 0 < n) :
    Real.log (count p n) ≤ Real.log p.val + 2 * Real.log ((n+1 : ℕ) : ℝ) := by
  have h := count_bounds p n
  have hx : 0 < (count p n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans ((target_gt n).trans_le h.1))
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  have he := Real.log_le_log hx (Nat.cast_le.mpr h.2.le)
  rw [target_eq hn,Nat.cast_mul,Nat.cast_pow,Real.log_mul hp.ne' (by positivity),Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  exact he

theorem log_count (p : Nat.Primes) :
    Tendsto (fun n : ℕ => Real.log (count p n) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => Real.log p.val / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop cast_top
  have hu := hx.add (log_power.const_mul 2)
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (Real.log_nonneg (Nat.one_le_cast.mpr ((target_gt n).le.trans (count_bounds p n).1)))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (log_count_le p hn) (Nat.cast_nonneg _)

variable (P : Finset Nat.Primes) (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

theorem log_word : Tendsto (fun n => Real.log (Nat.card (alphabet P n A).Word) /
    ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset P) (fun p _ => log_count p.val)
  rw [Finset.sum_const_zero] at h
  refine h.congr fun n => ?_
  rw [word_card,Nat.cast_prod,Real.log_prod,Finset.sum_div]
  intro p _
  exact Nat.cast_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le ((target_gt n).le.trans (count_bounds p.val n).1)))

end PrimeLetters

namespace WindowPlan
open PrimeLetters
variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A] [CharZero A]
  [IsAlgClosed A] {J : Type} [Fintype J] (P : J → WindowPlan K) (ρ : A →+* ℂ)
  (e : Plane) (S δ : ℝ) (h : AllReady ρ S δ P) (primes : Finset Nat.Primes)

abbrev primeSeries := series P ρ e S δ h (fun n => alphabet primes n A)

def charge (n : ℕ) (j : J) :=
  (primeSeries P ρ e S δ h primes n j).t * (primeSeries P ρ e S δ h primes n j).test.chargeBound

theorem charge_eq (n : ℕ) (j : J) :
    charge P ρ e S δ h primes n j =
    (P j).band.κ / ((n+1 : ℕ) : ℝ) *
      ((Real.log (Nat.card (P j).W.Inputs) + (Nat.card (Σ i, Option ((P j).U i)) : ℝ) *
        Real.log (Nat.card (alphabet primes n A).Word)) / 2 +
        (Nat.card (P j).I : ℝ) * Real.log ((n+1 : ℕ) : ℝ)) := by
  have hx : 0 < (Nat.card (primeSeries P ρ e S δ h primes n j).W.Inputs : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hw : 0 < (Nat.card (alphabet primes n A).Word : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [charge,Occurrence.cost _ (degree_eq n),Windows.inputs_card,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul hx.ne' (pow_ne_zero _ hw.ne'),Real.log_pow]
  rfl

theorem charge_vanish (j : J) :
    Tendsto (fun n => charge P ρ e S δ h primes n j) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => Real.log (Nat.card (P j).W.Inputs) / ((n+1 : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop cast_top
  have hw := (log_word primes A).const_mul (Nat.card (Σ i, Option ((P j).U i)) : ℝ)
  have ht := (((hx.add hw).div_const 2).add (log_power.const_mul (Nat.card (P j).I : ℝ))).const_mul
    (P j).band.κ
  simp only [mul_zero,add_zero,zero_div] at ht
  refine ht.congr fun n => ?_
  rw [charge_eq]
  ring

end WindowPlan
end FLT215

#print axioms FLT215.PrimeLetters.log_count_le
#print axioms FLT215.PrimeLetters.log_count
#print axioms FLT215.PrimeLetters.log_word
#print axioms FLT215.WindowPlan.charge_eq
#print axioms FLT215.WindowPlan.charge_vanish
