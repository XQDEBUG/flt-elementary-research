import CommonWindows215

/-! The input alphabet, the number of roots and the records may change
with the outer integer. Only the window indices and scaled weights are fixed. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window
open PowerShear Filter Topology
open scoped Classical NumberField

private theorem standard_pair (a b : Plane) : Flat.width {a,b} = dist a b := Flat.Cap.width_pair a b

local instance : DecidableEq Plane := fun _ _ => Classical.propDecidable _

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  {ρ : A →+* ℂ} {I : Type} [Fintype I]

theorem Occurrence.square_tail {M : ℕ} [NeZero M] {ζ : A} {E : Letters ζ M} {d n : ℕ}
    (R : Occurrence K E ρ d) (state : Bool) (a b : Plane) (hn : d+1 = n^2)
    (σ : I ≃ R.I) (c : I → ℝ)
    (scale : ∀ i, (n : ℝ) * (privateVars (σ i)).effective (R.D.formal (σ i)) (R.state state) = c i) :
    R.tail state a b = ∑ i, geometric (Flat.width {a,b}) (Real.exp (-c i) ^ n) := by
  symm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  rw [hn,← Real.exp_nat_mul,← Real.exp_nat_mul,← scale i,Nat.cast_pow]
  congr 2
  ring

theorem Occurrence.tails_vanish {M : ℕ → ℕ} [∀ n, NeZero (M n)] {ζ : ℕ → A}
    {E : ∀ n, Letters (ζ n) (M n)} {d : ℕ → ℕ}
    (R : ∀ n, Occurrence K (E n) ρ (d n)) (state : Bool) (a b : Plane)
    (hn : ∀ n, d n + 1 = (n+1)^2) (σ : ∀ n, I ≃ (R n).I) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (scale : ∀ n i, ((n+1 : ℕ) : ℝ) * (privateVars (σ n i)).effective
      ((R n).D.formal (σ n i)) ((R n).state state) = c i) :
    Tendsto (fun n => (R n).tail state a b) atTop (𝓝 0) := by
  have hd : 0 ≤ Flat.width {a,b} := by
    have he := standard_pair a b
    refine dist_nonneg.trans_eq (he.symm.trans (congrArg Flat.width ?_))
    ext x
    simp
  have term (i : I) := geometric_zero hd (Real.exp_pos (-c i))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hc i)))
  simp only [fun n => (R n).square_tail state a b (hn n) (σ n) c (scale n)]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => term i)

end FLT215

#print axioms FLT215.Occurrence.square_tail
#print axioms FLT215.Occurrence.tails_vanish
