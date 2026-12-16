import RecordedOrigin215
import Torus215

/-! Count one occupied entry for each assignment and row, irrespective
of how many copies and deterministic records were retained. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.RearWord
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open GridFinite
open scoped Classical

variable (W : RearWord) {A J T : Type} [Field A] {r D : ℕ}
  (o : ∀ b, W.copies b) (old : W.Inputs → T) (G : W.Inputs → J → Poly A r)

def copiesOf (y : W.Inputs) : W.Space := fun b _ => y b

theorem read_copies (y : W.Inputs) : W.read o (W.copiesOf y) = y := rfl

theorem copies_eq_one (y : W.Inputs) : W.table A (W.copiesOf y) = 1 := by
  simp [table,copiesOf,shared]

theorem copies_of_nonzero (x : W.Space) (h : W.table A x ≠ 0) :
    W.copiesOf (W.read o x) = x := by
  funext b i
  change x b (o b) = x b i
  by_contra he
  apply h
  refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  exact ite_eq_right (fun hx => he (hx (o b) i))

def occupied (y : W.Inputs × J) : W.Space × T × J := (W.copiesOf y.1,old y.1,y.2)

theorem occupied_eval (y : W.Inputs × J) : W.recorded o old G (W.occupied old y) = G y.1 y.2 := by
  simp only [occupied,recorded,attached,W.copies_eq_one,W.read_copies,ite_true,map_one,one_mul]

theorem outside (x : W.Space × T × J) (h : x ∉ Set.range (W.occupied (J := J) old)) :
    W.recorded o old G x = 0 := by
  by_cases hn : W.table A x.1 = 0
  · simp [recorded,hn]
  have he : x.2.1 ≠ old (W.read o x.1) := fun he =>
    h ⟨(W.read o x.1,x.2.2),Prod.ext (W.copies_of_nonzero o x.1 hn) (Prod.ext he.symm rfl)⟩
  simp [recorded,attached,he]

theorem degree (hd : ∀ y, Degree (G y) D) : Degree (W.recorded o old G) D := by
  intro x i
  refine (MvPolynomial.degreeOf_C_mul_le (W.attached o old G x) i (W.table A x.1)).trans ?_
  unfold attached
  split
  · exact hd _ _ _
  · simp

variable [Finite J] [Finite T] (ρ : A →+* ℂ)

theorem squared_norm (z : Fin r → ℂ) :
    (∑ᶠ x, ‖MvPolynomial.eval₂Hom ρ z (W.recorded o old G x)‖ ^ 2) =
    ∑ᶠ y : W.Inputs × J, ‖MvPolynomial.eval₂Hom ρ z (G y.1 y.2)‖ ^ 2 := by
  let _ := Fintype.ofFinite (W.Inputs × J)
  let _ := Fintype.ofFinite (W.Space × T × J)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  have hinj : Function.Injective (W.occupied (J := J) old) := by
    intro a b h
    exact Prod.ext (congrArg (fun x : W.Space × T × J => W.read o x.1) h)
      (congrArg (fun x : W.Space × T × J => x.2.2) h)
  symm
  refine Fintype.sum_of_injective _ hinj _ _ (fun x h => ?_) (fun y => ?_)
  · rw [W.outside o old G x h]
    simp
  · rw [W.occupied_eval]

theorem torus [Nonempty J] (w : Fin r → ℝ)
    (bound : ∀ z : Fin r → ℂ, (∀ i, ‖z i‖ = Real.exp (w i)) →
      ∀ y j, ‖MvPolynomial.eval₂Hom ρ z (G y j)‖ ≤ 1) :
    TorusBound ρ (W.recorded o old G) w (Real.log (Nat.card (W.Inputs × J)) / 2) := by
  intro z hz
  let _ := Fintype.ofFinite (W.Inputs × J)
  have hc : 0 < (Nat.card (W.Inputs × J) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [W.squared_norm,Real.exp_half,Real.exp_log hc,finsum_eq_sum_of_fintype]
  refine Real.sqrt_le_sqrt ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun y _ => ?_)) ?_
  · exact (pow_le_pow_left₀ (norm_nonneg _) (bound z hz y.1 y.2) 2).trans_eq (one_pow _)
  · simp [Nat.card_eq_fintype_card]

end FLT215.Tables.RearWord

#print axioms FLT215.Tables.RearWord.copies_of_nonzero
#print axioms FLT215.Tables.RearWord.degree
#print axioms FLT215.Tables.RearWord.squared_norm
#print axioms FLT215.Tables.RearWord.torus
