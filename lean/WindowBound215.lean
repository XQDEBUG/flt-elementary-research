import WindowTest215

/-! Complex radii and the count in the whole-table Euclidean norm. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) (ρ : A →+* ℂ)

theorem balance {L z : ℝ} (hL : 0 < L) (hz : 0 < z) (hz' : z < 1) :
    Real.exp (Real.log ((1-z)/L)) * (L + Real.exp (Real.log (z*L/(1-z)))) = 1 := by
  have hp := sub_pos.mpr hz'
  rw [Real.exp_log (div_pos hp hL),Real.exp_log (div_pos (mul_pos hz hL) hp)]
  field_simp
  <;> ring

def ceiling (s : I → ℝ) (w : Fin (width I) → ℝ) (i : I) :=
  s i + (if D.formal i then Real.exp (w (privateVars i).e) else 1) *
    ‖ρ (Lifted.coeffMap K A (D.denom i))‖ * Fintype.card (U i)

variable [Finite T] (d : ℕ)

theorem bounded (S : (D.action d).Positions) (s z : I → ℝ) (w : Fin (width I) → ℝ)
    (hx : ∀ y i, ‖ρ (Lifted.coeffMap K A (D.signal y i))‖ ≤ s i)
    (hL : ∀ i, 0 < D.ceiling ρ s w i) (hz : ∀ i, 0 < z i) (hz' : ∀ i, z i < 1)
    (hu : ∀ i, w (privateVars i).u = Real.log ((1-z i)/D.ceiling ρ s w i))
    (hv : ∀ i, w (privateVars i).v = Real.log (z i * D.ceiling ρ s w i / (1-z i))) :
    (D.test d S).bounded ρ w := by
  change ∀ f : Fin (width I) → ℂ, (∀ i, ‖f i‖ = Real.exp (w i)) →
    ∀ (y : D.all.Inputs) (k : Row I d), ‖MvPolynomial.eval₂Hom ρ f ((D.action d).row ζ y k)‖ ≤ 1
  intro f hf y k
  rw [D.row,poly,map_prod,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  have ht : ‖ρ (∑ j, E.value (D.upper y i j))‖ ≤ (Fintype.card (U i) : ℝ) := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp [E.norm]
  refine (privateVars i).routed_norm ρ f _ _ _ _ _ _ (hx (W.input D.copies y) i)
    ht (E.norm ρ (D.base y i)).le ?_
  simp only [hf]
  change Real.exp (w (privateVars i).u) * (D.ceiling ρ s w i + Real.exp (w (privateVars i).v)) ≤ 1
  rw [hu,hv,balance (hL i) (hz i) (hz' i)]

theorem count (S : (D.action d).Positions) :
    (D.test d S).chargeBound = Real.log (Nat.card D.all.Inputs) / 2 +
      (Nat.card I : ℝ) * Real.log (d+1) / 2 := by
  change Real.log (Nat.card (D.all.Inputs × (I → Fin (d+1)))) / 2 = _
  have hn : 0 < (Nat.card D.all.Inputs : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Real.log_mul hn.ne' (by positivity),Real.log_pow,add_div]

theorem square_count (S : (D.action d).Positions) {n : ℕ} (hn : d+1 = n^2) :
    (D.test d S).chargeBound = Real.log (Nat.card D.all.Inputs) / 2 + (Nat.card I : ℝ) * Real.log n := by
  rw [D.count d S,← Nat.cast_one (R := ℝ),← Nat.cast_add,hn,Nat.cast_pow,Real.log_pow]
  norm_num
  <;> ring

theorem inputs_card : Nat.card D.all.Inputs = Nat.card W.Inputs *
    Nat.card E.Word ^ Nat.card (Σ i, Option (U i)) := by
  rw [Nat.card_congr (W.separate (X := E.Word) D.copies),Nat.card_prod,Nat.card_fun]

end FLT215.Windows

#print axioms FLT215.Windows.balance
#print axioms FLT215.Windows.bounded
#print axioms FLT215.Windows.count
#print axioms FLT215.Windows.square_count
#print axioms FLT215.Windows.inputs_card
