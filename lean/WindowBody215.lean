import WindowScalars215
import WindowArena215
import RawColumn215

/-! Identify every entry of the recorded polynomial table with raw
field powers, keeping the actual copies, old labels and row indices. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) (w : Fin (width I) → ℝ)

def multiplier (i : I) : RatField A (width I) := (privateVars i).rowFactor (D.formal i) A w

def liftValue (y : D.all.Inputs) (i : I) : RatField A (width I) :=
  (privateVars i).entry (D.formal i) w (Lifted.coeffMap K A (D.x y i))
    (Lifted.coeffMap K A (D.denom i)) (∑ j, E.value (D.upper y i j)) (E.value (D.base y i))

def powers {d : ℕ} (y : D.all.Inputs) (k : Row I d) :=
  ∏ i, (D.multiplier w i * D.liftValue w y i) ^ (k i).val

theorem field_powers {d : ℕ} (y : D.all.Inputs) (k : Row I d) :
    algebraMap _ (RatField A (width I)) (D.poly y k) = D.powers w y k := by
  rw [poly,map_prod]
  exact Finset.prod_congr rfl fun i _ => (privateVars i).corrected_row (D.formal i) w _ _ _ _ _

def body (d : ℕ) (z : D.all.Space × T × Row I d) : RatField A (width I) :=
  let y := D.all.read (D.action d).origin z.1
  constants A (width I) (D.all.table A z.1) *
    (if z.2.1 = (D.action d).old y then D.powers w y z.2.2 else 0)

theorem field_body (d : ℕ) (S : (D.action d).Positions) :
    algebraMap (Poly A (width I)) (RatField A (width I)) ∘ ((D.action d).labelled S).poly =
      D.body w d := by
  rw [(D.action d).poly_eq]
  funext z
  simp only [Function.comp_apply,recorded,attached,map_mul,body]
  split
  · rw [D.row,D.field_powers w]
    rfl
  · rw [map_zero,mul_zero,mul_zero]

variable {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  (Q : RationalPrice P w) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) w)

include hv hw in
theorem local_data (i : I) :
    0 < Q.av (D.multiplier w i) ∧ Q.av (D.multiplier w i) < 1 ∧
    ∀ y, Q.av (D.liftValue w y i) ≤ 1 := by
  obtain ⟨h₁,h₂,_⟩ := (privateVars i).factors (D.formal i) Q hv (hw i)
  have hc (x : 𝓞 K) : IsIntegral ℤ (Lifted.coeffMap K A x) :=
    IsIntegral.map (IsScalarTower.toAlgHom ℤ K A) x.isIntegral_coe
  exact ⟨h₁,h₂,fun y => (privateVars i).entry_integral (D.formal i) Q hv (hw i) (hc _) (hc _)
    (IsIntegral.sum _ fun j _ => E.integral _) (E.integral _)⟩

variable [Finite T] {O J : Type} [Fintype O] [Fintype J]

theorem actual_net (d : ℕ) (S : LabelAction.Sites (D.action d) O J) (R : ℝ) :
    Q.price.real (S.actual R) (D.body w d) - R * D.all.rate =
      (D.test d S.positions).path.net P d w R := by
  rw [← D.field_body w d S.positions,← S.exact_layout 0 (D.zero_row d) R,
    Q.polynomial _ ((D.action d).nonzero S.positions 0 (D.zero_row d))
      ((D.action d).degree S.positions (D.degree d))]
  rfl

end FLT215.Windows

#print axioms FLT215.Windows.field_powers
#print axioms FLT215.Windows.field_body
#print axioms FLT215.Windows.local_data
#print axioms FLT215.Windows.actual_net
