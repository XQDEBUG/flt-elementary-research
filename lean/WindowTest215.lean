import WindowFamily215
import WindowLetters215
import RecordedDraw215

/-! Realization of the polynomial table with base and top letters on
disjoint blocks. The base input contains all masks and cut variables. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]

structure Windows (K : Type) [Field K] [NumberField K] (E : Letters ζ M) (W : RearWord)
    (T : Type) {I : Type} [Fintype I] (U : I → Type) [∀ i, Fintype (U i)] where
  origin : ∀ b, W.copies b
  ho : ∀ b, W.position b (origin b) = 0
  copies : Copies (Σ i, Option (U i))
  old : W.Inputs → T
  signal : W.Inputs → I → 𝓞 K
  denom : I → 𝓞 K
  formal : I → Bool

namespace Windows
variable (D : Windows K E W T U)

abbrev all := W.enlarge E.Word D.copies
abbrev Row (I : Type) (d : ℕ) := I → Fin (d+1)

def base (y : D.all.Inputs) (i : I) : E.Word := W.fresh D.copies y ⟨i,none⟩
def upper (y : D.all.Inputs) (i : I) (j : U i) : E.Word := W.fresh D.copies y ⟨i,some j⟩
def x (y : D.all.Inputs) (i : I) := D.signal (W.input D.copies y) i

def raw {d : ℕ} (y : D.all.Inputs) (k : Row I d) :=
  ∏ i, (privateVars i).routed (D.formal i) (Polynomial.C (D.x y i)) (Polynomial.C (D.denom i))
    (∑ j, E.raw K (D.upper y i j)) (E.raw K (D.base y i)) (k i).val

def poly {d : ℕ} (y : D.all.Inputs) (k : Row I d) :=
  ∏ i, (privateVars i).routed (D.formal i) (Lifted.coeffMap K A (D.x y i))
    (Lifted.coeffMap K A (D.denom i)) (∑ j, E.value (D.upper y i j)) (E.value (D.base y i)) (k i).val

def p (h : (ZMod M)ˣ) := W.onFresh D.copies (E.perm h)

private theorem eval_const (a : A) (x : 𝓞 K) :
    Polynomial.eval₂RingHom (Lifted.coeffMap K A) a (Polynomial.C x) = Lifted.coeffMap K A x := by
  rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]

theorem eval {d : ℕ} (y : D.all.Inputs) (k : Row I d) :
    MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) ζ) (D.raw y k) = D.poly y k := by
  simp only [raw,poly,map_prod,routed_map,map_sum,E.eval,eval_const]

theorem act {d : ℕ} (h : (ZMod M)ˣ) (y : D.all.Inputs) (k : Row I d) :
    MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) (Fourier.phase ζ h))
      (D.raw y k) = D.poly (D.all.change (D.p h) y) k := by
  simp only [raw,poly,map_prod,routed_map,map_sum,E.act,eval_const] <;> rfl

def action (d : ℕ) : LabelAction D.all K ζ M T (Row I d) (width I) where
  origin := W.together D.copies D.origin
  origin_zero := W.together_zero D.copies D.ho
  old := fun y => D.old (W.input D.copies y)
  G := D.raw
  p := D.p
  q := fun _ => Equiv.refl T
  old_eq := fun _ _ => rfl
  row_eq := fun h y k => (D.act h y k).trans (D.eval _ _).symm

theorem row (d : ℕ) (y : D.all.Inputs) (k : Row I d) :
    (D.action d).row ζ y k = D.poly y k := D.eval y k

theorem zero_row (d : ℕ) (y : D.all.Inputs) : (D.action d).row ζ y 0 = 1 := by
  rw [D.row]
  simp [poly,routed,Window.row]

theorem degree (d : ℕ) (y : D.all.Inputs) : Degree ((D.action d).row ζ y) d := by
  intro k j
  rw [D.row]
  exact product_degree D.formal (fun i => Lifted.coeffMap K A (D.x y i))
    (fun i => Lifted.coeffMap K A (D.denom i)) (fun i => ∑ l, E.value (D.upper y i l))
    (fun i => E.value (D.base y i)) k j

variable [Finite T] (d : ℕ) (S : (D.action d).Positions)

def test (S : (D.action d).Positions) : RecordedTest K ζ M where
  W := D.all
  T := T
  J := Row I d
  r := width I
  D := d
  B := D.action d
  S := S
  unit := 0
  unit_eq := D.zero_row d
  degree := D.degree d

private theorem integral_coeff (x : 𝓞 K) : IsIntegral ℤ (Lifted.coeffMap K A x) :=
  IsIntegral.map (IsScalarTower.toAlgHom ℤ K A) x.isIntegral_coe

theorem admissible (S : (D.action d).Positions) {w : Fin (width I) → ℝ}
    (hw : ∀ i : I, (privateVars i).Allowed w) : (D.test d S).admissible w := by
  change ∀ y : D.all.Inputs, ∀ k : Row I d, IntegralRow w ((D.action d).row ζ y k)
  intro y k
  rw [D.row]
  unfold poly
  exact IntegralRow.prod _ _ fun i => (privateVars i).routed_valid (hw i) _
    (integral_coeff _) (integral_coeff _) (IsIntegral.sum _ fun j _ => E.integral _)
    (E.integral _) _

end Windows
end FLT215

#print axioms FLT215.Windows.eval
#print axioms FLT215.Windows.act
#print axioms FLT215.Windows.zero_row
#print axioms FLT215.Windows.degree
#print axioms FLT215.Windows.test
#print axioms FLT215.Windows.admissible
