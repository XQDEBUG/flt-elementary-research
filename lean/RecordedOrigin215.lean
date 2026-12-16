import RearWord215

/-! Construct the two origin maps from the separating indices. Fixed
records are arbitrary functions of the full input. They need not be
independent of the polynomial row or of one another. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.RearWord
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open GridFinite
open scoped Classical

variable (W : RearWord) {A J T : Type} [Field A] {r : ℕ}

abbrev Inputs := ∀ b, W.labels b

def read (o : ∀ b, W.copies b) (x : W.Space) : W.Inputs := fun b => x b (o b)

theorem read_local {o : ∀ b, W.copies b} (ho : ∀ b, W.position b (o b) = 0) :
    (W.layout 1).At 0 (W.read o) := by
  intro x y h
  exact funext fun b => h b (o b) (by simp only [one_smul,ho])

def attached (o : ∀ b, W.copies b) (old : W.Inputs → T) (G : W.Inputs → J → Poly A r)
    (x : W.Space × T × J) : Poly A r :=
  if x.2.1 = old (W.read o x.1) then G (W.read o x.1) x.2.2 else 0

def recorded (o : ∀ b, W.copies b) (old : W.Inputs → T) (G : W.Inputs → J → Poly A r)
    (x : W.Space × T × J) : Poly A r :=
  MvPolynomial.C (W.table A x.1) * W.attached o old G x

def recorded_origin (o : ∀ b, W.copies b) (ho : ∀ b, W.position b (o b) = 0)
    (old : W.Inputs → T) (G : W.Inputs → J → Poly A r) (j : J) (hj : ∀ y, G y j = 1) :
    Origin ((W.layout 1).prod (Layout.atom 0 (T × J))) (W.layout 1)
      (W.recorded o old G) (W.table A) where
  src := Prod.fst
  sectionMap := fun y => (y,old (W.read o y),j)
  forward := (W.layout 1).local_fst _
  backward := by
    intro a x y h
    refine ⟨h,?_⟩
    intro ha
    subst a
    exact congrArg (fun z => (old z,j)) (W.read_local ho x y h)
  row := W.attached o old G
  at_zero := by
    intro x y h
    unfold attached
    rw [W.read_local ho _ _ h.1,h.2 rfl]
  factor := fun _ => rfl
  recover := fun y => by simp [recorded,attached,hj]

theorem attached_integral (o : ∀ b, W.copies b) (old : W.Inputs → T)
    (G : W.Inputs → J → Poly A r) {w : Fin r → ℝ} (hg : ∀ y j, IntegralRow w (G y j))
    (x : W.Space × T × J) : IntegralRow w (W.attached o old G x) := by
  unfold attached
  split
  · exact hg _ _
  · exact ⟨fun m => by simpa using (isIntegral_zero : IsIntegral ℤ (0 : A)),
      fun m h => False.elim (h (by simp))⟩

theorem recorded_ne (o : ∀ b, W.copies b) (old : W.Inputs → T)
    (G : W.Inputs → J → Poly A r) (j : J) (hj : ∀ y, G y j = 1) :
    W.recorded o old G ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (W.nonzero A)
  intro h
  have he := congrFun h (x,old (W.read o x),j)
  simp only [recorded,attached,ite_true,hj,mul_one,Pi.zero_apply] at he
  exact hx (MvPolynomial.C_injective (Fin r) A (he.trans (map_zero MvPolynomial.C).symm))

end FLT215.Tables.RearWord

#print axioms FLT215.Tables.RearWord.read_local
#print axioms FLT215.Tables.RearWord.recorded_origin
#print axioms FLT215.Tables.RearWord.attached_integral
#print axioms FLT215.Tables.RearWord.recorded_ne
