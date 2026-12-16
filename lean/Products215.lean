import Poly215
import Tables215

/-! Coefficient tables of two independent polynomial requests. The two
alphabets are disjoint, but coefficients use the very same field and price.
The statement uses the regrouped sites of the two tensor powers. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open MvPolynomial

variable {A σ τ X Y : Type} [Field A]

def column (P : X → MvPolynomial σ A) (d : σ →₀ ℕ) : X → A :=
  fun x => (P x).coeff d

def separated (P : X → MvPolynomial σ A) (Q : Y → MvPolynomial τ A) :
    X × Y → MvPolynomial (σ ⊕ τ) A :=
  fun z => rename Sum.inl (P z.1) * rename Sum.inr (Q z.2)

def pairWeight (w : (σ →₀ ℕ) → ℝ) (u : (τ →₀ ℕ) → ℝ) (d : σ ⊕ τ →₀ ℕ) : ℝ :=
  w (Finsupp.sumFinsuppEquivProdFinsupp d).1 + u (Finsupp.sumFinsuppEquivProdFinsupp d).2

theorem column_split (P : X → MvPolynomial σ A) (Q : Y → MvPolynomial τ A)
    (d : σ ⊕ τ →₀ ℕ) : column (separated P Q) d =
      tmul (column P (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (column Q (Finsupp.sumFinsuppEquivProdFinsupp d).2) := by
  funext z
  exact Poly.coeff_rename_mul_at (P z.1) (Q z.2) d

theorem separate_power (P : X → MvPolynomial σ A) (Q : Y → MvPolynomial τ A)
    (k : ℕ) (x : Fin k → X) (y : Fin k → Y) :
    (∏ i, separated P Q (x i,y i)) =
      separated (fun a : Fin k → X => ∏ i, P (a i))
        (fun b : Fin k → Y => ∏ i, Q (b i)) (x,y) := by
  simp only [separated, Finset.prod_mul_distrib, map_prod]

/-- All nonzero columns, with their own charges. Repetitions do not
affect either direction or the resulting maximum. -/
def Coeffs.Represents (C : Coeffs A) (P : C.site → MvPolynomial σ A)
    (w : (σ →₀ ℕ) → ℝ) : Prop :=
  (∀ a, ∃ d, C.table a = column P d ∧ C.charge a = w d) ∧
  ∀ d, column P d ≠ 0 → ∃ a, C.table a = column P d ∧ C.charge a = w d

variable {C D : Coeffs A} {P : C.site → MvPolynomial σ A} {Q : D.site → MvPolynomial τ A}
  {w : (σ →₀ ℕ) → ℝ} {u : (τ →₀ ℕ) → ℝ}

theorem Coeffs.Represents.prod (p : C.Represents P w) (q : D.Represents Q u) :
    (C.prod D).Represents (separated P Q) (pairWeight w u) := by
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨m,hm,hw⟩ := p.1 i
    obtain ⟨n,hn,hu⟩ := q.1 j
    let d := Finsupp.sumFinsuppEquivProdFinsupp.symm (m,n)
    refine ⟨d, ?_, ?_⟩
    · change tmul (C.table i) (D.table j) = column (separated P Q) d
      rw [hm,hn,column_split P Q d]
      simp only [d,Equiv.apply_symm_apply]
    · change C.charge i + D.charge j = pairWeight w u d
      simp only [d,pairWeight,Equiv.apply_symm_apply,hw,hu]
  · intro d hd
    have hd' : column (separated P Q) d ≠ 0 := hd
    rw [column_split P Q d] at hd'
    let m := (Finsupp.sumFinsuppEquivProdFinsupp d).1
    let n := (Finsupp.sumFinsuppEquivProdFinsupp d).2
    have hm : column P m ≠ 0 := by
      intro h
      apply hd'
      change tmul (column P m) (column Q n) = 0
      funext z
      simp [h, tmul_apply]
    have hn : column Q n ≠ 0 := by
      intro h
      apply hd'
      change tmul (column P m) (column Q n) = 0
      funext z
      simp [h, tmul_apply]
    obtain ⟨i,hi,hw⟩ := p.2 m hm
    obtain ⟨j,hj,hu⟩ := q.2 n hn
    refine ⟨(i,j),?_,?_⟩
    · change tmul (C.table i) (D.table j) = column (separated P Q) d
      exact (congrArg₂ tmul hi hj).trans (column_split P Q d).symm
    · exact congrArg₂ (· + ·) hw hu

theorem separated_score {v : AbsoluteValue A ℝ} (R : FlexPrice Plane v) (k : ℕ)
    (p : C.Represents P w) (q : D.Represents Q u) :
    (C.prod D).Represents (separated P Q) (pairWeight w u) ∧
    (C.prod D).score R k = C.score R k + D.score R k :=
  ⟨p.prod q, score_prod C D R k⟩

end FLT215.Tables

#print axioms FLT215.Tables.column_split
#print axioms FLT215.Tables.separate_power
#print axioms FLT215.Tables.Coeffs.Represents.prod
#print axioms FLT215.Tables.separated_score
