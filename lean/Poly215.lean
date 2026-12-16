import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Degrees

namespace FLT215.Poly

open MvPolynomial

variable {σ τ K X Y : Type*} [CommSemiring K]

theorem exponent_eq_iff (m : σ →₀ ℕ) (n : τ →₀ ℕ) (d : (σ ⊕ τ) →₀ ℕ) :
    m.mapDomain Sum.inl + n.mapDomain Sum.inr = d ↔
      m = (Finsupp.sumFinsuppEquivProdFinsupp d).1 ∧
      n = (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  rw [← Finsupp.sumElim_eq_add]
  change Finsupp.sumFinsuppEquivProdFinsupp.symm (m, n) = d ↔ _
  rw [Equiv.symm_apply_eq, Prod.ext_iff]

theorem existsUnique_exponent (d : (σ ⊕ τ) →₀ ℕ) :
    ∃! p : (σ →₀ ℕ) × (τ →₀ ℕ), p.1.mapDomain Sum.inl + p.2.mapDomain Sum.inr = d := by
  refine ⟨Finsupp.sumFinsuppEquivProdFinsupp d, ?_, ?_⟩
  · exact (exponent_eq_iff _ _ d).mpr ⟨rfl, rfl⟩
  · intro p hp
    exact Prod.ext_iff.mpr ((exponent_eq_iff p.1 p.2 d).mp hp)

theorem coeff_rename_mul_at (P : MvPolynomial σ K) (Q : MvPolynomial τ K)
    (d : (σ ⊕ τ) →₀ ℕ) :
    (rename (Sum.inl : σ → σ ⊕ τ) P * rename Sum.inr Q).coeff d =
      P.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 *
      Q.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial u a =>
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    | monomial v b =>
      simp only [rename_monomial, monomial_mul_monomial, coeff_monomial,
        exponent_eq_iff, ite_zero_mul_ite_zero]

theorem coeff_rename_mul (P : MvPolynomial σ K) (Q : MvPolynomial τ K)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename (Sum.inl : σ → σ ⊕ τ) P * rename Sum.inr Q).coeff
      (m.mapDomain Sum.inl + n.mapDomain Sum.inr) = P.coeff m * Q.coeff n := by
  obtain ⟨hm, hn⟩ := (exponent_eq_iff m n _).mp rfl
  rw [coeff_rename_mul_at, ← hm, ← hn]

theorem coeff_tpow {k : ℕ} (P : X → MvPolynomial σ K) (Q : Y → MvPolynomial τ K)
    (x : Fin k → X) (y : Fin k → Y) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (∏ i : Fin k, rename (Sum.inl : σ → σ ⊕ τ) (P (x i)) * rename Sum.inr (Q (y i))).coeff
      (m.mapDomain Sum.inl + n.mapDomain Sum.inr) =
      (∏ i : Fin k, P (x i)).coeff m * (∏ i : Fin k, Q (y i)).coeff n := by
  rw [Finset.prod_mul_distrib]
  simpa only [map_prod] using coeff_rename_mul (∏ i : Fin k, P (x i)) (∏ i : Fin k, Q (y i)) m n

end FLT215.Poly

#print axioms FLT215.Poly.exponent_eq_iff
#print axioms FLT215.Poly.existsUnique_exponent
#print axioms FLT215.Poly.coeff_rename_mul_at
#print axioms FLT215.Poly.coeff_rename_mul
#print axioms FLT215.Poly.coeff_tpow
