import Origin215

/-! The signal, upper noise and base noise of the polynomial window.
The formal upper-noise variable may have negative individual weight. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open MvPolynomial
open scoped Classical

variable {r : ℕ} {A : Type} [Field A] {w : Fin r → ℝ}

theorem cost_single (w : Fin r → ℝ) (i : Fin r) : cost w (Finsupp.single i 1) = w i := by
  simp [cost,Finsupp.single_apply]

theorem cost_add (w : Fin r → ℝ) (m n : Exp r) : cost w (m+n) = cost w m + cost w n := by
  simp only [cost,Finsupp.add_apply,Nat.cast_add,mul_add,Finset.sum_add_distrib]

theorem IntegralRow.mono {m : Exp r} {a : A} (h : IsIntegral ℤ a) (hc : 0 ≤ cost w m) :
    IntegralRow w (monomial m a) := by
  constructor
  · intro d
    rw [coeff_monomial]
    split
    · exact h
    · exact isIntegral_zero
  · intro d hd
    by_cases e : m = d
    · rwa [← e]
    · simp [e] at hd

theorem IntegralRow.single {a : A} (ha : IsIntegral ℤ a) (i : Fin r) (hi : 0 ≤ w i) :
    IntegralRow w (C a * X i) := by
  rw [C_mul_X_eq_monomial]
  exact IntegralRow.mono ha (by rwa [cost_single])

theorem IntegralRow.pair {a : A} (ha : IsIntegral ℤ a) (i j : Fin r) (h : 0 ≤ w i + w j) :
    IntegralRow w (C a * X i * X j) := by
  rw [C_mul_X_eq_monomial,show (X j : Poly A r) = monomial (Finsupp.single j 1) 1 from rfl,
    monomial_mul_monomial,mul_one]
  exact IntegralRow.mono ha (by rwa [cost_add,cost_single,cost_single])

structure Window (r : ℕ) where
  u : Fin r
  e : Fin r
  v : Fin r
  ue : u ≠ e
  uv : u ≠ v

namespace Window
variable (B : Window r)

def row {R : Type} [CommSemiring R] (x D top base : R) (n : ℕ) : MvPolynomial (Fin r) R :=
  (X B.u * (C x + X B.e * C D * C top + X B.v * C base)) ^ n

structure Allowed (w : Fin r → ℝ) : Prop where
  signal : 0 ≤ w B.u
  upper : 0 ≤ w B.u + w B.e
  lower : 0 ≤ w B.u + w B.v

theorem valid (hw : B.Allowed w) {x D top base : A} (hx : IsIntegral ℤ x)
    (hD : IsIntegral ℤ D) (ht : IsIntegral ℤ top) (hb : IsIntegral ℤ base) (n : ℕ) :
    IntegralRow w (B.row x D top base n) := by
  have h := ((IntegralRow.single hx B.u hw.signal).add
    (IntegralRow.pair (hD.mul ht) B.u B.e hw.upper)).add
    (IntegralRow.pair hb B.u B.v hw.lower)
  unfold row
  rw [show X B.u * (C x + X B.e * C D * C top + X B.v * C base) =
      C x * X B.u + C (D*top) * X B.u * X B.e + C base * X B.u * X B.v by rw [map_mul]; ring]
  exact h.pow n

theorem degree (x D top base : A) (n : ℕ) (j : Fin r) :
    (B.row x D top base n).degreeOf j ≤ n := by
  have h (i : Fin r) (hi : B.u ≠ i) (c : A) :
      (C c * X B.u * X i).degreeOf j ≤ 1 := by
    refine (degreeOf_mul_le j _ _).trans ((Nat.add_le_add_right
      (degreeOf_C_mul_le (X B.u) j c) _).trans ?_)
    rw [degreeOf_X,degreeOf_X]
    split_ifs <;> simp_all
  unfold row
  rw [show X B.u * (C x + X B.e * C D * C top + X B.v * C base) =
      C x * X B.u + C (D*top) * X B.u * X B.e + C base * X B.u * X B.v by rw [map_mul]; ring]
  have hu : (C x * X B.u).degreeOf j ≤ 1 := (degreeOf_C_mul_le _ _ _).trans (by
    rw [degreeOf_X]; split <;> simp)
  refine (degreeOf_pow_le j _ n).trans ?_
  apply le_trans (b := n * 1) _ (Nat.mul_one n).le
  exact Nat.mul_le_mul_left _ ((degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_add_le _ _ _).trans (max_le hu (h B.e B.ue _))) (h B.v B.uv _)))

theorem row_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x D top base : R) (n : ℕ) :
    MvPolynomial.map f (B.row x D top base n) = B.row (f x) (f D) (f top) (f base) n := by
  simp [row]

theorem norm (ρ : A →+* ℂ) (z : Fin r → ℂ) (x D top base : A) (n : ℕ)
    {S T : ℝ} (hx : ‖ρ x‖ ≤ S) (ht : ‖ρ top‖ ≤ T) (hb : ‖ρ base‖ ≤ 1)
    (h : ‖z B.u‖ * (S + ‖z B.e‖ * ‖ρ D‖ * T + ‖z B.v‖) ≤ 1) :
    ‖eval₂Hom ρ z (B.row x D top base n)‖ ≤ 1 := by
  simp only [row,map_pow,map_mul,map_add,eval₂Hom_X',eval₂Hom_C,norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx ?_)) ?_)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb

end Window
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.IntegralRow.pair
#print axioms FLT215.Tables.GridFinite.Window.valid
#print axioms FLT215.Tables.GridFinite.Window.degree
#print axioms FLT215.Tables.GridFinite.Window.row_map
#print axioms FLT215.Tables.GridFinite.Window.norm
