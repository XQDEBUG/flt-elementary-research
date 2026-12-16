import WindowRow215

/-! The private variables of a window are shared by all its rows. An
integral window has no E dependence. Each degree is bounded by the row
limit of just one window, regardless of the size of the family. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Window
open MvPolynomial
open scoped Classical

variable {r : ℕ} {A : Type} [Field A] (B : Window r)

def routed {R : Type} [CommSemiring R] (formal : Bool) (x D top base : R) (k : ℕ) :
    MvPolynomial (Fin r) R :=
  if formal then B.row x D top base k else B.row (x+D*top) 0 0 base k

theorem integral_formula (x D top base : A) (k : ℕ) :
    B.routed false x D top base k = (X B.u * (C x + C D * C top + X B.v * C base)) ^ k := by
  simp [routed,row]

theorem routed_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a : Bool) (x D top base : R) (k : ℕ) :
    MvPolynomial.map f (B.routed a x D top base k) = B.routed a (f x) (f D) (f top) (f base) k := by
  cases a <;> simp [routed,row_map]

theorem routed_valid {w : Fin r → ℝ} (hw : B.Allowed w) (a : Bool) {x D top base : A}
    (hx : IsIntegral ℤ x) (hD : IsIntegral ℤ D) (ht : IsIntegral ℤ top) (hb : IsIntegral ℤ base)
    (k : ℕ) : IntegralRow w (B.routed a x D top base k) := by
  unfold routed
  split
  · exact B.valid hw hx hD ht hb k
  · exact B.valid hw (hx.add (hD.mul ht)) isIntegral_zero isIntegral_zero hb k

theorem routed_norm (ρ : A →+* ℂ) (z : Fin r → ℂ) (a : Bool) (x D top base : A) (k : ℕ)
    {S T : ℝ} (hx : ‖ρ x‖ ≤ S) (ht : ‖ρ top‖ ≤ T) (hb : ‖ρ base‖ ≤ 1)
    (h : ‖z B.u‖ * (S + (if a then ‖z B.e‖ else 1) * ‖ρ D‖ * T + ‖z B.v‖) ≤ 1) :
    ‖eval₂Hom ρ z (B.routed a x D top base k)‖ ≤ 1 := by
  cases a
  · have hx' : ‖ρ (x+D*top)‖ ≤ S + ‖ρ D‖ * T := by
      rw [map_add,map_mul]
      refine (norm_add_le _ _).trans (add_le_add hx ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    apply B.norm ρ z _ _ _ _ k hx' (le_refl _) hb
    simpa using h
  · exact B.norm ρ z x D top base k hx ht hb h

theorem degree_away (x D top base : A) (k : ℕ) {j : Fin r}
    (hu : j ≠ B.u) (he : j ≠ B.e) (hv : j ≠ B.v) :
    (B.row x D top base k).degreeOf j = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold row
  refine (degreeOf_pow_le _ _ _).trans ?_
  suffices hh : (X B.u * (C x + X B.e * C D * C top + X B.v * C base)).degreeOf j ≤ 0 by
    simpa using Nat.mul_le_mul_left k hh
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_X_of_ne hu,zero_add]
  apply (degreeOf_add_le _ _ _).trans
  refine max_le ((degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)) ?_
  · apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,add_zero]
    exact (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X_of_ne he])
  · exact (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X_of_ne hv])

variable {I : Type} [Fintype I]

abbrev width (I : Type) [Fintype I] := Fintype.card (I × Fin 3)

def index (i : I) (j : Fin 3) : Fin (width I) := Fintype.equivFin (I × Fin 3) (i,j)

theorem index_eq {i l : I} {j k : Fin 3} : index i j = index l k ↔ i = l ∧ j = k := by
  simp [index]

def privateVars (i : I) : Window (width I) where
  u := index i 0
  e := index i 1
  v := index i 2
  ue := by simp [index_eq]
  uv := by simp [index_eq]

theorem product_degree (a : I → Bool) (x D top base : I → A) {n : ℕ} (k : I → Fin (n+1))
    (j : Fin (width I)) :
    (∏ i, (privateVars i).routed (a i) (x i) (D i) (top i) (base i) (k i).val).degreeOf j ≤ n := by
  obtain ⟨⟨l,b⟩,rfl⟩ := (Fintype.equivFin (I × Fin 3)).surjective j
  apply (degreeOf_prod_le _ _ _).trans
  rw [Finset.sum_eq_single l]
  · unfold routed
    split <;> exact ((privateVars l).degree _ _ _ _ _ _).trans (Nat.le_of_lt_succ (k l).isLt)
  · intro i _ h
    have ne (c : Fin 3) : index l b ≠ index i c := fun e => h (index_eq.mp e).1.symm
    unfold routed
    split <;> exact (privateVars i).degree_away _ _ _ _ _ (ne 0) (ne 1) (ne 2)
  · simp

end FLT215.Tables.GridFinite.Window

#print axioms FLT215.Tables.GridFinite.Window.integral_formula
#print axioms FLT215.Tables.GridFinite.Window.routed_map
#print axioms FLT215.Tables.GridFinite.Window.routed_valid
#print axioms FLT215.Tables.GridFinite.Window.routed_norm
#print axioms FLT215.Tables.GridFinite.Window.degree_away
#print axioms FLT215.Tables.GridFinite.Window.product_degree
