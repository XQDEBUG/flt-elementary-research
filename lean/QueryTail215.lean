import QueryBounds215

/-! Restore a finite corrected power column by a local map. The retained
table may have arbitrary dependence on the floor label. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
open Polynomial

variable {V E S K R : Type} [Field K] [CommRing R] {k m : ℕ}

def remainder (k : ℕ) (i : Idx m) : Idx k := ⟨i.val % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩
def quotient (k : ℕ) (i : Idx m) : Idx m := ⟨i.val / (k+1), (Nat.div_le_self ..).trans_lt i.isLt⟩

def floorStep (η e : R) (k q t j : ℕ) : R :=
  (X ^ t * row 1 η e ((k+1)*q)).coeff j

theorem row_restore (φ : R →+* K) (u : K) (η e : R) (k : ℕ) (i : Idx m) (j : ℕ) :
    (row u (φ η) (φ e) i.val).coeff j =
      ∑ t : Idx k, (row u (φ η) (φ e) (remainder k i).val).coeff t.val *
        (u ^ (k+1)) ^ (quotient k i).val * φ (floorStep η e k (quotient k i).val t.val j) := by
  let r := (remainder k i).val
  let q := (quotient k i).val
  have he : i.val = r + (k+1)*q := (Nat.mod_add_div i.val (k+1)).symm
  have hrow : row u (φ η) (φ e) i.val = row u (φ η) (φ e) r *
      (C ((u ^ (k+1)) ^ q) * (row 1 η e ((k+1)*q)).map φ) := by
    rw [he, ← pow_mul u]
    unfold row
    rw [pow_add, mul_pow (C u) _ ((k+1)*q), ← map_pow]
    simp only [map_one, one_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X]
  have hd := (row_degree u (φ η) (φ e) r).trans_lt (remainder k i).isLt
  conv_lhs => rw [hrow, as_sum_range_C_mul_X_pow' _ hd]
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, coeff_C_mul]
  unfold floorStep
  rw [← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]

def column (T : V → E → K) (u η : K) (l : E → K) (n : ℕ) (z : V × Slot E n) : K :=
  T z.1 z.2.2.1 * (row u η (l z.2.2.1) z.2.1.val).coeff z.2.2.2.val

def diagonal (u : K) (k m : ℕ) (z : Slot Unit m) : K :=
  if z.2.2 = z.1 then (u ^ (k+1)) ^ z.1.val else 0

abbrev RestoreArgs (V E : Type) (k m : ℕ) := (V × Slot E m) × (Idx k × Idx m)

def address (x : RestoreArgs V E k m) : (V × Slot E k) × Slot Unit m :=
  ((x.1.1, remainder k x.1.2.1, x.1.2.2.1, x.2.1), (quotient k x.1.2.1, (), x.2.2))

def matrix (φ : R →+* K) (η : R) (l : E → R) (x : RestoreArgs V E k m) : K :=
  φ (floorStep η (l x.1.2.2.1) k x.2.2.val x.2.1.val x.1.2.2.2.val)

theorem restore (T : V → E → K) (φ : R →+* K) (u : K) (η : R) (l : E → R)
    (k : ℕ) (y : V × Slot E m) :
    column T u (φ η) (φ ∘ l) m y = ∑ z : Idx k × Idx m,
      tmul (column T u (φ η) (φ ∘ l) k) (diagonal u k m) (address (y,z)) *
        matrix φ η l (y,z) := by
  rcases y with ⟨w,i,e,j⟩
  rw [Fintype.sum_prod_type]
  simp only [address, matrix, tmul_apply, diagonal, column, Function.comp_apply]
  rw [row_restore φ u η (l e) k i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (quotient k i)]
  · rw [ite_eq_left rfl]
    ring
  · intro q hq
    simp [hq]

variable {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (P : Price W v) (a b : S) (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1)
  {u : K} (hu : 0 < v u) (hs : v u < 1)

include hφ hu hs in
theorem diagonal_price (k m : ℕ) :
    P.val (layout a b Unit m) (diagonal u k m) ≤ ↑(geometric (W {a,b}) (v u ^ (k+1))) := by
  have he : diagonal u k m = query (u ^ (k+1)) (φ 1) (φ ∘ (fun _ : Unit => (0 : R))) m () := by
    funext z
    simp only [diagonal,query,Subsingleton.elim z.2.1 (),ite_true,Function.comp_apply,
      row, map_zero,map_one,one_mul,zero_add,mul_pow,← map_pow,coeff_C_mul_X_pow,Fin.val_inj]
  have hp : 0 < v (u ^ (k+1)) := by rw [map_pow]; exact pow_pos hu _
  have ht : v (u ^ (k+1)) < 1 := by rw [map_pow]; exact pow_lt_one₀ hu.le hs (Nat.succ_ne_zero k)
  rw [he, ← map_pow]
  exact query_bound P a b φ hφ hp ht 1 (fun _ : Unit => 0) () m

variable [Finite V] [Finite E] (L : Layout S V) (T : V → E → K) (η : R) (l : E → R)

include hφ hu hs in
theorem retained_tail (k m : ℕ) :
    P.val (L.prod (layout a b E m)) (column T u (φ η) (φ ∘ l) m) ≤
      P.val (L.prod (layout a b E k)) (column T u (φ η) (φ ∘ l) k) +
        ↑(geometric (W {a,b}) (v u ^ (k+1))) := by
  refine le_trans ?_ (add_le_add (le_refl _) (diagonal_price P a b φ hφ hu hs k m))
  rw [← P.val_tmul]
  refine P.val_le_of_pull_contract (Layout.atom a (Idx k × Idx m)) address (matrix φ η l)
    ?_ ?_ (fun _ => hφ _) (restore T φ u η l k)
  · intro s x y h
    refine ⟨⟨h.1.1,fun e => congrArg (remainder k) (h.1.2.1 e),fun e => ?_⟩,
      fun e => congrArg (quotient k) (h.1.2.1 e),fun e => ?_⟩
    · dsimp only [address]
      rw [h.1.2.2 e, h.2 e]
    · dsimp only [address]
      rw [h.2 e]
  · apply Layout.At.pure (s := a)
    intro x y h
    unfold matrix
    rw [h.1.2.2 rfl, h.2 rfl]

end FLT215.PowerShear

#print axioms FLT215.PowerShear.row_restore
#print axioms FLT215.PowerShear.restore
#print axioms FLT215.PowerShear.diagonal_price
#print axioms FLT215.PowerShear.retained_tail
