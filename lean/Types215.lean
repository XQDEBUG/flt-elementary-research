import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-! Decompose a power of a pure tensor into polynomially many scalar
multiples of pure zero-one masks. The histograms are per site. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Types
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S X A K : Type} [Fintype S] [Nonempty S] [Finite X] [Field A] [Field K]
  (L : Layout S X) {n : ℕ}

def counts (x : Fin n → X) (i : S × X) : Fin (n+1) :=
  wordType (fun j => (L.coord i.1 (x j)).out) i.2

omit [Finite X] in
theorem same_value {T : X → A} (h : L.Pure T) {x y : Fin n → X}
    (he : counts L x = counts L y) : tpow T n x = tpow T n y := by
  obtain ⟨f,hf,hT⟩ := h.factor_all
  simp only [tpow_apply, hT]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun j i => f i (y j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have eq : wordType (fun j => (L.coord i (x j)).out) =
      wordType (fun j => (L.coord i (y j)).out) := funext (fun a => congrFun he (i,a))
  obtain ⟨e,he'⟩ := perm_of_wordType_eq eq
  refine Fintype.prod_equiv e _ _ fun j => hf i _ _ ((L.coord_eq_iff i ..).mp ?_)
  exact (L.coord_out i _).symm.trans ((congrArg (L.coord i) (he' j).symm).trans
    (L.coord_out i _))

def mask (a : S × X → Fin (n+1)) (x : Fin n → X) : K :=
  if counts L x = a then 1 else 0

theorem pure_mask (a : S × X → Fin (n+1)) : (L.pow n).Pure (mask (K := K) L a) := by
  let u (i : S) (x : Fin n → X) : K := if ∀ z, counts L x (i,z) = a (i,z) then 1 else 0
  have localMask (i : S) : (L.pow n).At i (u i) := by
    intro x y h
    have eq : (fun j => (L.coord i (x j)).out) = (fun j => (L.coord i (y j)).out) := by
      funext j
      rw [(L.coord_eq_iff i ..).mpr (h j)]
    by_cases hy : ∀ z, counts L y (i,z) = a (i,z)
    · have hx : ∀ z, counts L x (i,z) = a (i,z) := by
        intro z
        rw [counts, eq]
        exact hy z
      unfold u
      rw [ite_eq_left hx, ite_eq_left hy]
    · have hx : ¬ ∀ z, counts L x (i,z) = a (i,z) := by
        intro h'
        apply hy
        intro z
        rw [counts, ← eq]
        exact h' z
      unfold u
      rw [ite_eq_right hx, ite_eq_right hy]
  refine (Layout.pure_prod (s := Finset.univ) (T := u) (fun i _ => (localMask i).pure)).congr ?_
  intro x
  have eq : (∀ i, ∀ z, counts L x (i,z) = a (i,z)) ↔ counts L x = a :=
    ⟨fun h => funext fun p => h p.1 p.2,fun h i z => congrFun h (i,z)⟩
  simp only [u, Finset.prod_boole, Finset.mem_univ, forall_true_left, eq, mask]

def value (T : X → A) (a : S × X → Fin (n+1)) : A :=
  if h : ∃ x, counts L x = a then tpow T n h.choose else 0

omit [Finite X] in
theorem decomposition [Fintype X] [Algebra K A] {T : X → A} (h : L.Pure T) (n : ℕ) :
    tpow T n = ∑ a : S × X → Fin (n+1),
      value L T a • (algebraMap K A ∘ mask L a) := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (counts L x)]
  · have hx : ∃ y, counts L y = counts L x := ⟨x,rfl⟩
    rw [Pi.smul_apply, Function.comp_apply, mask, ite_eq_left rfl, map_one,
      smul_eq_mul, mul_one, value, dite_eq_left hx]
    exact same_value L h hx.choose_spec.symm
  · intro a _ ha
    simp [mask, Ne.symm ha]
  · simp

omit [Fintype S] [Nonempty S] [Finite X] in
theorem bounded_value (T : X → A) (v : A →*₀ ℝ) (hv : ∀ c, 0 ≤ v c)
    (ht : ∀ x, v (T x) ≤ 1) (a : S × X → Fin (n+1)) : v (value L T a) ≤ 1 := by
  unfold value
  split
  · rw [tpow_apply, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => hv _) (fun _ _ => ht _)
  · simp

theorem remove_count (I : Type) [Finite I] {x : ℝ}
    (h : ∀ n : ℕ, x ^ n ≤ (Nat.card (I → Fin (n+1)) : ℝ)) : x ≤ 1 := by
  letI := Fintype.ofFinite I
  apply Flat.Profile.le_of_slow I zero_le_one zero_le_one
  intro n
  rw [one_pow, one_mul, one_mul, rpow_bits, ← Nat.card_eq_fintype_card]
  exact h n

end FLT215.Types

#print axioms FLT215.Types.same_value
#print axioms FLT215.Types.pure_mask
#print axioms FLT215.Types.decomposition
#print axioms FLT215.Types.bounded_value
#print axioms FLT215.Types.remove_count
