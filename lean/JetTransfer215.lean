import RectangleComparison215
import PolynomialLift215

/-! A simultaneous polynomial operation at the target and substitution
at the floor. Every output rectangle is computed from a finite input
rectangle chosen before the old coefficient tensor. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open MvPolynomial
open scoped Classical

variable {I J Y V S R K : Type} [Fintype I] [Fintype J] [CommRing R] [Field K]

abbrev Cube (I : Type) (n : ℕ) := I → Idx n
def expOf {n : ℕ} (i : Cube I n) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

def powers {L : Type} [CommRing L] (x : I → L) (r : I →₀ ℕ) := ∏ i, x i ^ r i

theorem expand_cube {n : ℕ} {L : Type} [CommRing L] (φ : R →+* L) (x : I → L)
    (f : MvPolynomial I R) (h : ∀ i, f.degreeOf i ≤ n) :
    eval₂Hom φ x f = ∑ r : Cube I n, φ (f.coeff (expOf r)) * powers x (expOf r) := by
  have hi : Function.Injective (expOf (I := I) (n := n)) := by
    intro i j e
    exact funext fun l => Fin.ext (congrArg (fun m : I →₀ ℕ => m l) e)
  have hs : f.support ⊆ Finset.univ.image (expOf (I := I) (n := n)) := by
    intro m hm
    exact Finset.mem_image.mpr ⟨fun i => ⟨m i,Nat.lt_succ_of_le
      (degreeOf_le_iff.mp (h i) m hm)⟩,Finset.mem_univ _,Finsupp.ext fun _ => rfl⟩
  rw [coe_eval₂Hom,eval₂_eq',Finset.sum_subset hs (fun m _ hm => by
    rw [notMem_support_iff.mp hm,map_zero,zero_mul]),Finset.sum_image hi.injOn]
  rfl

def sub (φ : R →+* K) (z : I → MvPolynomial J R) :=
  eval₂Hom (C : K →+* MvPolynomial J K) (MvPolynomial.map φ ∘ z)

def change (φ : R →+* K) (F : J → MvPolynomial I R) (z : I → MvPolynomial J R)
    (B : I → MvPolynomial I K) (j : J) :=
  eval₂Hom (C.comp φ) (sub φ z ∘ B) (F j)

theorem expansion (φ : R →+* K) (F : J → MvPolynomial I R) (z : I → MvPolynomial J R)
    (B : I → MvPolynomial I K) (r t : J →₀ ℕ) (n : ℕ)
    (h₁ : ∀ i, (powers F r).degreeOf i ≤ n)
    (h₂ : ∀ k : Cube I n, ∀ i, (powers B (expOf k)).degreeOf i ≤ n) :
    (powers (change φ F z B) r).coeff t = ∑ p : Cube I n × Cube I n,
      (powers B (expOf p.1)).coeff (expOf p.2) *
        (φ ((powers F r).coeff (expOf p.1)) * φ ((powers z (expOf p.2)).coeff t)) := by
  have ht : powers (change φ F z B) r = eval₂Hom (C.comp φ) (sub φ z ∘ B) (powers F r) := by
    simp only [powers,change,map_prod,map_pow]
  have hs (k : Cube I n) : powers (sub φ z ∘ B) (expOf k) =
      ∑ l : Cube I n, C ((powers B (expOf k)).coeff (expOf l)) *
        MvPolynomial.map φ (powers z (expOf l)) := by
    have h : powers (sub φ z ∘ B) (expOf k) = sub φ z (powers B (expOf k)) := by
      simp only [powers,Function.comp_apply,map_prod,map_pow]
    rw [h,sub,expand_cube _ _ _ (h₂ k)]
    simp only [powers,Function.comp_apply,map_prod,map_pow]
  rw [ht,expand_cube _ _ _ h₁,coeff_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs,RingHom.comp_apply,coeff_C_mul,coeff_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_C_mul,coeff_map,mul_left_comm]

variable {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (P : Price W v) (a b : S) [Finite V] [Finite Y] (L : Layout S V) (T : V → Y → K)

def grid (I Y : Type) (n : ℕ) :=
  (Layout.atom b (Cube I n)).prod (Layout.atom a (Y × Cube I n))

def array (B : Y → I → MvPolynomial I K) (n : ℕ)
    (p : V × Cube I n × Y × Cube I n) :=
  T p.1 p.2.2.1 * (powers (B p.2.2.1) (expOf p.2.1)).coeff (expOf p.2.2.2)

def cost (B : Y → I → MvPolynomial I K) (n : ℕ) :=
  P.val (L.prod (grid a b I Y n)) (array T B n)

def linear (B : Y → I → MvPolynomial I K) := ∀ y i j, (B y i).degreeOf j ≤ if i = j then 1 else 0

theorem powers_degree (B : Y → I → MvPolynomial I K) (hl : linear B) (y : Y)
    {n : ℕ} (k : Cube I n) (i : I) : (powers (B y) (expOf k)).degreeOf i ≤ n := by
  apply (degreeOf_prod_le i _ _).trans
  refine (Finset.sum_le_sum fun j _ => (degreeOf_pow_le _ _ _).trans
    (Nat.mul_le_mul_left _ (hl y j i))).trans ?_
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact Nat.le_of_lt_succ (k i).isLt

private theorem finite_bound {X : Type} [Fintype X] (f : X → ℕ) : ∃ n, ∀ x, f x ≤ n :=
  ⟨Finset.univ.sup f,fun x => Finset.le_sup (f := f) (Finset.mem_univ x)⟩

theorem cutoff (F : J → MvPolynomial I R) (m : ℕ) :
    ∃ n : ℕ, ∀ j : Cube J m, ∀ i, (powers F (expOf j)).degreeOf i ≤ n := by
  let degree (p : Cube J m × I) := (powers F (expOf p.1)).degreeOf p.2
  obtain ⟨n,h⟩ := finite_bound degree
  exact ⟨n,fun j i => h (j,i)⟩

set_option maxHeartbeats 700000 in
theorem transfer (φ : R →+* K) (hφ : ∀ a, v (φ a) ≤ 1)
    (F : J → MvPolynomial I R) (z : Y → I → MvPolynomial J R)
    (B : Y → I → MvPolynomial I K) (hl : linear B) (m : ℕ) :
    ∃ n : ℕ, ∀ T : V → Y → K, cost P a b L T (fun y => change φ F (z y) (B y)) m ≤
      cost P a b L T B n := by
  obtain ⟨n,hn⟩ := cutoff F m
  refine ⟨n,?_⟩
  intro U
  let Z := (Layout.atom b (Cube I n)).prod (Layout.atom a (Cube I n))
  let f (x : (V × Cube J m × Y × Cube J m) × Cube I n × Cube I n) :=
    (x.1.1,x.2.1,x.1.2.2.1,x.2.2)
  let g (x : (V × Cube J m × Y × Cube J m) × Cube I n × Cube I n) :=
    φ ((powers F (expOf x.1.2.1)).coeff (expOf x.2.1)) *
      φ ((powers (z x.1.2.2.1) (expOf x.2.2)).coeff (expOf x.1.2.2.2))
  refine P.val_le_of_pull_contract Z f g ?_ ?_ ?_ ?_
  · intro s x y h
    exact ⟨h.1.1,h.2.1,fun e => Prod.ext (congrArg (fun p : Y × Cube J m => p.1)
      (h.1.2.2 e)) (h.2.2 e)⟩
  · unfold g
    apply Layout.Pure.mul
    · apply Layout.At.pure (s := b)
      intro x y h
      dsimp only
      rw [h.1.2.1 rfl,h.2.1 rfl]
    · apply Layout.At.pure (s := a)
      intro x y h
      dsimp only
      rw [h.1.2.2 rfl,h.2.2 rfl]
  · intro x
    unfold g
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hφ _)).trans (hφ _)
  · rintro ⟨x,r,y,t⟩
    simp only [array,f,g,expansion φ F (z y) (B y) (expOf r) (expOf t) n (hn r)
      (powers_degree B hl y),Finset.mul_sum,mul_assoc]

end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.expand_cube
#print axioms FLT215.PowerShear.Jet.expansion
#print axioms FLT215.PowerShear.Jet.powers_degree
#print axioms FLT215.PowerShear.Jet.cutoff
#print axioms FLT215.PowerShear.Jet.transfer
