import PowerShear215
import Kernel215

/-! The integral shear from two rows of cutoff 2m to two rows of cutoff m.
Each entry is the product of a target factor and a floor factor. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Witness
open scoped Classical

variable {S E K R : Type} [AddCommGroup E] [Field K] [CommRing R] {m : ℕ}

abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Slot (E : Type) (n : ℕ) := Idx n × (E × Idx n)
abbrev Pair (X : Type) := X × X
abbrev MatrixSlot (E : Type) (m : ℕ) := Pair (Slot E (m+m)) × Pair (Slot E m)

def split (i j : Idx m) (t : Fin (j.val+1)) : Pair (Idx (m+m)) :=
  (⟨i.val + t.val, by omega⟩, ⟨j.val - t.val, by omega⟩)

def target (i j : Idx m) (r : Pair (Idx (m+m))) : ℕ :=
  ∑ t : Fin (j.val+1), if r = split i j t then j.val.choose t else 0

theorem sum_target (i j : Idx m) (f : Pair (Idx (m+m)) → K) :
    (∑ r, (target i j r : K) * f r) =
      ∑ t : Fin (j.val+1), (j.val.choose t : K) * f (split i j t) := by
  simp only [target, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (split i j t)]
  · simp
  · intro r hr
    simp [hr]

def layout (a b : S) (E : Type) (n : ℕ) : Layout S (Slot E n) :=
  (Layout.atom b (Idx n)).prod (Layout.atom a (E × Idx n))

def query (u η : K) (l : E → K) (n : ℕ) (a : E) (x : Slot E n) : K :=
  if x.2.1 = a then (row u η (l a) x.1).coeff x.2.2 else 0

def lower (d : E → E → K) (x : Pair (E × Idx (m+m))) (y : Pair (E × Idx m)) : K :=
  if (y.1.1,y.2.1) = (x.1.1,x.1.1+x.2.1) then
    floorEntry (d x.1.1 x.2.1) x.1.2 x.2.2 y.1.2 y.2.2 else 0

def kernel (d : E → E → K) (w : MatrixSlot E m) : K :=
  (target w.2.1.1 w.2.2.1 (w.1.1.1,w.1.2.1) : K) *
    lower d (w.1.1.2,w.1.2.2) (w.2.1.2,w.2.2.2)

theorem pure (a b : S) (d : E → E → K) (m : ℕ) :
    let M := layout a b E (m+m)
    let N := layout a b E m
    ((M.prod M).prod (N.prod N)).Pure (kernel (m := m) d) := by
  intro M N
  unfold kernel
  apply Layout.Pure.mul
  · apply Layout.At.pure (s := b)
    intro x y h
    dsimp only
    rw [h.1.1.1 rfl, h.1.2.1 rfl, h.2.1.1 rfl, h.2.2.1 rfl]
  · apply Layout.At.pure (s := a)
    intro x y h
    dsimp only
    rw [h.1.1.2 rfl, h.1.2.2 rfl, h.2.1.2 rfl, h.2.2.2 rfl]

theorem integral {v : AbsoluteValue K ℝ} (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1)
    (d : E → E → R) (w : MatrixSlot E m) :
    v (kernel (fun a b => φ (d a b)) w) ≤ 1 := by
  have hn (n : ℕ) : v (n : K) ≤ 1 := by simpa only [map_natCast] using hφ n
  unfold kernel lower
  rw [map_mul]
  refine (mul_le_of_le_one_left (v.nonneg _) (hn _)).trans ?_
  split
  · rw [floor_map]
    exact hφ _
  · simp

private theorem pair_sum {U V : Type} [Fintype U] [Fintype V] (f : Pair (U × V) → K) :
    (∑ x, f x) = ∑ r : Pair U, ∑ s : Pair V, f ((r.1,s.1),(r.2,s.2)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm U V U V) _ _ (fun _ => rfl)

theorem action [Fintype E] (u η : K) (l : E → K) (d : E → E → K)
    (hd : ∀ a b, l (a+b) = l a + l b + η * d a b) (a b : E) (y : Pair (Slot E m)) :
    query u η l m a y.1 * query u η l m (a+b) y.2 =
      ∑ x : Pair (Slot E (m+m)), (query u η l (m+m) a x.1 * query u η l (m+m) b x.2) *
        kernel d (x,y) := by
  rcases y with ⟨⟨i,c,p⟩,⟨j,e,q⟩⟩
  rw [pair_sum]
  let body (r : Pair (Idx (m+m))) (k : Pair (Idx (m+m))) :=
    (row u η (l a) r.1).coeff k.1 * (row u η (l b) r.2).coeff k.2 *
      floorEntry (d a b) k.1 k.2 p q
  have collapse (r : Pair (Idx (m+m))) :
      (∑ z : Pair (E × Idx (m+m)),
        (query u η l (m+m) a (r.1,z.1) * query u η l (m+m) b (r.2,z.2)) *
        kernel d (((r.1,z.1),(r.2,z.2)),((i,c,p),(j,e,q)))) =
      if (c,e) = (a,a+b) then (target i j r : K) * ∑ k, body r k else 0 := by
    rw [pair_sum, Fintype.sum_eq_single (a,b)]
    · by_cases h : (c,e) = (a,a+b)
      · simp only [query, kernel, lower, h, ite_true, Finset.mul_sum, body]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [query,kernel,lower,h]
    · intro z hz
      by_cases ha : z.1 = a
      · have hb : z.2 ≠ b := fun h => hz (Prod.ext ha h)
        simp [query,hb]
      · simp [query,ha]
  simp_rw [collapse]
  by_cases h : (c,e) = (a,a+b)
  · obtain ⟨hc,he⟩ := Prod.mk.inj h
    subst c e
    simp only [query, ite_true]
    rw [sum_target, coeff_action u η (l a) (l b) (l (a+b)) (d a b) (hd a b)
      (i := i.val) (j := j.val) (N := m+m+1) (by omega)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  · by_cases ha : c = a
    · have hb : e ≠ a+b := fun he => h (Prod.ext ha he)
      simp [query,hb,h]
    · simp [query,ha,h]

end FLT215.PowerShear

#print axioms FLT215.PowerShear.sum_target
#print axioms FLT215.PowerShear.pure
#print axioms FLT215.PowerShear.integral
#print axioms FLT215.PowerShear.action
