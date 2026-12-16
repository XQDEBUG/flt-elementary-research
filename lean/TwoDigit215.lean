import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.Tactic.Ring

/-! The short-row product on the actual length-two Witt ring. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.TwoDigit
open WittVector

variable {p : ℕ} [Fact p.Prime] {D : Type} [CommRing D] [CharP D p]

abbrev first : TruncatedWittVector p 2 D →+* TruncatedWittVector p 1 D :=
  TruncatedWittVector.truncate (by decide : 1 ≤ 2)

theorem shift_of_first_zero (x : WittVector p D) (h : x.coeff 0 = 0) :
    ∃ y : WittVector p D, x = verschiebung y := by
  refine ⟨WittVector.mk p (fun n => x.coeff (n+1)),?_⟩
  ext n
  cases n with
  | zero => rw [verschiebung_coeff_zero,h]
  | succ n => rw [verschiebung_coeff_succ, WittVector.coeff_mk]

theorem square_zero {x y : TruncatedWittVector p 2 D}
    (hx : first x = 0) (hy : first y = 0) : x*y = 0 := by
  obtain ⟨a,rfl⟩ := WittVector.truncate_surjective (p := p) 2 D x
  obtain ⟨b,rfl⟩ := WittVector.truncate_surjective (p := p) 2 D y
  simp only [first, TruncatedWittVector.truncate_wittVector_truncate] at hx hy
  have h0 (z : WittVector p D) (hz : WittVector.truncate 1 z = 0) : z.coeff 0 = 0 :=
    (WittVector.mem_ker_truncate 1 z).mp (RingHom.mem_ker.mpr hz) 0 (by decide)
  obtain ⟨u,rfl⟩ := shift_of_first_zero a (h0 a hx)
  obtain ⟨v,rfl⟩ := shift_of_first_zero b (h0 b hy)
  rw [← map_mul, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  intro i hi
  have h := WittVector.iterate_verschiebung_mul u v 1 1
  simp only [Function.iterate_one] at h
  rw [h]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

variable {R : Type} [CommRing R] (ι : R →+* TruncatedWittVector p 2 D)

theorem expansion {x y : R} {z t : TruncatedWittVector p 2 D}
    (hz : first z = first (ι x)) (ht : first t = first (ι y)) :
    z * t + (ι x - z) * t + z * (ι y - t) = ι (x * y) := by
  have he : (ι x - z) * (ι y - t) = 0 :=
    square_zero (by rw [map_sub,hz,sub_self]) (by rw [map_sub,ht,sub_self])
  rw [map_mul]
  calc
    _ = ι x * ι y - (ι x - z) * (ι y - t) := by ring
    _ = _ := by rw [he,sub_zero]

/-- Only the sum is descended to the old arguments. The witnesses may
depend on the entire enlarged assignment, including other records. -/
theorem pullback_sum {U V : Type} (q : V → U) (x y : U → R)
    (z t : V → TruncatedWittVector p 2 D)
    (hz : ∀ v, first (z v) = first (ι (x (q v))))
    (ht : ∀ v, first (t v) = first (ι (y (q v)))) :
    (fun v => z v * t v + (ι (x (q v)) - z v) * t v + z v * (ι (y (q v)) - t v)) =
      (fun u => ι (x u * y u)) ∘ q :=
  funext fun v => expansion ι (hz v) (ht v)

end FLT215.TwoDigit

#print axioms FLT215.TwoDigit.square_zero
#print axioms FLT215.TwoDigit.expansion
#print axioms FLT215.TwoDigit.pullback_sum
