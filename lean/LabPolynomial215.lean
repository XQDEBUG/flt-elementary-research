import PrecisionBridge215
import ResidueBatch215

/-! Polynomial output on the lab ring. In particular the output section
is chosen by the lab independently of the coefficient representatives. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {K I Y : Type} [Field K] [CharZero K] {p : Nat.Primes}
  (N : LocalModel K p) (k : LocalModel.ι K)

theorem lift_equiv (x : N.R k) :
    (Lab.sectionData N k).lift (Lab.equiv N k x) = Lab.rep N k x :=
  Subtype.ext (Lab.same_lift N k x)

theorem lift_eval (x : I → N.R k) (f : MvPolynomial I (N.R k)) :
    (Lab.sectionData N k).lift (eval (Lab.equiv N k ∘ x)
      (MvPolynomial.map (Lab.equiv N k).toRingHom f)) = Lab.rep N k (eval x f) := by
  rw [← lift_equiv,eval_map]
  exact congrArg (Lab.sectionData N k).lift (eval₂_comp (Lab.equiv N k).toRingHom x f).symm

namespace Queries
variable (D : Queries N.ultra Y) (u : K) (hu : 0 < N.av u) (hs : N.av u < 1)

def inRing (y : Y) (j : D.I) := N.red k (D.signal y j).val

def labOutput (f : MvPolynomial D.I (N.R k)) : Request N.ultra Y :=
  ⟨u,hu,hs,fun y => Lab.rep N k (eval (D.inRing N k y) f)⟩

def energyFits (f : MvPolynomial D.I (N.R k)) := ∀ m ∈ f.support,
    (∑ j, (m j : ℝ) * (-Real.log (N.av (D.u j)))) ≤ -Real.log (N.av u)

theorem supply_labOutput (inside : ∀ y j, (D.signal y j).val ∈ N.S k)
    (f : MvPolynomial D.I (N.R k)) (hf : D.energyFits N k u f) :
    D.Supplies (Lab.level N k) (D.labOutput N k u hu hs f) := by
  let F := Lab.sectionData N k
  let g := MvPolynomial.map (Lab.equiv N k).toRingHom f
  let s := fun j => -Real.log (N.av (D.u j))
  have hfit : Fits F s (-Real.log (N.av u)) g := by
    intro m hm
    exact hf m (MvPolynomial.support_map_subset (Lab.equiv N k).toRingHom f hm)
  have hw := weighted_representatives F D.u s u (-Real.log (N.av u))
    (fun j => by simp only [s,neg_neg]; exact (Real.exp_log (D.col j).pos).symm)
    (by rw [neg_neg,Real.exp_log hu]) g hfit
  refine ⟨representatives F g,hw,fun y => ?_⟩
  let z := Lab.equiv N k ∘ D.inRing N k y
  have he : reduce (Lab.level N k) ∘ (F.lift ∘ z) = reduce (Lab.level N k) ∘ D.signal y := by
    funext j
    exact (F.right (z j)).trans (Lab.same_label N k (inside y j))
  have h := representatives_eval F g z
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq] at h ⊢
  change reduce (Lab.level N k) (F.lift (eval z g)) =
    reduce (Lab.level N k) (eval (F.lift ∘ z) (representatives F g)) at h
  change reduce (Lab.level N k) (Lab.rep N k (eval (D.inRing N k y) f)) =
    reduce (Lab.level N k) (eval (D.signal y) (representatives F g))
  rw [← lift_eval]
  rw [eval₂_comp,he] at h
  rw [eval₂_comp]
  exact h

end Queries
end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.lift_equiv
#print axioms FLT215.PowerShear.Jet.lift_eval
#print axioms FLT215.PowerShear.Jet.Queries.supply_labOutput
