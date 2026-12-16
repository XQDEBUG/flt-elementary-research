import Lifted215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-! Quantitative descent for complete label orbits. The projection
index is chosen before any of the thermal prices. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Fourier
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical NumberField

variable {K A X : Type} [Field K] [Field A] [Algebra K A] [NumberField K]
  {M : ℕ} [NeZero M] {ζ : A}

structure Orbit (K : Type) [Field K] [NumberField K] [Algebra K A] (ζ : A) (M : ℕ)
    [NeZero M] (X : Type) where
  layout : Layout Plane X
  sites : Finset Plane
  nonempty : sites.Nonempty
  cover : layout.supp ⊆ sites
  table : (ZMod M)ˣ → X → A
  nz : table 1 ≠ 0
  expansion : X → Polynomial (𝓞 K)
  eval : ∀ h x, table h x = (expansion x).eval₂ (Lifted.coeffMap K A) (phase ζ h)
  perm : ∀ h, ∃ e : Equiv.Perm X, layout.Local layout e ∧ ∀ x, table h x = table 1 (e x)

namespace Orbit
variable [Finite X] (U : Orbit K ζ M X) (hζ : IsPrimitiveRoot ζ M)

def fee : ℝ := Flat.width U.sites * Real.log M

def magnitude (ρ : A →+* ℂ) : ℝ := Real.sqrt (∑ᶠ x, ‖ρ (U.table 1 x)‖ ^ 2)

include hζ in
theorem upper {H : ColdPrice K} {Q : ColdPrice A} (hq : ExtendsCold H Q)
    {v : FinPlace K} {D : H.Sample (RingHom.id K) 1 v} {w : AbsoluteValue A ℝ}
    (P : Lifted D w) {t : ℝ} (ht : 0 < t) :
    (Temperature.price P.price ht).real U.layout (U.table 1) ≤ Q.real U.layout (U.table 1) := by
  apply projected_dominance hζ U.table U.layout _ U.nonempty U.cover _ U.nz U.perm
  exact fun N j => P.integral_upper hq ht _ _
    (tensorProjection_mem hζ _ U.table U.expansion U.eval N j)

include hζ in
theorem select (Q : ColdPrice A) (N : ℕ) :
    ∃ T : (Fin N → X) → K, T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧
      (∃ j : Fin M, algebraMap K A ∘ T = tensorProjection ζ U.table N j) ∧
      ∀ {w : AbsoluteValue A ℝ} (P : PlanePrice w),
        N * (Q.real U.layout (U.table 1) - P.real U.layout (U.table 1)) ≤
          Q.real (U.layout.pow N) (algebraMap K A ∘ T) -
            P.real (U.layout.pow N) (algebraMap K A ∘ T) + 2 * U.fee := by
  obtain ⟨j,hj,hc⟩ := projection_lower hζ U.table U.layout Q.toPrice U.nonempty U.cover U.nz N
  have : NeZero (M : A) := hζ.neZero'
  rw [trivAV_eq_one (NeZero.ne (M : A)), Real.log_one, add_zero] at hc
  obtain ⟨T,hi,hT⟩ := Lifted.descend
    (tensorProjection_mem hζ (Lifted.coeffMap K A) U.table U.expansion U.eval N j)
  have hn : T ≠ 0 := by
    intro h
    apply hj
    rw [← hT, h]
    ext x
    simp
  refine ⟨T,hn,hi,⟨j,hT⟩,?_⟩
  intro w P
  have hp := projection_upper hζ U.table U.layout P U.nonempty U.cover U.nz U.perm N j
  rw [P.val_eq_real _ hj, WithBot.coe_le_coe] at hp
  rw [hT]
  unfold fee
  linarith only [hp,hc]

include hζ in
theorem arch_bound [Subsingleton (NumberField.InfinitePlace K)] (ρ : A →+* ℂ)
    {N : ℕ} {T : (Fin N → X) → K} (hn : T ≠ 0)
    (proj : ∃ j : Fin M, algebraMap K A ∘ T = tensorProjection ζ U.table N j) :
    Price.arch T ≤ Real.log M + N * Real.log (U.magnitude ρ) := by
  let := Fintype.ofFinite X
  let σ := ρ.comp (algebraMap K A)
  let u : NumberField.InfinitePlace K := .mk σ
  have eq : Price.arch T = Real.log (Price.archEu u T) := by
    unfold Price.arch
    calc
      _ = ∑ v : NumberField.InfinitePlace K, (Place.inf v).weight * Real.log (Price.archEu u T) :=
        Finset.sum_congr rfl fun v _ => by rw [Subsingleton.elim v u]
      _ = _ := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]
  obtain ⟨j,hj⟩ := proj
  choose e _ he using U.perm
  let B := fun h x => ρ (U.table h x)
  have hB (h x) : B h x = B 1 (e h x) := congrArg ρ (he h x)
  have eT (x : Fin N → X) : σ (T x) = tensorProjection (ρ ζ) B N j x := by
    change ρ ((algebraMap K A ∘ T) x) = _
    rw [hj]
    simp only [tensorProjection_eq, map_sum, map_pow, map_mul, map_prod, B]
  have bound : Price.archEu u T ≤ M * (U.magnitude ρ) ^ N := by
    unfold Price.archEu magnitude
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    change Real.sqrt (∑ x, ‖σ (T x)‖ ^ 2) ≤ _
    simp only [eT]
    exact tensorProjection_l2_le (hζ.map_of_injective ρ.injective) B e hB N j
  have pos := Price.archEu_pos u hn
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hp := pos.trans_le bound
  rw [eq]
  refine (Real.log_le_log pos bound).trans_eq ?_
  rw [Real.log_mul hm.ne' (pos_of_mul_pos_right hp hm.le).ne', Real.log_pow]

end Orbit
end FLT215.Fourier

#print axioms FLT215.Fourier.Orbit.upper
#print axioms FLT215.Fourier.Orbit.select
#print axioms FLT215.Fourier.Orbit.arch_bound
