import AuxiliaryDraw215
import LabelTable215

/-! Grid approximation for a prescribed cold price. For each ordered
pair of powers it suffices to approximate a maximizing column of the
first power, since every column of the second is dominated. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.GridFinite Filter Topology
open scoped Classical

namespace LabelTable
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
  {ζ : A} {M : ℕ} [NeZero M] {r D k : ℕ} [Finite X] (F : LabelTable K ζ M X r)
  {v w : AbsoluteValue A ℝ}

theorem max_loss (B : FlexPrice Plane v) (P : FlexPrice Plane w) (z : Fin r → ℝ)
    (e : F.Index D k) (he : F.term B z e = peak B (F.layout.pow k) (power F.poly k) (k*D) z) :
    score B F.layout F.poly D k z - score P F.layout F.poly D k z ≤
      (B.real (F.layout.pow k) (col (power F.poly k) e.val) -
        P.real (F.layout.pow k) (col (power F.poly k) e.val)) / k := by
  unfold score
  rw [← he,← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  exact (sub_le_sub_left (F.term_le P z e) _).trans_eq (by unfold term; ring)

end LabelTable

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  [Subsingleton (NumberField.InfinitePlace K)] (C : FixedPlaces H A)
  {M : ℕ} [NeZero M] {ζ : A} {X : Type} [Finite X] {r D : ℕ}
  (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
  (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)
  (F : LabelTable K ζ M X r) (hf : F.poly ≠ 0) (hd : Degree F.poly D)

include hi gap ρ hζ v hf hd in
theorem cold_grid (z : Fin r → ℝ) :
    GridLimit (fun k => score C.cold.toFlexPrice F.layout F.poly D k z)
      (gridError (Flat.width F.sites) r D)
      (polynomialPrice C.cold.toFlexPrice F.layout F.poly D z) := by
  let B := C.cold.toFlexPrice
  let b (k : ℕ) := score B F.layout F.poly D k z
  let err := gridError (Flat.width F.sites) r D
  have dir (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : b m - b n ≤ err m + err n := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨e,he⟩ := F.maximizing B z hf hd m
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    obtain ⟨t,ht,p,_,_,ha⟩ := C.auxiliary hi gap ρ hζ v (fun _ : Unit => F.orbit hζ e)
      (mul_pos hε hm') one_pos
    let R := (p (single v)).2
    let P := Temperature.price R.price ht
    let w (k : ℕ) := score P.toFlexPrice F.layout F.poly D k z
    have hest : b m - w m ≤ ε := by
      refine (F.max_loss B P.toFlexPrice z e he).trans ((div_le_iff₀ hm').mpr ?_)
      have h := (ha ()).2.le
      unfold loss at h
      rw [F.orbit_one] at h
      exact h
    have hub : w n ≤ b n := F.price_upper hζ C.fixed R ht hf hd n
    have hgrid := (polynomial_spec P (C.thermal_nontrivial p (single v) ht)
      F.sites_nonempty F.cover hf hd).2.2.1 z
    let c := polynomialPrice P.toFlexPrice F.layout F.poly D z
    have hm₀ : w m - c ≤ err m := (abs_le.mp (hgrid.bound m hm)).2
    have hn₀ : -(err n) ≤ w n - c := (abs_le.mp (hgrid.bound n hn)).1
    linarith only [hest,hub,hm₀,hn₀]
  obtain ⟨y,hy⟩ := grid_limit_of_pairs (b := b) (gridError_tendsto (Flat.width F.sites) r D)
    (fun m n hm hn => abs_le.mpr ⟨by linarith only [dir n m hn hm],dir m n hm hn⟩)
  have eq : polynomialPrice B F.layout F.poly D z = y := hy.tendsto.limUnder_eq
  exact eq.symm ▸ hy

include hi gap ρ hζ v hf hd in
theorem polynomial_dominance {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
    {t : ℝ} (ht : 0 < t) (z : Fin r → ℝ) :
    polynomialPrice (Temperature.price (p a).2.price ht).toFlexPrice F.layout F.poly D z ≤
      polynomialPrice C.cold.toFlexPrice F.layout F.poly D z := by
  have hl := (polynomial_spec (Temperature.price (p a).2.price ht) (C.thermal_nontrivial p a ht)
    F.sites_nonempty F.cover hf hd).2.2.1 z
  exact le_of_tendsto_of_tendsto' hl.tendsto (C.cold_grid hi gap ρ hζ v F hf hd z).tendsto
    (fun k => F.price_upper hζ C.fixed (p a).2 ht hf hd k)

end FixedPlaces
end FLT215

#print axioms FLT215.LabelTable.max_loss
#print axioms FLT215.FixedPlaces.cold_grid
#print axioms FLT215.FixedPlaces.polynomial_dominance
