import WindowPassage215

/-! Use the prime below the place to choose one precision for a finite
list. Its exponent may depend on the draw and the temperature. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear Filter Topology
open scoped Classical NumberField

theorem PowerShear.geometric_mono {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y < 1) : geometric d x ≤ geometric d y := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [geometric]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) (inv_pos.mpr hd).le
  have h₂ := Real.exp_le_exp.mpr h₁
  have h₃ := Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (inv_pos.mpr hd) (Real.log_neg (hx.trans_le hxy) hy))
  have h₄ := sub_pos.mpr (h₂.trans_lt h₃)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (inv_pos.mpr h₄)
    (inv_anti₀ (sub_pos.mpr h₃) (sub_le_sub le_rfl h₂))) hd.le

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
  {t : ℝ} (ht : 0 < t) {r : ℕ} (w : Fin r → ℝ)
  {M : ℕ} [NeZero M] {ζ : A} {E : Letters ζ M} {ρ : A →+* ℂ}
  {d : ℕ} {J : Type} [Fintype J] (R : J → Occurrence K E ρ d)

def precision (n : ℕ) : integers (C.arena p a ht w).price.ultra :=
  (⟨a.val.resPrime.val,(C.arena_prime p a ht w).le⟩ : integers (C.arena p a ht w).price.ultra) ^ (n+1)

theorem prime_pos : 0 < (C.arena p a ht w).av a.val.resPrime.val := by
  let _ : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let _ : CharZero (RatField A r) := charZero_of_injective_ringHom (constants A r).injective
  exact (C.arena p a ht w).av.pos (Nat.cast_ne_zero.mpr a.val.resPrime.property.ne_zero)

theorem precision_abs (n : ℕ) : (C.arena p a ht w).av (C.precision p a ht w n).val =
    (C.arena p a ht w).av a.val.resPrime.val ^ (n+1) := by
  change (C.arena p a ht w).av ((a.val.resPrime.val : RatField A r) ^ (n+1)) = _
  rw [map_pow]

theorem precision_pos (n : ℕ) : 0 < (C.arena p a ht w).av (C.precision p a ht w n).val := by
  rw [C.precision_abs]
  exact pow_pos (C.prime_pos p a ht w) _

local instance : DecidableEq Plane := fun _ _ => Classical.propDecidable _

theorem joint_rear (ι : ∀ j, Fin (width (R j).I) ↪ Fin r)
    (state : J → Bool) (same : ∀ j, w ∘ ι j = (R j).state (state j))
    (hw : ∀ j i, (privateVars i).Strict ((R j).D.formal i) (w ∘ ι j))
    (e : Plane) (S c : ℝ) (hc : 0 < c) (b : Plane)
    (front : ∀ j k, ∃ z : ℝ, -S ≤ z ∧
      (R j).sites.anchor k (((R j).D.action d).origin k) = z • e)
    (back : ∀ j k, (-c) • e ∈ convexHull ℝ ((R j).D.rearVertices (R j).sites k))
    (rows : ∀ j, (R j).sites.rows.map (R j).sites.rowsAt = Layout.atom b (Windows.Row (R j).I d))
    (extra : ℕ → Batch (C.arena p a ht w).av) {ε : ℝ} (hε : 0 < ε) :
    let Q := C.arena p a ht w
    let B := fun j => C.arena p a ht (w ∘ ι j)
    let hv := C.thermal_nontrivial p a ht
    let floor := (-S) • e
    ∀ᶠ n in atTop, ∃ F : SectionData (C.precision p a ht w n), (extra n).Covered F ∧
      ∀ j, ∃ h : ((R j).D.batch (ι j) Q (B j) hv (hw j)).Covered F, ∀ i,
        let g := (R j).D.correctedNet (ι j) Q (B j) hv (hw j) h (R j).sites i floor b
        let u := (R j).D.scalar (ι j) (w := w) i
        let Δ := C.fieldValue p a ht ((R j).state (state j)) (R j).test.path
        Tendsto g atTop (𝓝 (limUnder atTop g)) ∧ Δ - ε ≤ limUnder atTop g ∧
          limUnder atTop g ≤ Δ + geometric (Flat.width {floor,b}) (Q.av u ^ (d+1)) := by
  intro Q B hv floor
  have hd := Q.price.width_nonneg {floor,b} (by simp)
  have hp := C.prime_pos p a ht w
  have hs := C.arena_prime p a ht w
  have hsmall := (geometric_zero hd hp hs).eventually_lt_const hε
  filter_upwards [hsmall] with n hn
  have hn' := C.precision_pos p a ht w n
  obtain ⟨F,hF,h⟩ := C.one_section p a ht w R _ hn' ι hw (extra n)
  refine ⟨F,hF,fun j => ⟨h j, fun i => ?_⟩⟩
  have ha : ∀ᶠ x in atTop, (R j).D.Reaches (R j).sites x floor := by
    filter_upwards [eventually_ge_atTop (S/c)] with x hx
    exact (R j).D.reaches_vertical (R j).sites x e S c ((div_le_iff₀ hc).mp hx) (front j) (back j)
  have allowed : ∀ i : (R j).I, (privateVars i).Allowed (w ∘ ι j) := by
    rw [same]
    cases state j with
    | false => exact (R j).hw
    | true => exact (R j).hy
  have z := (R j).D.corrected_passage (ι j) Q (B j) hv (hw j) (h j) (R j).sites i
    floor b hn' ha (rows j) allowed
  have he : C.fieldValue p a ht ((R j).state (state j)) (R j).test.path =
      (R j).test.path.value (Temperature.price (p a).2.price ht) d (w ∘ ι j) := by
    rw [← same]
    exact C.arena_value p a ht _ _ (R j).test.nz (R j).test.deg
  dsimp only
  rw [he]
  refine ⟨z.1,(sub_le_sub le_rfl ?_).trans z.2.1,z.2.2⟩
  obtain ⟨hu,hu',_⟩ := (R j).D.local_entry (ι j) Q (B j) hv (hw j) i
  rw [map_mul]
  have hlt := pow_lt_one₀ hp.le hs (Nat.succ_ne_zero n)
  exact (geometric_mono hd (mul_pos hu hn')
    ((mul_le_of_le_one_left hn'.le hu'.le).trans_eq (C.precision_abs p a ht w n)) hlt).trans hn.le

end FixedPlaces
end FLT215

#print axioms FLT215.PowerShear.geometric_mono
#print axioms FLT215.FixedPlaces.prime_pos
#print axioms FLT215.FixedPlaces.precision_abs
#print axioms FLT215.FixedPlaces.precision_pos
#print axioms FLT215.FixedPlaces.joint_rear
