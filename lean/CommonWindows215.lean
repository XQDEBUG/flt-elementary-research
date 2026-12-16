import ProductPassage215

/-! Simultaneous correction of every row in every test in a fixed draw.
Only the lift error needs a choice of precision. The row tail is a
function of the prescribed weights and sites alone. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear Filter Topology
open scoped Classical NumberField

local instance : DecidableEq Plane := fun _ _ => Classical.propDecidable _

def Tables.GridFinite.Window.effective {r : ℕ} (U : Window r) (formal : Bool) (w : Fin r → ℝ) :=
  w U.u - (if formal then max (-w U.e) 0 else 0)

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} {E : Letters ζ M} {ρ : A →+* ℂ} {d : ℕ}

def Occurrence.tail (R : Occurrence K E ρ d) (state : Bool) (a b : Plane) : ℝ :=
  ∑ i : R.I, geometric (Flat.width {a,b})
    (Real.exp (-((privateVars i).effective (R.D.formal i) (R.state state))) ^ (d+1))

namespace FixedPlaces
variable {H : ColdPrice K} [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
  {t : ℝ} (ht : 0 < t) {r : ℕ} (w : Fin r → ℝ)
  {J : Type} [Fintype J] (R : J → Occurrence K E ρ d)

theorem common_windows (ι : ∀ j, Fin (width (R j).I) ↪ Fin r)
    (state : J → Bool) (same : ∀ j, w ∘ ι j = (R j).state (state j))
    (hw : ∀ j i, (privateVars i).Strict ((R j).D.formal i) (w ∘ ι j))
    (e : Plane) (S c : ℝ) (hc : 0 < c) (b : Plane)
    (front : ∀ j k, ∃ z : ℝ, -S ≤ z ∧
      (R j).sites.anchor k (((R j).D.action d).origin k) = z • e)
    (back : ∀ j k, (-c) • e ∈ convexHull ℝ ((R j).D.rearVertices (R j).sites k))
    (rows : ∀ j, (R j).sites.rows.map (R j).sites.rowsAt = Layout.atom b (Windows.Row (R j).I d))
    {ε : ℝ} (hε : 0 < ε) :
    let Q := C.arena p a ht w
    let B := fun j => C.arena p a ht (w ∘ ι j)
    let hv := C.thermal_nontrivial p a ht
    let floor := (-S) • e
    ∀ᶠ n in atTop, ∀ extra : Batch Q.av,
      ∃ F : SectionData (C.precision p a ht w n), extra.Covered F ∧
      ∀ j, ∃ h : ((R j).D.batch (ι j) Q (B j) hv (hw j)).Covered F,
        let g := (R j).D.allNet (ι j) Q (B j) hv (hw j) h (R j).sites floor b
        let Δ := C.fieldValue p a ht ((R j).state (state j)) (R j).test.path
        Tendsto g atTop (𝓝 (limUnder atTop g)) ∧ Δ - ε ≤ limUnder atTop g ∧
          limUnder atTop g ≤ Δ + (R j).tail (state j) floor b := by
  intro Q B hv floor
  have hd := Q.price.width_nonneg {floor,b} (by simp)
  have hp := C.prime_pos p a ht w
  have hs := C.arena_prime p a ht w
  let err (n : ℕ) := geometric (Flat.width {floor,b}) (Q.av a.val.resPrime.val ^ (n+1))
  have small (j : J) : Tendsto (fun n => ∑ _ : (R j).I, err n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ : Finset (R j).I) fun _ _ => geometric_zero hd hp hs)
  filter_upwards [eventually_all.mpr fun j => (small j).eventually_lt_const hε] with n hn
  have hn' := C.precision_pos p a ht w n
  intro extra
  obtain ⟨F,hF,h⟩ := C.one_section p a ht w R _ hn' ι hw extra
  refine ⟨F,hF,fun j => ⟨h j,?_⟩⟩
  have ha : ∀ᶠ x in atTop, (R j).D.Reaches (R j).sites x floor := by
    filter_upwards [eventually_ge_atTop (S/c)] with x hx
    exact (R j).D.reaches_vertical (R j).sites x e S c ((div_le_iff₀ hc).mp hx) (front j) (back j)
  have allowed : ∀ i : (R j).I, (privateVars i).Allowed (w ∘ ι j) := by
    rw [same]
    cases state j with
    | false => exact (R j).hw
    | true => exact (R j).hy
  have z := (R j).D.all_passage (ι j) Q (B j) hv (hw j) (h j) (R j).sites
    floor b hn' ha (rows j) allowed
  have he : C.fieldValue p a ht ((R j).state (state j)) (R j).test.path =
      (R j).test.path.value (Temperature.price (p a).2.price ht) d (w ∘ ι j) := by
    rw [← same]
    exact C.arena_value p a ht _ _ (R j).test.nz (R j).test.deg
  dsimp only
  rw [he]
  refine ⟨z.1,(sub_le_sub le_rfl ?_).trans z.2.1,z.2.2.trans (add_le_add le_rfl ?_)⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hn j).le
    obtain ⟨hu,hu',_⟩ := (R j).D.local_entry (ι j) Q (B j) hv (hw j) i
    rw [map_mul]
    exact geometric_mono hd (mul_pos hu hn')
      ((mul_le_of_le_one_left hn'.le hu'.le).trans_eq (C.precision_abs p a ht w n))
      (pow_lt_one₀ hp.le hs (Nat.succ_ne_zero n))
  · apply le_of_eq
    unfold Rectangle.fee Occurrence.tail
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Windows.scalar,Q.inclusion_av (ι j) (B j),Windows.multiplier,
      Window.row_abs _ _ _ hv,← same]
    rfl

end FixedPlaces
end FLT215

#print axioms FLT215.FixedPlaces.common_windows
