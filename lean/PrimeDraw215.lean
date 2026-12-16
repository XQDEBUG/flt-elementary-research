import PrimeCost215

/-! A single alphabet and precision choice for all the tests, including
   the two reference states and the auxiliary place. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Union
open PrimeLetters Filter Topology
open scoped Classical NumberField

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]

namespace WindowPlan

def below (s : Finset (FinPlace K)) (v : FinPlace K) : Finset Nat.Primes :=
  insert v.resPrime (s.image FinPlace.resPrime)

theorem below_mem (s : Finset (FinPlace K)) (v : FinPlace K) :
    v.resPrime ∈ below s v ∧ ∀ a ∈ s, a.resPrime ∈ below s v :=
  ⟨Finset.mem_insert_self ..,fun a ha => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)⟩

def tolerance (n : ℕ) : ℝ := 1 / ((n+1 : ℕ) : ℝ)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := one_div_pos.mpr (power_pos n)

theorem tolerance_vanish : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop cast_top

variable [CharZero A] [IsAlgClosed A] {J : Type} [Fintype J]
  (P : J → WindowPlan K) (ρ : A →+* ℂ) (e : Plane) (S δ : ℝ)
  (h : AllReady ρ S δ P) (primes : Finset Nat.Primes)

def budget (n : ℕ) : ℝ :=
  tolerance n + |totalTail P ρ e S δ h (fun m => alphabet primes m A) n| +
    ∑ j, |charge P ρ e S δ h primes n j|

theorem budget_vanish : Tendsto (budget P ρ e S δ h primes) atTop (𝓝 0) := by
  have h₁ := (totalTail_vanish P ρ e S δ h (fun m => alphabet primes m A)).abs
  have h₂ := tendsto_finsetSum (Finset.univ : Finset J)
    (fun j _ => (charge_vanish P ρ e S δ h primes j).abs)
  have ht := (tolerance_vanish.add h₁).add h₂
  simp only [abs_zero,Finset.sum_const_zero,add_zero] at ht
  exact ht

theorem charge_le (n : ℕ) (j : J) :
    |charge P ρ e S δ h primes n j| ≤ budget P ρ e S δ h primes n := by
  refine le_add_of_nonneg_of_le (add_nonneg (tolerance_pos n).le (abs_nonneg _)) ?_
  exact Finset.single_le_sum (f := fun i => |charge P ρ e S δ h primes n i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

end WindowPlan

open WindowPlan
variable [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K}

theorem PowerGap.prime_lists [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
    letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
    ∃ C : FixedPlaces H A, ∀ {J : Type} [Fintype J] [Nonempty J] (P : J → WindowPlan K)
      (ρ : A →+* ℂ) (e : Plane) (c : ℝ) (hc : 0 < c) (back : ∀ j, (P j).Covers ((-c) • e)),
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ S : ℝ in atTop, ∃ h : AllReady ρ S δ P,
        ∀ (s : Finset (FinPlace K)) (v : FinPlace K),
          Tendsto (budget P ρ e S δ h (below s v)) atTop (𝓝 0) ∧
          ∀ {Key : Type} (key : ∀ j, Fin (width (P j).I) ↪ Key) (n : ℕ),
            C.witnessDraws (ledger (alphabet (below s v) n A) ρ e c S δ P hc back key
              (n+1) (degree n) (power_pos n) h) s v (tolerance n) (tolerance n ^ 2) := by
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
  obtain ⟨C,hC⟩ := PowerGap.planned_lists (A := A) hi gap
  refine ⟨C,?_⟩
  intro J _ _ P ρ e c hc back
  refine (hC P ρ e c hc back).mono fun δ hδ => hδ.mono fun S hS => ?_
  obtain ⟨h,hE⟩ := hS
  refine ⟨h,fun s v => ⟨budget_vanish P ρ e S δ h (below s v),?_⟩⟩
  intro Key key n
  exact (hE (fun m => alphabet (below s v) m A)).2 key n s v
    (tolerance_pos n) (pow_pos (tolerance_pos n) 2)

end FLT215

#print axioms FLT215.WindowPlan.below_mem
#print axioms FLT215.WindowPlan.tolerance_vanish
#print axioms FLT215.WindowPlan.budget_vanish
#print axioms FLT215.WindowPlan.charge_le
#print axioms FLT215.PowerGap.prime_lists
