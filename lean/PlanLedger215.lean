import WindowPlan215
import WindowLedger215

/-! Choose one pair of outer parameters before the auxiliary alphabets
and degrees. The old labels may include records away from the vertical
axis. Each old or new input keeps its own rear directions. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.WindowPlan
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Radii Filter Topology
open scoped Classical NumberField

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} (B : WindowPlan K) (E : Letters ζ M) (ρ : A →+* ℂ)
  (e : Plane) (c S δ : ℝ)

def Covers (u : Plane) : Prop :=
  (∀ j, u ∈ convexHull ℝ {z | ∃ k, k ≠ B.origin j ∧ B.W.position j k = z}) ∧
  (∀ j, u ∈ convexHull ℝ {z | ∃ k, k ≠ B.copies.zero j ∧ B.copies.drift j k = z})

theorem covers_sites (d : ℕ) {u : Plane} (h : B.Covers u) (j : (B.windows E).all.blocks) :
    u ∈ convexHull ℝ ((B.windows E).rearVertices (B.sites E S e d) j) := by
  rcases j with j|j
  · refine convexHull_mono ?_ (h.1 j)
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k,if_neg hk,rfl⟩
  · refine convexHull_mono ?_ (h.2 j)
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k,if_neg hk,rfl⟩

def Prepared := B.Ready ρ δ S ∧ ∀ i j, B.height i j < S^2

theorem prepare (hδ : 0 < δ) (avoid : ∀ i, B.formal i → δ ≠ B.band.κ * B.band.τ i) :
    ∀ᶠ S : ℝ in atTop, B.Prepared ρ S δ := by
  have heights : ∀ᶠ S : ℝ in atTop, ∀ i j, B.height i j < S^2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (B.height i j),eventually_ge_atTop (1 : ℝ)] with S hs h1
    exact hs.trans_le (by nlinarith)
  exact (B.eventually_ready ρ δ hδ avoid).and heights

variable {J Key : Type} [Fintype J] (P : J → WindowPlan K)

def AllReady : Prop := 0 < S ∧ ∀ j, (P j).Prepared ρ S δ

theorem simultaneous :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ S : ℝ in atTop, AllReady ρ S δ P := by
  have avoid : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j i, δ ≠ (P j).band.κ * (P j).band.τ i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    let z := (P j).band.κ * (P j).band.τ i
    by_cases hz : 0 < z
    · exact ((eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.ne
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((le_of_not_gt hz).trans_lt ht).ne'
  filter_upwards [self_mem_nhdsWithin,avoid] with δ hδ h
  exact (eventually_gt_atTop (0 : ℝ)).and (eventually_all.mpr fun j =>
    (P j).prepare ρ δ hδ (fun i _ => h j i))

def tests (n d : ℕ) (hn : 0 < (n : ℝ)) (h : AllReady ρ S δ P) (j : J) :=
  (P j).occurrence E ρ δ S e n d hn (h.2 j).1

def ledger (hc : 0 < c) (back : ∀ j, (P j).Covers ((-c) • e))
    (key : ∀ j, Fin (width (P j).I) ↪ Key)
    (n d : ℕ) (hn : 0 < (n : ℝ)) (h : AllReady ρ S δ P) :
    WindowLedger (tests E ρ e S δ P n d hn h) Key where
  tag j := key j.1
  strict j q i := by
    have hq := ((P j).band.strict_shift (P j).formal δ S n ((P j).logRadii ρ) hn
      ((h.2 j).1 i q)).1
    cases q <;> exact hq
  e := e
  S := S
  c := c
  hc := hc
  b := S^2 • e
  front j k := by
    refine ⟨(P j).originLevel E S k,(P j).level_ge E S h.1.le k,?_⟩
    exact if_pos rfl
  back j := (P j).covers_sites E e S d (back j)
  rows j := Layout.map_atom () (Windows.Row (P j).I d) (fun _ => S^2 • e)

def privateKey (j : J) : Fin (width (P j).I) ↪ (Σ j, Fin (width (P j).I)) :=
  ⟨fun x => ⟨j,x⟩,fun _ _ h => by simpa using h⟩

end FLT215.WindowPlan

#print axioms FLT215.WindowPlan.covers_sites
#print axioms FLT215.WindowPlan.prepare
#print axioms FLT215.WindowPlan.simultaneous
#print axioms FLT215.WindowPlan.ledger
#print axioms FLT215.WindowPlan.privateKey
