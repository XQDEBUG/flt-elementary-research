import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! The common weights in (cmp-mix), used by the finite passage of 21.5.
One coordinate is assigned to each table. A point is an entire draw.
The single-target arithmetic inequality is a separate input. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open Set Filter Topology
open scoped Classical

variable {I : Type} [Fintype I]

private theorem size_bound {D : Type} [Fintype D] {z : D → I → ℝ}
    (hi : AffineIndependent ℝ z) : Fintype.card D ≤ Fintype.card I + 1 := by
  have hdim : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤
      Module.finrank ℝ (I → ℝ) := Submodule.finrank_le _
  rw [Module.finrank_pi] at hdim
  exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)

/-- Parameterize the hull by a finite union of compact products. -/
theorem compact_hull {C : Set (I → ℝ)} (hC : IsCompact C) : IsCompact (convexHull ℝ C) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let mix (n : ℕ) (u : (stdSimplex ℝ (Fin n)) × (Fin n → C)) : I → ℝ :=
    ∑ k, u.1.val k • (u.2 k).val
  have he : convexHull ℝ C = ⋃ n ∈ Finset.range (Fintype.card I + 2), range (mix n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨D,fin,z,w,hz,hi,hw,hs,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin D).symm
      have hn := size_bound hi
      refine mem_iUnion₂.mpr ⟨Fintype.card D, Finset.mem_range.mpr (by omega), ?_⟩
      have hw' : (w ∘ e) ∈ stdSimplex ℝ (Fin (Fintype.card D)) :=
        ⟨fun j => (hw (e j)).le, (e.sum_comp w).trans hs⟩
      refine ⟨(⟨w ∘ e, hw'⟩, fun j => ⟨z (e j), hz (mem_range_self _)⟩), ?_⟩
      exact (e.sum_comp (fun j => w j • z j)).trans hx
    · intro hx
      obtain ⟨n, _, ⟨w,z⟩, rfl⟩ := mem_iUnion₂.mp hx
      exact mem_convexHull_of_exists_fintype w.val (fun k => (z k).val)
        w.property.1 w.property.2 (fun k => (z k).property) rfl
  rw [he]
  apply Finset.isCompact_biUnion
  intro n _
  exact isCompact_range (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)))

/-- Separation from the negative orthant would give a nonnegative vector
whose scalar product is strictly positive on every possible draw. -/
theorem simultaneous_nonpos {C : Set (I → ℝ)} (hC : IsCompact C)
    (test : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → ∃ x ∈ C, ∑ i, b i * x i ≤ 0) :
    (convexHull ℝ C ∩ Iic 0).Nonempty := by
  by_contra hn
  have hd : Disjoint (Iic (0 : I → ℝ)) (convexHull ℝ C) :=
    disjoint_left.mpr fun x hx hy => hn ⟨x,hy,hx⟩
  obtain ⟨L,u,v,hlo,hu,hhi⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic (0 : I → ℝ)) isClosed_Iic (convex_convexHull _ _) (compact_hull hC) hd
  have hu0 : 0 < u := by simpa using hlo 0 (mem_Iic.mpr le_rfl)
  let b (i : I) := L (Pi.single i (1 : ℝ))
  have hb (i : I) : 0 ≤ b i := by
    by_contra! hneg
    let r := u / b i
    have hr : r ≤ 0 := (div_neg_of_pos_of_neg hu0 hneg).le
    have hm : r • (Pi.single i (1 : ℝ) : I → ℝ) ∈ Iic 0 := by
      intro j
      by_cases h : j = i
      · subst j; simpa using hr
      · simp [Pi.single_eq_of_ne h]
    have hh := hlo _ hm
    rw [map_smul, smul_eq_mul] at hh
    exact hh.ne (div_mul_cancel₀ u hneg.ne)
  obtain ⟨x,hx,he⟩ := test b hb
  have heq : (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hp : 0 < L x := hu0.trans (hu.trans (hhi _ (subset_convexHull ℝ _ hx)))
  apply hp.not_ge
  conv_lhs => rw [← heq]
  simp only [map_sum, map_smul, smul_eq_mul]
  simpa only [b, mul_comm] using he

/-- A minimal feasible first coordinate rules out an interior barycenter.
This saves one draw compared with the unconstrained dimension bound. -/
theorem common_weights [Nonempty I] {Ω : Type} (draw : Ω → I → ℝ)
    (compact : IsCompact (range draw))
    (test : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → ∃ ω, ∑ i, b i * draw ω i ≤ 0) :
    ∃ (D : Type) (_ : Fintype D) (w : D → ℝ) (p : D → Ω),
      Fintype.card D ≤ Fintype.card I ∧ (∀ d, 0 < w d) ∧ ∑ d, w d = 1 ∧
      ∀ i, ∑ d, w d * draw (p d) i ≤ 0 := by
  let C := convexHull ℝ (range draw)
  have hne : (C ∩ Iic 0).Nonempty := simultaneous_nonpos compact fun b hb => by
    obtain ⟨ω, hω⟩ := test b hb
    exact ⟨draw ω, mem_range_self _, hω⟩
  let i₀ : I := Classical.ofNonempty
  obtain ⟨x,⟨hx,hx0⟩,hmin⟩ := ((compact_hull compact).inter_right isClosed_Iic).exists_isMinOn
    hne (continuous_apply i₀).continuousOn
  have boundary : x ∉ interior C := by
    intro hi
    have ht : Tendsto (fun t : ℝ => x - t • (1 : I → ℝ)) (𝓝[>] 0) (𝓝 x) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := x)).sub (ht0.smul (tendsto_const_nhds (x := (1 : I → ℝ))))
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,hpos,htx⟩ := (pos.and (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
    have hp : 0 < t := hpos
    have he : x - t • (1 : I → ℝ) ≤ 0 := by
      intro i
      simpa using (sub_nonpos.mpr ((show x i ≤ 0 from hx0 i).trans hp.le))
    have h := hmin (show x - t • (1 : I → ℝ) ∈ C ∩ Iic 0 from ⟨htx,he⟩)
    exact (sub_lt_self (x i₀) hp).not_ge (by simpa using h)
  obtain ⟨D,fin,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hc : Fintype.card D ≤ Fintype.card I := by
    by_contra! hgt
    have hd := size_bound hi
    have ht := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Module.finrank_pi]; omega)
    let B : AffineBasis D ℝ (I → ℝ) := ⟨z,hi,ht⟩
    apply boundary
    refine interior_mono (convexHull_mono (𝕜 := ℝ) (show range B ⊆ range draw from hz)) ?_
    rw [B.interior_convexHull]
    intro j
    have he' : Finset.univ.affineCombination ℝ B w = x :=
      (Finset.univ.affineCombination_eq_linear_combination B w hs).trans he
    rw [← he', B.coord_apply_combination_of_mem (Finset.mem_univ j) hs]
    exact hw j
  choose p hp using fun d => mem_range.mp (hz (mem_range_self d))
  refine ⟨D,fin,w,p,hc,hw,hs,fun i => ?_⟩
  have hx' := congrFun he i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx'
  simp only [hp]
  exact hx'.trans_le (show x i ≤ 0 from hx0 i)

/-- Only products with natural multiplicities need to be optimized. The
projection is closed because the entire vector of costs ranges in a compact set. -/
theorem real_tests {Ω : Type} (draw : Ω → I → ℝ) (hc : IsCompact (range draw))
    (hn : ∀ n : I → ℕ, ∃ ω, ∑ i, (n i : ℝ) * draw ω i ≤ 0)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) : ∃ ω, ∑ i, b i * draw ω i ≤ 0 := by
  let : CompactSpace (range draw) := isCompact_iff_compactSpace.mp hc
  let S : Set ((I → ℝ) × range draw) := {p | ∑ i, p.1 i * p.2.val i ≤ 0}
  have cl : IsClosed S := isClosed_le (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) continuous_const
  let r (t : ℝ) (i : I) := (⌊b i * t⌋₊ : ℝ) / t
  have lim : Tendsto r atTop (𝓝 b) := tendsto_pi_nhds.mpr fun i =>
    tendsto_nat_floor_mul_div_atTop (hb i)
  have he : b ∈ Prod.fst '' S := by
    apply (isClosedMap_fst_of_compactSpace S cl).mem_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨ω,hω⟩ := hn (fun i => ⌊b i * t⌋₊)
    refine ⟨(r t, ⟨draw ω, mem_range_self _⟩), ?_, rfl⟩
    change ∑ i, r t i * draw ω i ≤ 0
    simp only [r, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hω (inv_nonneg.mpr ht.le)
  obtain ⟨⟨a,⟨v,⟨ω,rfl⟩⟩⟩,h,rfl⟩ := he
  exact ⟨ω,h⟩

theorem integer_mixture [Nonempty I] {Ω : Type} (draw : Ω → I → ℝ)
    (hc : IsCompact (range draw)) (hn : ∀ n : I → ℕ, ∃ ω, ∑ i, (n i : ℝ) * draw ω i ≤ 0) :
    ∃ (D : Type) (_ : Fintype D) (w : D → ℝ) (p : D → Ω),
      Fintype.card D ≤ Fintype.card I ∧ (∀ d, 0 < w d) ∧ ∑ d, w d = 1 ∧
      ∀ i, ∑ d, w d * draw (p d) i ≤ 0 :=
  common_weights draw hc (real_tests draw hc hn)

end FLT215

#print axioms FLT215.compact_hull
#print axioms FLT215.simultaneous_nonpos
#print axioms FLT215.common_weights
#print axioms FLT215.integer_mixture
