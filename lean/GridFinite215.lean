import Tables215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Realizable weights. The interpolation takes place over the valuation ring.
An iterated free ultrafilter gives a rectangular grid inside any large set,
so the same interpolation argument also gives simultaneous approximation. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {s n D k : ℕ} {W : Finset S → ℝ}

abbrev Box (s n : ℕ) := Fin s → Fin n
abbrev Exp (s : ℕ) := Fin s →₀ ℕ
abbrev Poly (K : Type) [Field K] (s : ℕ) := MvPolynomial (Fin s) K

def integers (h : IsNonarchimedean v) : ValuationSubring K where
  carrier := {x | v x ≤ 1}
  zero_mem' := by change v 0 ≤ 1; simp
  one_mem' := by change v 1 ≤ 1; simp
  add_mem' := fun {x y} hx hy => (h x y).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    change v (-x) ≤ 1
    rwa [map_neg_eq_map]
  mul_mem' := by
    intro x y hx hy
    change v (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hx).trans hy
  mem_or_inv_mem' := by
    intro x
    change v x ≤ 1 ∨ v x⁻¹ ≤ 1
    rw [map_inv₀]
    exact or_iff_not_imp_left.mpr fun hx => inv_le_one_of_one_le₀ (le_of_not_ge hx)

abbrev Residue (h : IsNonarchimedean v) := IsLocalRing.ResidueField (integers h)

private theorem unit_norm (h : IsNonarchimedean v) {x : integers h} (hx : IsUnit x) :
    v ((integers h).subtype x) = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have he := congrArg (integers h).subtype hy
  rw [map_mul, map_one] at he
  have le : v ((integers h).subtype y) ≤ 1 := y.property
  exact le_antisymm x.property (calc
    1 = v ((integers h).subtype x) * v ((integers h).subtype y) := by
      rw [← map_mul, he, map_one]
    _ ≤ _ := mul_le_of_le_one_right (v.nonneg _) le)

/-- One sequence of representatives serves all powers and all variables. -/
theorem representatives (h : IsNonarchimedean v) [Infinite (Residue h)] :
    ∃ a : ℕ → integers h, (∀ i, v ((integers h).subtype (a i)) = 1) ∧
      Function.Injective (fun i => IsLocalRing.residue (integers h) (a i)) := by
  let U : Set (Residue h) := {0}ᶜ
  have hi : U.Infinite := (Set.finite_singleton _).infinite_compl
  let e := hi.natEmbedding U
  choose a ha using fun i => IsLocalRing.residue_surjective (R := integers h) (e i).val
  refine ⟨a, fun i => unit_norm h ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_), ?_⟩
  · rw [ha]
    exact (e i).property
  · intro i j hij
    exact e.injective (Subtype.ext ((ha i).symm.trans (hij.trans (ha j))))

/-- Take the inverse *over the valuation ring* before mapping it to the field. -/
theorem inverse_row (h : IsNonarchimedean v) (a : Fin n → integers h)
    (ha : Function.Injective (fun i => IsLocalRing.residue (integers h) (a i))) :
    ∃ B : Fin n → Fin n → K, (∀ i j, v (B i j) ≤ 1) ∧
      ∀ i l, (∑ j, B i j * (integers h).subtype (a j) ^ (l : Fin n).val) =
        if i = l then 1 else 0 := by
  let R := integers h
  let M := Matrix.vandermonde a
  have hd : IsUnit M.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [Matrix.det_vandermonde, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [map_sub, sub_ne_zero]
    exact ha.ne (Finset.mem_Ioi.mp hj).ne'
  refine ⟨fun i j => R.subtype (M⁻¹ i j), fun i j => (M⁻¹ i j).property, fun i l => ?_⟩
  have hi := congrArg R.subtype (congrFun (congrFun (M.nonsing_inv_mul hd) i) l)
  simpa only [Matrix.mul_apply, M, Matrix.vandermonde_apply, map_sum, map_mul, map_pow,
    Matrix.one_apply, apply_ite R.subtype, map_one, map_zero] using hi

def mono (x : Fin s → K) (e : Box s n) : K := ∏ j, x j ^ (e j).val

theorem inverse_box (h : IsNonarchimedean v) (a : Fin s → Fin n → integers h)
    (ha : ∀ j, Function.Injective (fun i => IsLocalRing.residue (integers h) (a j i))) :
    ∃ B : Box s n → Box s n → K, (∀ e r, v (B e r) ≤ 1) ∧
      ∀ e d, (∑ r, B e r * mono (fun j => (integers h).subtype (a j (r j))) d) =
        if e = d then 1 else 0 := by
  choose b hb hinv using fun j => inverse_row h (a j) (ha j)
  refine ⟨fun e r => ∏ j, b j (e j) (r j), ?_, ?_⟩
  · intro e r
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) (fun j _ => hb j _ _)
  · intro e d
    simp only [mono, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j i => b j (e j) i * (integers h).subtype (a j i) ^ (d j).val)]
    simp_rw [hinv]
    split_ifs with he
    · subst d; simp
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

def exponent (e : Box s n) : Exp s := Finsupp.equivFunOnFinite.symm (fun j => (e j).val)

theorem exponent_injective : Function.Injective (exponent (s := s) (n := n)) := by
  intro e d he
  exact funext fun j => Fin.ext (congrArg (fun m : Exp s => m j) he)

def col (F : X → Poly K s) (e : Box s n) : X → K := fun x => (F x).coeff (exponent e)
def value (F : X → Poly K s) (b u : Fin s → K) : X → K :=
  fun x => MvPolynomial.eval (fun j => b j * u j) (F x)
def power (F : X → Poly K s) (k : ℕ) (x : Fin k → X) : Poly K s := ∏ i, F (x i)
def Degree (F : X → Poly K s) (D : ℕ) : Prop := ∀ x j, (F x).degreeOf j ≤ D

variable {F : X → Poly K s} {b u : Fin s → K}

theorem value_power (F : X → Poly K s) (b u : Fin s → K) (k : ℕ) :
    value (power F k) b u = tpow (value F b u) k := by
  funext x
  simp only [value, power, map_prod, tpow_apply]

theorem power_degree (hd : Degree F D) (k : ℕ) : Degree (power F k) (k * D) := by
  intro x j
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd (x i) j)).trans_eq (by simp)

theorem power_ne (hf : F ≠ 0) (k : ℕ) : power F k ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  intro h
  have hn : (∏ _ : Fin k, F x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hx
  exact hn (congrFun h (fun _ => x))

theorem support_box {p : Poly K s} (hd : ∀ j, p.degreeOf j ≤ D) {m : Exp s}
    (hm : m ∈ p.support) : ∃ e : Box s (D + 1), exponent e = m := by
  refine ⟨fun j => ⟨m j, Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_iff.mp (hd j) m hm)⟩, ?_⟩
  exact Finsupp.ext fun _ => rfl

theorem expand (hd : Degree F D) (b u : Fin s → K) :
    value F b u = ∑ e : Box s (D + 1), mono u e • (mono b e • col F e) := by
  funext x
  let f (m : Exp s) := (F x).coeff m * ∏ j, (b j * u j) ^ m j
  have hsub : (F x).support ⊆ Finset.univ.image (exponent (s := s) (n := D + 1)) := by
    intro m hm
    obtain ⟨e,he⟩ := support_box (hd x) hm
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩
  rw [value, MvPolynomial.eval_eq', Finset.sum_apply]
  change ∑ m ∈ (F x).support, f m = _
  rw [Finset.sum_subset hsub (f := f) (fun m _ hm => by
    simp [f, MvPolynomial.notMem_support_iff.mp hm]), Finset.sum_image exponent_injective.injOn]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [f, mul_pow, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul, mono, col]
  change (F x).coeff (exponent e) * (mono b e * mono u e) =
    mono u e * (mono b e * (F x).coeff (exponent e))
  ring

def point (h : IsNonarchimedean v) (a : Fin s → Fin n → integers h) (r : Box s n) : Fin s → K :=
  fun j => (integers h).subtype (a j (r j))

theorem recover (h : IsNonarchimedean v) (hd : Degree F D) (b : Fin s → K)
    (a : Fin s → Fin (D + 1) → integers h)
    (ha : ∀ j, Function.Injective (fun i => IsLocalRing.residue (integers h) (a j i)))
    (e : Box s (D + 1)) :
    ∃ c : Box s (D + 1) → K, (∀ r, v (c r) ≤ 1) ∧
      mono b e • col F e = ∑ r, c r • value F b (point h a r) := by
  obtain ⟨B,hB,hi⟩ := inverse_box h a ha
  refine ⟨B e, hB e, ?_⟩
  simp_rw [expand hd, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hd' (d : Box s (D + 1)) :
      (∑ r, B e r • mono (point h a r) d • mono b d • col F d) =
        if e = d then mono b d • col F d else 0 := by
    calc
      _ = (∑ r, B e r * mono (point h a r) d) • (mono b d • col F d) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun _ _ => smul_smul _ _ _
      _ = _ := by unfold point; rw [hi]; split <;> simp
  simp_rw [hd']
  simp

abbrev Active (F : X → Poly K s) (D : ℕ) := {e : Box s (D + 1) // col F e ≠ 0}

theorem active_nonempty (hf : F ≠ 0) (hd : Degree F D) : Nonempty (Active F D) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr (show F x ≠ 0 from hx)
  obtain ⟨e,rfl⟩ := support_box (hd x) hm
  exact ⟨e, fun h => (MvPolynomial.mem_support_iff.mp hm) (congrFun h x)⟩

theorem mono_ne (hb : ∀ j, b j ≠ 0) (e : Box s n) : mono b e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j)

def UnitsAt (v : AbsoluteValue K ℝ) (u : Fin s → K) : Prop := ∀ j, v (u j) = 1

theorem exists_value (h : IsNonarchimedean v) [Infinite (Residue h)] (hf : F ≠ 0)
    (hd : Degree F D) (hb : ∀ j, b j ≠ 0) : ∃ u, UnitsAt v u ∧ value F b u ≠ 0 := by
  obtain ⟨a,hu,hi⟩ := representatives h
  obtain ⟨e⟩ := active_nonempty hf hd
  let g : Fin s → Fin (D + 1) → integers h := fun _ i => a i.val
  obtain ⟨c,_,hc⟩ := recover h hd b g (fun _ => hi.comp Fin.val_injective) e.val
  by_contra! hn
  have hz (r : Box s (D + 1)) : value F b (point h g r) = 0 :=
    hn _ (fun j => hu (r j).val)
  exact smul_ne_zero (mono_ne hb e.val) e.property (by simpa only [hz, smul_zero,
    Finset.sum_const_zero] using hc)

def weight (v : AbsoluteValue K ℝ) (b : Fin s → K) (j : Fin s) : ℝ := -Real.log (v (b j))

def charge (w : Fin s → ℝ) (e : Box s n) : ℝ := ∑ j, w j * ((e j).val : ℝ)

private theorem log_mono (v : AbsoluteValue K ℝ) (hb : ∀ j, b j ≠ 0) (e : Box s n) :
    Real.log (v (mono b e)) = -charge (weight v b) e := by
  rw [mono, map_prod, Real.log_prod (fun j _ => v.ne_zero_iff.mpr (pow_ne_zero _ (hb j)))]
  simp only [charge, weight, ← Finset.sum_neg_distrib, map_pow, Real.log_pow, neg_mul, neg_neg]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Finite X]

def peak (P : FlexPrice S v) (L : Layout S X) (F : X → Poly K s) (D : ℕ) (w : Fin s → ℝ) : ℝ :=
  ⨆ e : Active F D, P.real L (col F e.val) - charge w e.val

def score (P : FlexPrice S v) (L : Layout S X) (F : X → Poly K s) (D k : ℕ)
    (w : Fin s → ℝ) : ℝ := peak P (L.pow k) (power F k) (k * D) w / k

def readings (P : FlexPrice S v) (L : Layout S X) (F : X → Poly K s) (b : Fin s → K) : Set ℝ :=
  {y | ∃ u, UnitsAt v u ∧ value F b u ≠ 0 ∧ P.real L (value F b u) = y}

def center (P : FlexPrice S v) (L : Layout S X) (F : X → Poly K s) (b : Fin s → K) : ℝ :=
  sSup (readings P L F b)

def fee (w : ℝ) (s D k : ℕ) : ℝ := w * (s : ℝ) * Real.log ((k : ℝ) * D + 1) / k

private theorem log_count (s k D : ℕ) :
    Real.log (Fintype.card (Box s (k * D + 1)) : ℝ) =
      (s : ℝ) * Real.log ((k : ℝ) * D + 1) := by
  simp [Box, Real.log_pow]

private theorem real_scalar (P : FlexPrice S v) (L : Layout S X) {c : K} {T : X → K}
    (hc : c ≠ 0) (ht : T ≠ 0) : P.real L (c • T) = Real.log (v c) + P.real L T := by
  have h := P.val_smul L c T
  rwa [P.val_eq_real _ (smul_ne_zero hc ht), P.val_eq_real _ ht, logBot, ite_eq_right (v.ne_zero_iff.mpr hc),
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

private theorem real_power (P : FlexPrice S v) (L : Layout S X) {T : X → K} (ht : T ≠ 0) (k : ℕ) :
    P.real (L.pow k) (tpow T k) = (k : ℝ) * P.real L T := by
  have h := P.val_tpow L T k
  rwa [P.val_eq_real _ (tpow_ne_zero ht k), P.val_eq_real _ ht, ← WithBot.coe_nsmul,
    WithBot.coe_eq_coe, nsmul_eq_mul] at h

private theorem smaller_term (P : FlexPrice S v) (L : Layout S X) {c : K} {T : X → K}
    (hc : v c ≤ 1) (hne : c • T ≠ 0) : T ≠ 0 ∧ P.real L (c • T) ≤ P.real L T := by
  have ht : T ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hcz : c ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [real_scalar P L hcz ht]
  exact ⟨ht, add_le_of_nonpos_left (Real.log_nonpos (v.nonneg _) hc)⟩

variable (P : Price W v) {L : Layout S X} {t : Finset S}

theorem expansion_bound (ht : t.Nonempty) (hl : L.supp ⊆ t) (hd : Degree F D)
    (hb : ∀ j, b j ≠ 0) (hu : UnitsAt v u) (hne : value F b u ≠ 0) (hk : 0 < k) :
    P.real L (value F b u) ≤ score P.toFlexPrice L F D k (weight v b) + fee (W t) s D k := by
  have he := expand (power_degree hd k) b u
  rw [value_power] at he
  have hn := tpow_ne_zero hne k
  rw [he] at hn
  obtain ⟨e,hnz,he'⟩ := P.exists_term_real ht ((L.supp_pow k).trans hl) hn
  rw [← he, real_power _ L hne, log_count] at he'
  have hmu : v (mono u e) ≤ 1 := by
    unfold UnitsAt at hu
    simp [mono, map_prod, map_pow, hu]
  obtain ⟨hm,hm'⟩ := smaller_term P.toFlexPrice (L.pow k) hmu hnz
  have hc : col (power F k) e ≠ 0 := fun h => hm (by rw [h, smul_zero])
  rw [real_scalar _ _ (mono_ne hb e) hc, log_mono v hb,
    add_comm (-charge (weight v b) e), ← sub_eq_add_neg] at hm'
  have hmax : P.real (L.pow k) (col (power F k) e) - charge (weight v b) e ≤
      peak P.toFlexPrice (L.pow k) (power F k) (k * D) (weight v b) := by
    unfold peak
    let f (d : Active (power F k) (k * D)) :=
      P.real (L.pow k) (col (power F k) d.val) - charge (weight v b) d.val
    exact le_ciSup (Set.finite_range f).bddAbove (⟨e,hc⟩ : Active (power F k) (k * D))
  rw [score, fee, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hk),
    mul_comm (P.real L (value F b u)) (k : ℝ), mul_assoc (W t)]
  exact he'.trans (add_le_add_left (hm'.trans hmax) _)

/-- Every separated grid has a nonzero evaluation witnessing the reverse inequality. -/
theorem interpolation_bound (ht : t.Nonempty) (hl : L.supp ⊆ t) (hf : F ≠ 0)
    (hd : Degree F D) (hb : ∀ j, b j ≠ 0) (hk : 0 < k)
    (a : Fin s → Fin (k * D + 1) → integers P.ultra)
    (ha : ∀ j, Function.Injective (fun i => IsLocalRing.residue (integers P.ultra) (a j i))) :
    ∃ r, value F b (point P.ultra a r) ≠ 0 ∧
      score P.toFlexPrice L F D k (weight v b) ≤
        P.real L (value F b (point P.ultra a r)) + fee (W t) s D k := by
  let _ := active_nonempty (power_ne hf k) (power_degree hd k)
  obtain ⟨e,he⟩ := Finite.ciSup_mem (fun e : Active (power F k) (k * D) =>
    P.real (L.pow k) (col (power F k) e.val) - charge (weight v b) e.val)
  change P.real (L.pow k) (col (power F k) e.val) - charge (weight v b) e.val =
    peak P.toFlexPrice (L.pow k) (power F k) (k * D) (weight v b) at he
  obtain ⟨c,hc,hr⟩ := recover P.ultra (power_degree hd k) b a ha e.val
  have hn := smul_ne_zero (mono_ne hb e.val) e.property
  rw [hr] at hn
  obtain ⟨r,hnz,hest⟩ := P.exists_term_real ht ((L.supp_pow k).trans hl) hn
  obtain ⟨hnr,hle⟩ := smaller_term P.toFlexPrice (L.pow k) (hc r) hnz
  rw [value_power] at hnr hle
  have hv : value F b (point P.ultra a r) ≠ 0 := by
    intro hz
    apply hnr
    rw [hz]
    funext x
    rw [tpow_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hk⟩ : Fin k)) rfl
  rw [← hr, real_scalar _ _ (mono_ne hb e.val) e.property, log_mono v hb,
    add_comm (-charge (weight v b) e.val),
    ← sub_eq_add_neg, he, log_count, value_power] at hest
  rw [real_power _ L hv] at hle
  refine ⟨r,hv,?_⟩
  rw [score, fee, div_le_iff₀ (Nat.cast_pos.mpr hk), add_mul,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne',
    mul_comm (P.real L (value F b (point P.ultra a r))) (k : ℝ), mul_assoc (W t)]
  exact hest.trans (add_le_add_left hle _)

theorem readings_nonempty [Infinite (Residue P.ultra)] (hf : F ≠ 0) (hd : Degree F D)
    (hb : ∀ j, b j ≠ 0) : (readings P.toFlexPrice L F b).Nonempty := by
  obtain ⟨u,hu,hn⟩ := exists_value P.ultra hf hd hb
  exact ⟨_,u,hu,hn,rfl⟩

theorem readings_bounded (ht : t.Nonempty) (hl : L.supp ⊆ t) (hd : Degree F D)
    (hb : ∀ j, b j ≠ 0) : BddAbove (readings P.toFlexPrice L F b) := by
  refine ⟨score P.toFlexPrice L F D 1 (weight v b) + fee (W t) s D 1, ?_⟩
  rintro _ ⟨u,hu,hne,rfl⟩
  exact expansion_bound P ht hl hd hb hu hne Nat.one_pos

theorem finite_grid [Infinite (Residue P.ultra)] (ht : t.Nonempty) (hl : L.supp ⊆ t)
    (hf : F ≠ 0) (hd : Degree F D) (hb : ∀ j, b j ≠ 0) (hk : 0 < k) :
    |score P.toFlexPrice L F D k (weight v b) - center P.toFlexPrice L F b| ≤
      fee (W t) s D k := by
  apply abs_sub_le_iff.mpr
  constructor
  · obtain ⟨a,hu,hi⟩ := representatives P.ultra
    let g : Fin s → Fin (k * D + 1) → integers P.ultra := fun _ i => a i.val
    obtain ⟨r,hn,he⟩ := interpolation_bound P ht hl hf hd hb hk g (fun _ => hi.comp Fin.val_injective)
    have hv : P.real L (value F b (point P.ultra g r)) ≤ center P.toFlexPrice L F b :=
      le_csSup (readings_bounded P ht hl hd hb) ⟨_,fun j => hu (r j).val,hn,rfl⟩
    exact sub_le_iff_le_add'.mpr (he.trans (add_le_add_left hv _))
  · apply sub_le_iff_le_add'.mpr
    refine csSup_le (readings_nonempty P hf hd hb) ?_
    rintro _ ⟨u,hu,hn,rfl⟩
    exact expansion_bound P ht hl hd hb hu hn hk

/-! A product of free ultrafilters contains arbitrarily large finite boxes in
each of its members. This only involves the index set of the representatives. -/

theorem box_filter (s : ℕ) :
    ∃ l : Ultrafilter (Fin s → ℕ), ∀ (n : ℕ) (p : (Fin s → ℕ) → Prop), (∀ᶠ x in l, p x) →
      ∃ g : Fin s → Fin n ↪ ℕ, ∀ r : Box s n, p (fun j => g j (r j)) := by
  induction s with
  | zero =>
    refine ⟨pure (fun _ => 0), fun n p hp => ⟨Fin.elim0, fun r => ?_⟩⟩
    obtain ⟨x,hx⟩ := hp.exists
    exact (Subsingleton.elim x (fun j => (Fin.elim0 j : Fin n ↪ ℕ) (r j))) ▸ hx
  | succ s ih =>
    obtain ⟨l,hl⟩ := ih
    let m := Filter.hyperfilter ℕ
    refine ⟨m.bind (fun i => l.map (fun x => Fin.cons i x)), ?_⟩
    intro n p hp
    change ∀ᶠ i in m, ∀ᶠ x in l, p (Fin.cons i x) at hp
    let A := {i | ∀ᶠ x in l, p (Fin.cons i x)}
    have hi : A.Infinite := fun hf => hf.notMem_hyperfilter hp
    let e := hi.natEmbedding A
    let f : Fin n ↪ ℕ := ⟨fun i => (e i.val).val,
      fun _ _ he => Fin.ext (e.injective (Subtype.ext he))⟩
    have hs : ∀ᶠ x in l, ∀ i : Fin n, p (Fin.cons (f i) x) :=
      Filter.eventually_all.mpr fun i => (e i.val).property
    obtain ⟨g,hg⟩ := hl n _ hs
    refine ⟨Fin.cons f g, fun r => ?_⟩
    have he : (fun j => (Fin.cons f g : Fin (s + 1) → Fin n ↪ ℕ) j (r j)) =
        Fin.cons (f (r 0)) (fun j => g j (r j.succ)) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [he]
    exact hg (fun j => r j.succ) (r 0)

theorem fee_tendsto (w : ℝ) (s D : ℕ) : Tendsto (fee w s D) atTop (𝓝 0) := by
  by_cases hD : D = 0
  · subst D
    unfold fee
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.log_one, zero_div]
    exact tendsto_const_nhds
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have hx : Tendsto (fun k : ℕ => (k : ℝ) * D + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (Tendsto.atTop_mul_const hd tendsto_natCast_atTop_atTop)
  have hlog : Tendsto (fun k : ℕ => Real.log ((k : ℝ) * D + 1) / ((k : ℝ) * D + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
  have hr := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (D : ℝ)
  have h := (hlog.mul hr).const_mul (w * (s : ℝ))
  rw [zero_mul, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx' : 0 < (k : ℝ) * D + 1 := by positivity
  have he : (D : ℝ) + 1 / (k : ℝ) = ((k : ℝ) * D + 1) / (k : ℝ) := by
    rw [add_div, mul_div_cancel_left₀ _ hk'.ne']
  rw [he, div_mul_div_cancel₀ hx'.ne', fee, mul_div_assoc]

/-- Shared unit tuple, allowing even the degree bounds, scales, formats and
supporting sets to vary across the finite family. -/
theorem simultaneous [Infinite (Residue P.ultra)] {I : Type} [Finite I]
    {Y : I → Type} [∀ i, Finite (Y i)] (M : ∀ i, Layout S (Y i))
    (T : I → Finset S) (G : ∀ i, Y i → Poly K s) (d : I → ℕ) (b : I → Fin s → K)
    (ht : ∀ i, (T i).Nonempty) (hl : ∀ i, (M i).supp ⊆ T i)
    (hf : ∀ i, G i ≠ 0) (hd : ∀ i, Degree (G i) (d i)) (hb : ∀ i j, b i j ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ u, UnitsAt v u ∧ ∀ i, value (G i) (b i) u ≠ 0 ∧
      center P.toFlexPrice (M i) (G i) (b i) - 2 * η ≤ P.real (M i) (value (G i) (b i) u) := by
  obtain ⟨l,hbox⟩ := box_filter s
  obtain ⟨a,hu,hi⟩ := representatives P.ultra
  let u (x : Fin s → ℕ) (j : Fin s) := (integers P.ultra).subtype (a (x j))
  let good (i : I) (x : Fin s → ℕ) := value (G i) (b i) (u x) ≠ 0 ∧
    center P.toFlexPrice (M i) (G i) (b i) - 2 * η ≤ P.real (M i) (value (G i) (b i) (u x))
  have hgood (i : I) : ∀ᶠ x in l, good i x := by
    by_contra hn
    have hbad : ∀ᶠ x in l, ¬ good i x := Ultrafilter.eventually_not.mpr hn
    obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((fee_tendsto (W (T i)) s (d i)).eventually_lt_const hη)).exists
    obtain ⟨g,hg⟩ := hbox (k * d i + 1) _ hbad
    let A (j : Fin s) (r : Fin (k * d i + 1)) := a (g j r)
    obtain ⟨r,hr,hle⟩ := interpolation_bound P (ht i) (hl i) (hf i) (hd i) (hb i) hk A
      (fun j => hi.comp (g j).injective)
    apply hg r
    refine ⟨hr,?_⟩
    change _ ≤ P.real (M i) (value (G i) (b i) (point P.ultra A r))
    have hz := (abs_sub_le_iff.mp (finite_grid P (ht i) (hl i) (hf i) (hd i) (hb i) hk)).2
    linarith only [hz, hle, he]
  obtain ⟨x,hx⟩ := (Filter.eventually_all.mpr hgood).exists
  exact ⟨u x, fun j => hu (x j), hx⟩

section Bridge

private theorem cyclo_sum {I : Type} (t : Finset I) (f : I → K) (h : ∀ i, Cyclo (f i)) :
    Cyclo (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Cyclo.zero : Cyclo (0 : K))
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

omit [Finite X] in
theorem power_cyclo (hc : ∀ x m, Cyclo ((F x).coeff m)) (k : ℕ) (x : Fin k → X) (m : Exp s) :
    Cyclo ((power F k x).coeff m) := by
  unfold power
  generalize (Finset.univ : Finset (Fin k)) = t
  induction t using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, MvPolynomial.coeff_one]
    split
    · exact Cyclo.root (n := 1) one_ne_zero (one_pow _)
    · exact Cyclo.zero
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, MvPolynomial.coeff_mul]
    exact cyclo_sum _ _ fun d => (hc (x i) d.1).mul (ih d.2)

variable (M : Layout Plane X) (hf : F ≠ 0) (hd : Degree F D) (hc : ∀ x m, Cyclo ((F x).coeff m))

/-- The uncharged list is independent of the weight, including at power zero. -/
def catalog (k : ℕ) : Coeffs K where
  site := Fin k → X
  finite := inferInstance
  layout := M.pow k
  idx := Active (power F k) (k * D)
  indices := inferInstance
  nz := active_nonempty (power_ne hf k) (power_degree hd k)
  table e := col (power F k) e.val
  nonzero e := e.property
  integral e x := power_cyclo hc k x (exponent e.val)
  charge _ := 0

def powers (k : ℕ) (i : (catalog M hf hd hc k).idx) (j : Fin s) : ℕ := (i.val j).val

theorem powers_le (k : ℕ) (i : (catalog M hf hd hc k).idx) (j : Fin s) :
    powers M hf hd hc k i j ≤ k * D := Nat.le_of_lt_succ (i.val j).isLt

theorem catalog_complete (k : ℕ) (m : Exp s)
    (hm : (fun x => (power F k x).coeff m) ≠ 0) :
    ∃ i : (catalog M hf hd hc k).idx, (catalog M hf hd hc k).table i =
      (fun x => (power F k x).coeff m) ∧ ∀ j, powers M hf hd hc k i j = m j := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hm
  obtain ⟨e,rfl⟩ := support_box (power_degree hd k x) (MvPolynomial.mem_support_iff.mpr hx)
  exact ⟨⟨e,hm⟩,rfl,fun _ => rfl⟩

/-- Definitionally the `weightedScores` expression in the separate limit file. -/
def weighted (R : FlexPrice Plane v) (k : ℕ) (w : Fin s → ℝ) : ℝ :=
  ({ catalog M hf hd hc k with
    charge := fun i => ∑ j, w j * (powers M hf hd hc k i j : ℝ) } : Coeffs K).score R k

theorem weighted_eq (R : FlexPrice Plane v) (k : ℕ) (w : Fin s → ℝ) :
    weighted M hf hd hc R k w = score R M F D k w := by
  rw [weighted, Coeffs.score, Finset.sup'_univ_eq_ciSup]
  rfl

variable {V : Finset Plane → ℝ} (Q : Price V v) {t₀ : Finset Plane}

/-- Input `grid` of `real_weight_grid`, for any set of realizable weights. -/
theorem grid [Infinite (Residue Q.ultra)] (ht : t₀.Nonempty) (hl : M.supp ⊆ t₀)
    {A : Set (Fin s → ℝ)} (realized : ∀ w ∈ A, ∃ b, (∀ j, b j ≠ 0) ∧ weight v b = w) :
    ∀ w ∈ A, ∃ z : ℝ, ∀ k : ℕ, 0 < k →
      |weighted M hf hd hc Q.toFlexPrice k w - z| ≤ fee (V t₀) s D k := by
  intro w hw
  obtain ⟨b,hb,rfl⟩ := realized w hw
  refine ⟨center Q.toFlexPrice M F b, fun k hk => ?_⟩
  rw [weighted_eq]
  exact finite_grid Q ht hl hf hd hb hk

end Bridge
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.inverse_row
#print axioms FLT215.Tables.GridFinite.recover
#print axioms FLT215.Tables.GridFinite.readings_nonempty
#print axioms FLT215.Tables.GridFinite.readings_bounded
#print axioms FLT215.Tables.GridFinite.finite_grid
#print axioms FLT215.Tables.GridFinite.simultaneous
#print axioms FLT215.Tables.GridFinite.catalog_complete
#print axioms FLT215.Tables.GridFinite.weighted_eq
#print axioms FLT215.Tables.GridFinite.grid
