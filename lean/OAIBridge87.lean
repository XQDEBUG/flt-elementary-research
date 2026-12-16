import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree

/-!
# Uniform replacement (8.1) implies simultaneous compression (8.7)

The only mathematical input is `Uniform81`. The proof stops at compression.
`proposition87` uses natural-number scales and lists of panel indices. The
intermediate `compression` also works for arbitrary libraries and finite
index types, exactly as in `GrammarSpec`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Filter

namespace OAIBridge87

/-! ## Hypothesis 8.1 -/

abbrev Quad (s : ℕ) (α : Type) :=
  Crossing.Label s → Crossing.Label s → Crossing.Label s → Crossing.Label s → α

def crossing (s : ℕ) : Quad s ℝ := fun a b c d =>
  if a = c ∧ b = d then 1 else 0

/-- Each term has its own `u`, `v` and proof `u + v ≤ s`. `contract` uses
the four pairs (i,b), (i,a), (j,a), (j,b), in that order. -/
def replacement {s r : ℕ} (u : Fin r → Crossing.Term s) : Quad s ℝ := fun a b c d =>
  ∑ i, (2 : ℝ) ^ (u i).e * ((u i).contract a b c d : ℝ)

def TableApprox {s : ℕ} (k : ℕ) (X Y : Quad s ℝ) : Prop :=
  ∃ (Z : Quad s ℤ) (E : Quad s ℝ), ∀ a b c d,
    X a b c d - Y a b c d = (2 : ℝ)^k * Z a b c d + E a b c d ∧
    |E a b c d| ≤ ((2 : ℝ)^k)⁻¹

theorem tableApprox_iff {s k : ℕ} {X Y : Quad s ℝ} :
    TableApprox k X Y ↔ ∀ a b c d, ∃ z : ℤ,
      |X a b c d - Y a b c d - (2 : ℝ)^k * z| ≤ ((2 : ℝ)^k)⁻¹ := by
  constructor
  · rintro ⟨Z, E, h⟩ a b c d
    refine ⟨Z a b c d, ?_⟩
    rw [(h a b c d).1, add_sub_cancel_left]
    exact (h a b c d).2
  · intro h
    choose Z hZ using h
    refine ⟨Z, fun a b c d => X a b c d - Y a b c d - (2 : ℝ)^k * Z a b c d, ?_⟩
    intro a b c d
    exact ⟨by rw [add_comm, sub_add_cancel], hZ a b c d⟩

/-- `Small B` bounds the absolute exponent by `B*s` and each of the four
integer local arrays by `2^(B*s)`. Both constants precede the width. -/
def Uniform81 : Prop :=
  ∀ R d : ℕ, 0 < R → 0 < d → ∃ B s₀ : ℕ, 0 < B ∧ 0 < s₀ ∧
    ∀ s : ℕ, s₀ ≤ s → ∃ (r : ℕ) (u : Fin r → Crossing.Term s),
      r ≤ 2^(s / d) ∧ (∀ i, (u i).Small B) ∧
      TableApprox (R*s) (crossing s) (replacement u)

theorem Uniform81.toCrossingRule (h : Uniform81) : CrossingRule := by
  intro R d hd
  by_cases hR : 0 < R
  · obtain ⟨B, s₀, _, _, hs⟩ := h R d hR hd
    refine ⟨B, eventually_atTop.mpr ⟨s₀, ?_⟩⟩
    intro s hge
    obtain ⟨r, u, hr, hu, hx⟩ := hs s hge
    exact ⟨r, u, hr, hu, tableApprox_iff.mp hx⟩
  · -- The extra precision R = 0 permits error one at every entry.
    have hzero : R = 0 := by omega
    subst R
    refine ⟨1, Eventually.of_forall fun s => ?_⟩
    refine ⟨0, Fin.elim0, Nat.zero_le _, fun i => Fin.elim0 i, ?_⟩
    intro a b c e
    refine ⟨0, ?_⟩
    by_cases he : a = c ∧ b = e
    · rw [ite_eq_left he]
      simp
    · rw [ite_eq_right he]
      simp

theorem uniform81_iff_crossingRule : Uniform81 ↔ CrossingRule := by
  refine ⟨Uniform81.toCrossingRule, ?_⟩
  intro h R d _ hd
  obtain ⟨C, hc⟩ := h R d hd
  obtain ⟨s₀, hs⟩ := eventually_atTop.mp hc
  refine ⟨C+1, s₀+1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  intro s hge
  obtain ⟨r, u, hr, hu, hx⟩ := hs s ((Nat.le_succ _).trans hge)
  refine ⟨r, u, hr, ?_, tableApprox_iff.mpr hx⟩
  intro i
  have hw : C*s ≤ (C+1)*s := Nat.mul_le_mul_right s (Nat.le_succ C)
  have hp : (2 : ℤ)^(C*s) ≤ 2^((C+1)*s) := pow_le_pow_right₀ (by decide) hw
  obtain ⟨he, h₁, h₂, h₃, h₄⟩ := hu i
  exact ⟨he.trans (by exact_mod_cast hw), fun x a b => (h₁ x a b).trans hp,
    fun x a b => (h₂ x a b).trans hp, fun x a b => (h₃ x a b).trans hp,
    fun x a b => (h₄ x a b).trans hp⟩

/-! ## Forward assembly -/

/-- `PatchFinish` chooses M = 12000*K + 3 internally. `PatchRule` exports
an existential M and `Piece` exports connectivity and the ordered disk law. -/
theorem patch (h : Uniform81) : PatchRule :=
  CrossingImpliesPatch.assemblyStep h.toCrossingRule

/-- The fixed-parameter separator uses Q = 2*a, b = 4*Q and
K = 1025^(4096*b)*(4*Q+1). The assembly needs existence of a constant
K for each rate. None of the output bounds in 8.7 depend on its formula. -/
theorem compression (h : Uniform81) : HasCompression := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have assemble := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  exact assemble (patch h)

/-! ## The original scale quantifier -/

def B (T i : ℕ) : ℕ := 2^(i*T)
def N (T : ℕ) : ℕ := 2^(B T 1000000)
def D (T : ℕ) : ℕ := (N T)^2
def U (T z : ℕ) : ℕ := N T * B T z
def Q (T z : ℕ) : ℕ := U T z * B T 1

/-- The extra side conditions of `Scale` hold on a full tail of the naturals.
Use the linear-versus-exponential estimate from the patch proof at d = f+1. -/
private theorem large_powers (f : ℕ) :
    ∀ᶠ T : ℕ in atTop, f < T ∧ T^f < B T 1 := by
  filter_upwards [eventually_ge_atTop (f+1), Patch.eventually_exp 1 0 (f+1) (Nat.succ_pos _)]
    with T hT h
  have hw : T ≤ 2^(T/(f+1)) := by simpa using h
  have hd : 0 < T/(f+1) := Nat.div_pos hT (Nat.succ_pos _)
  have he : T/(f+1)*f < T := by
    have hm := Nat.div_mul_le_self T (f+1)
    rw [Nat.mul_succ] at hm
    omega
  refine ⟨hT, (Nat.pow_le_pow_left hw f).trans_lt ?_⟩
  rw [← Nat.pow_mul, B, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) he

private def scaleAt (T : ℕ) (h : horizon < T ∧ T^horizon < B T 1) : Scale where
  T := T
  B := B T
  B_eq _ := rfl
  far := horizon
  far_large := le_rfl
  T_large := h.1
  T_small := h.2

/-! ## The panel and row conditions of 8.6 -/

section Faces

open Map.Euler

variable {V : Type} [Fintype V] {b : ℕ} (G : Map V) (t : V → Option (Fin b))

private def mark (d : Dart V) := if d.2 = 0 then t d.1 else none

private def key (d : Dart V) : Fin (2 * Fintype.card (Dart V)) :=
  ⟨(Fintype.equivFin (Dart V) d).val +
    (if mark t d = none then Fintype.card (Dart V) else 0), by
      have := (Fintype.equivFin (Dart V) d).isLt
      split <;> omega⟩

/-- Follow rotation after the edge involution. Marked darts have priority
so a run stops at the next terminal, or uses the minimum on an unmarked face. -/
def faceRuns : Runs (Dart V) (2 * Fintype.card (Dart V)) b where
  perm := face G
  mark := mark t
  key := key t
  inj := by
    intro d e h
    have he := congrArg Fin.val h
    simp only [key] at he
    have hd := (Fintype.equivFin (Dart V) d).isLt
    have he' := (Fintype.equivFin (Dart V) e).isLt
    apply (Fintype.equivFin (Dart V)).injective
    apply Fin.ext
    split_ifs at he <;> omega
  priority := by
    intro d e hd he
    simp only [Fin.le_def, key, ite_eq_right hd, ite_eq_left he, Nat.add_zero]
    exact (Fintype.equivFin (Dart V) d).isLt.le.trans (Nat.le_add_left ..)

variable [NeZero b]

/-- On the one marked face, cutting at the b marks replaces one face by b
runs. The two counts in the equality are thus f+b-1 and e+b. The equality
is v+f=e+2, and `Ordered` checks the next terminal cyclically. -/
def FaceTests : Prop :=
  let r := faceRuns G t
  (Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1) ∧
  r.Ordered

theorem panel_iff_faces :
    G.Panel t ↔ G.Preconn ∧ (∀ i, ∃! v, t v = some i) ∧
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ FaceTests G t := by
  have aux (hc : G.Preconn) (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ FaceTests G t := by
    have hi : Function.Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := hc, t := fun i => (f i,0)
      inj := fun _ _ e => hi (congrArg Prod.fst e)
      fixed := fun i => stub _ (by simp [hf]) }
    apply n.criterion_runs (faceRuns G t) rfl
    rintro ⟨v,p⟩ i
    have hmark : (faceRuns G t).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
      simp [faceRuns, mark]
    rw [hmark]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩,
      by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.preconn, h.each, h.stub,
      (aux h.preconn h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨hc, he, hs, ht⟩
    exact ⟨hc, he, hs, fun f hf => (aux hc he hs f hf).mpr ht⟩

end Faces

/-- No bits, acceptance, or nonzero weights are assumed. Uniqueness refers
to every matching on a fixed enumeration of the multiset occurrences. -/
def Strong {b : ℕ} {Δ : Type} (L : Kit b Δ) : Prop :=
  ∀ m : Multiset L.R, m ≠ 0 → Bal L.sock m → L.roots m ≤ 1 →
    L.roots m = 1 ∧ m.Nodup ∧ (sockets L.sock m).Nodup ∧
    ∀ {V : Type} [Finite V] (f : V → L.R), Multiset.tab f = m →
      ∃ G : Map V, G.Match (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) ∧
        ∀ H : Map V, H.Match (onPorts L.sock f) → H = G

theorem strong {b : ℕ} {Δ : Type} (L : Kit b Δ) : Strong L := by
  intro m hne hb hr
  obtain ⟨x, hx, _⟩ := Knit.existsUnique_valid (L := L.toKnit) hb hr hne
  refine ⟨hx.roots, hx.nodup, ?_, ?_⟩
  · obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab m
    rw [← hf, sockets_tab, Multiset.nodup_tab]
    exact hx.sock_inj hf
  · intro V _ f hf
    obtain ⟨G, hm⟩ := hx.exists_match hf
    obtain ⟨hi, hp⟩ := hx.sound hf hm
    exact ⟨G, hm, hp, fun _ h => h.unique hm hi⟩

/-! ## Proposition 8.7, with the individual bounds and accepted sum exposed -/

section Products

variable {I Δ : Type} [Fintype I] {b : I → ℕ}
    (L : ∀ i, Kit (b i) Δ) (g : CostGate Δ)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)

def totalCharge (c : ∀ i, (L i).Cfg (x i)) : Δ → ℤ :=
  ∑ i, ((c i).rows.map (L i).charge).sum

open Classical in
/-- A configuration consists only of its row multiset and a validity proof.
Each accepted tuple contributes once, with a single shared exponent shift. -/
def acceptedSum : ℝ :=
  ∑ c ∈ (Finset.univ : Finset (∀ i, (L i).Cfg (x i))) with
      (∀ d, totalCharge L x c d + g.slope d * j ≤ g.limit d),
    (2 : ℝ) ^ (j + totalCharge L x c g.τ) *
      ((∏ i, ((c i).rows.map (L i).wt).prod : ℤ) : ℝ)

theorem acceptedSum_eq : acceptedSum L g x j = bundleValue L g x j := by
  unfold acceptedSum
  rw [Finset.sum_filter]
  rfl

end Products

structure Evaluation (T z : ℕ) {I Δ : Type} [Fintype I] {b : I → ℕ}
    (S : ∀ i, Slab (b i)) (g : CostGate Δ) (L : ∀ i, Kit (b i) Δ)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : Prop where
  bounds (c : ∀ i, (L i).Cfg (x i)) :
    (∀ d, totalCharge L x c d + g.slope d * j ≤ g.limit d) →
      (∑ i, (c i).rows.card ≤ Q T z) ∧
      -(D T : ℤ) ≤ j + totalCharge L x c g.τ ∧ j + totalCharge L x c g.τ ≤ 0
  comparison : ∃ k : ℤ,
    |(2 : ℝ)^j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) - acceptedSum L g x j - 2*k| ≤
      ((2 : ℝ)^(Q T z))⁻¹

/-- The entire library is fixed before the list, the strings and j are chosen.
`g.τ : Δ` witnesses nonemptiness. The list positions have type `Fin a.length`. -/
structure Conclusion87 (T z t : ℕ) {A Δ : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) (g : CostGate Δ) (L : ∀ a, Kit (b a) Δ) : Prop where
  nonemptyCoordinates : Nonempty Δ
  finiteCoordinates : Finite Δ
  dimension : Nat.card Δ ≤ B T 1
  slope (d : Δ) : |g.slope d| ≤ 1
  threshold (d : Δ) : |g.limit d| ≤ (D T : ℤ)
  charge (a : A) (r : (L a).R) (d : Δ) : |(L a).charge r d| ≤ 2^(B T 1)
  weight (a : A) (r : (L a).R) : |(L a).wt r| ≤ 1
  signed (a : A) (r : (L a).R) : (L a).wt r = -1 ∨ (L a).wt r = 0 ∨ (L a).wt r = 1
  finiteRows (a : A) : Finite (L a).R
  rows (a : A) : Nat.card (L a).R ≤ 2^(B T (t+100))
  finiteLetters (a : A) : Finite (L a).K
  letters (a : A) : Nat.card (L a).K ≤ 2^(B T (t+100))
  sound (a : A) : Strong (L a)
  evaluate (a : List A) (ha : ∑ i, b (a.get i) ≤ U T z)
      (x : ∀ i, Fin (b (a.get i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Evaluation T z (I := Fin a.length) (b := fun i => b (a.get i))
      (fun i => S (a.get i)) g (fun i => L (a.get i)) x j

theorem proposition87 (h : Uniform81) :
    ∀ p z t : ℕ, 100 ≤ t → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ {A : Type} [Finite A] {b : A → ℕ} (S : ∀ a, Slab (b a)),
        (∀ a, 0 < b a) → (∀ a, (S a).Small (B T p) (B T t)) →
        ∃ (Δ : Type) (g : CostGate Δ) (L : ∀ a, Kit (b a) Δ),
          Conclusion87 T z t S g L := by
  intro p z t ht
  obtain ⟨T₁, hc⟩ := compression h p z t ht
  obtain ⟨T₂, hg⟩ := eventually_atTop.mp (large_powers horizon)
  refine ⟨max T₁ T₂, ?_⟩
  intro T hT A _ b S hb hS
  let s := scaleAt T (hg T ((le_max_right T₁ T₂).trans hT))
  have hs : T₁ ≤ s.T := (le_max_left T₁ T₂).trans hT
  obtain ⟨C⟩ := hc s hs S hb hS
  refine ⟨C.D, C.costGate, C.kit, ?_⟩
  refine {
    nonemptyCoordinates := ⟨C.costGate.τ⟩
    finiteCoordinates := C.finite
    dimension := C.dim
    slope := C.slope
    threshold := C.limit
    charge := fun a => (C.tiny a).charge
    weight := fun a => (C.kit a).cheap
    signed := fun a r => by
      obtain ⟨lo, hi⟩ := abs_le.mp ((C.kit a).cheap r)
      omega
    finiteRows := fun a => (C.kit a).toKnit.finite
    rows := fun a => (C.tiny a).records
    finiteLetters := fun a => (C.tiny a).finiteKey
    letters := fun a => (C.tiny a).alphabet
    sound := fun a => strong (C.kit a)
    evaluate := ?_ }
  intro a ha x j hj
  refine ⟨fun c hc' => C.bounds a.get ha x j hj c hc', ?_⟩
  rw [acceptedSum_eq]
  exact C.near a.get ha x j hj

namespace Conclusion87

variable {T z t : ℕ} {A Δ : Type} {b : A → ℕ}
    {S : ∀ a, Slab (b a)} {g : CostGate Δ} {L : ∀ a, Kit (b a) Δ}
    (h : Conclusion87 T z t S g L)

include h

open Classical in
/-- The empty family of configurations has exactly one tuple. Its cost is
zero, but the gate still sees j. In particular j below -D forces rejection. -/
theorem empty (j : ℤ) (hj : j ≤ 0) :
    ((∀ d, g.slope d * j ≤ g.limit d) → -(D T : ℤ) ≤ j ∧ j ≤ 0) ∧
    Near (err (Q T z)) ((2 : ℝ)^j)
      (if ∀ d, g.slope d * j ≤ g.limit d then (2 : ℝ)^j else 0) := by
  let a : Fin 0 → A := ([] : List A).get
  let x : ∀ i, Fin (b (a i)) → Bool := fun i => Fin.elim0 i
  let c : ∀ i, (L (a i)).Cfg (x i) := fun i => Fin.elim0 i
  let : Subsingleton (∀ i, (L (a i)).Cfg (x i)) :=
    ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
  have ev : Evaluation T z (fun i => S (a i)) g (fun i => L (a i)) x j :=
    h.evaluate [] (by simp) x j hj
  constructor
  · intro ok
    have hb := ev.bounds c
    have hz : totalCharge (fun i => L (a i)) x c = 0 := by simp [totalCharge]
    rw [hz] at hb
    simpa using (hb (by simpa using ok)).2
  · have he := ev.comparison
    rw [acceptedSum, Finset.sum_filter] at he
    erw [Fintype.sum_subsingleton _ c] at he
    simpa [Near, err, totalCharge] using he

/-- Rejection at j = 0 would put 1 within strictly less than 1 of an even integer. -/
theorem threshold_nonneg : ∀ d, 0 ≤ g.limit d := by
  classical
  have hq : 0 < Q T z := by
    unfold Q U N B
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  have hn := (h.empty 0 le_rfl).2
  by_contra hneg
  have hr : ¬ ∀ d, g.slope d * 0 ≤ g.limit d := by simpa using hneg
  rw [ite_eq_right hr, zpow_zero] at hn
  have he : err (Q T z) < 1 := (err_strictAnti hq).trans_eq err_zero
  exact he.not_ge (hn.diag (by simp))

theorem empty_rejected {j : ℤ} (hj : j < -(D T : ℤ)) :
    ¬ ∀ d, g.slope d * j ≤ g.limit d := by
  have h0 : j ≤ 0 := by omega
  exact fun ha => hj.not_ge ((h.empty j h0).1 ha).1

end Conclusion87

end OAIBridge87

#print axioms OAIBridge87.uniform81_iff_crossingRule
#print axioms OAIBridge87.patch
#print axioms OAIBridge87.compression
#print axioms OAIBridge87.panel_iff_faces
#print axioms OAIBridge87.strong
#print axioms OAIBridge87.proposition87
#print axioms OAIBridge87.Conclusion87.empty
#print axioms OAIBridge87.Conclusion87.threshold_nonneg
#print axioms OAIBridge87.Conclusion87.empty_rejected
