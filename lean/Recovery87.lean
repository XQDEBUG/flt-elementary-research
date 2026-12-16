import Std

/-!
Section 8.7, "Why independent choices really give multisets".
Fix the old certified structure. Its blocks index the fibres below. Inherited
leg letters are disjoint from the internal letters, so reversal of internal
slots can be checked separately in each fibre (block, choice index).
-/

namespace Recovery87

/-- A port identifies an occurrence, including its vertex and local port number. -/
inductive Walk {V P : Type} (owner : P → V) (rev : P → P) (start : V) : V → Prop where
  | refl : Walk owner rev start start
  | step (d : P) : Walk owner rev start (owner d) → Walk owner rev start (owner (rev d))

/-- Every actual choice has a vertex, even when it has no internal ports. -/
structure Piece where
  Vertex : Type
  Port : Type
  portEq : DecidableEq Port
  owner : Port → Vertex
  rev : Port → Port
  invol : ∀ d, rev (rev d) = d
  base : Vertex
  connected : ∀ v w, Walk owner rev v w

namespace Piece

variable (G : Piece)

/-- With the common index f suppressed, only port d can emit ((f,d),(f,e)). -/
def slotCount (m : G.Vertex → Nat) (d e : G.Port) : Nat :=
  letI := G.portEq
  if G.rev d = e then m (G.owner d) else 0

def SlotBalanced (m : G.Vertex → Nat) : Prop :=
  ∀ d e, G.slotCount m d e = G.slotCount m e d

theorem edge_eq (m : G.Vertex → Nat) (h : G.SlotBalanced m) (d : G.Port) :
    m (G.owner d) = m (G.owner (G.rev d)) := by
  simpa [slotCount, G.invol] using h d (G.rev d)

theorem multiplicity_constant (m : G.Vertex → Nat) (h : G.SlotBalanced m)
    (v w : G.Vertex) : m v = m w := by
  have path := G.connected v w
  induction path with
  | refl => rfl
  | step d _ ih => exact ih.trans (G.edge_eq m h d)

theorem balanced_const (n : Nat) : G.SlotBalanced (fun _ => n) := by
  intro d e
  letI := G.portEq
  by_cases he : G.rev d = e
  · subst e
    simp [slotCount, G.invol]
  · have hd : G.rev e ≠ d := by
      intro hd
      exact he (by rw [← hd, G.invol])
    simp [slotCount, he, hd]

end Piece

private theorem zero_of_sum_zero {I : Type} (n : I → Nat) (xs : List I)
    (h : (xs.map n).sum = 0) : ∀ j ∈ xs, n j = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    intro j hj
    rcases List.mem_cons.mp hj with hj | hj
    · rw [hj]
      omega
    · exact ih (by omega) j hj

/-- Extract the unique occupied index without a default element of I. -/
private def pickOne {I : Type} (n : I → Nat) :
    (xs : List I) → (xs.map n).sum = 1 →
      {i : I // n i = 1 ∧ ∀ j ∈ xs, j ≠ i → n j = 0}
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons] at h
    exact if hx : n x = 0 then
      let p := pickOne n xs (by omega)
      ⟨p.val, p.property.1, by
        intro j hj hne
        rcases List.mem_cons.mp hj with hj | hj
        · exact hj.symm ▸ hx
        · exact p.property.2 j hj hne⟩
    else
      ⟨x, by omega, by
        intro j hj hne
        exact zero_of_sum_zero n xs (by omega) j ((List.mem_cons.mp hj).resolve_left hne)⟩

private def indicator {I : Type} [DecidableEq I] (i j : I) : Nat :=
  if j = i then 1 else 0

private theorem sum_indicator {I : Type} [DecidableEq I] (i : I) (xs : List I)
    (nd : xs.Nodup) : (xs.map (indicator i)).sum = if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, ih ht]
    by_cases he : x = i
    · subst x
      simp [indicator, hx]
    · simp [indicator, he, Ne.symm he]

/-- The enumeration is over indices. The map to pieces may repeat arbitrarily. -/
structure Table (B : Type) where
  Index : B → Type
  indexEq : ∀ b, DecidableEq (Index b)
  indices : ∀ b, List (Index b)
  nodup : ∀ b, (indices b).Nodup
  covers : ∀ b (i : Index b), i ∈ indices b
  piece : ∀ b, Index b → Piece

namespace Table

variable {B : Type} (T : Table B)

abbrev Selection := (b : B) → T.Index b
abbrev Rows := (b : B) → (i : T.Index b) → (T.piece b i).Vertex → Nat

def Balanced (m : T.Rows) : Prop :=
  ∀ b i, (T.piece b i).SlotBalanced (m b i)

def copies (m : T.Rows) (b : B) (i : T.Index b) : Nat :=
  m b i (T.piece b i).base

theorem multiplicity_eq_copies (m : T.Rows) (h : T.Balanced m)
    (b : B) (i : T.Index b) (v : (T.piece b i).Vertex) :
    m b i v = T.copies m b i :=
  (T.piece b i).multiplicity_constant (m b i) (h b i) v (T.piece b i).base

/-- Each whole copy contributes once, regardless of its number of vertices. -/
def project (m : T.Rows) (b : B) : Nat :=
  ((T.indices b).map (T.copies m b)).sum

theorem project_empty (m : T.Rows) (b : B) (empty : T.Index b → False) :
    T.project m b = 0 := by
  unfold project
  cases T.indices b with
  | nil => simp
  | cons i _ => exact False.elim (empty i)

abbrev Config := {m : T.Rows // T.Balanced m ∧ ∀ b, T.project m b = 1}

def build (s : T.Selection) : T.Config := by
  let count := fun b => @indicator _ (T.indexEq b) (s b)
  refine ⟨fun b i _ => count b i, fun b i => (T.piece b i).balanced_const (count b i), ?_⟩
  intro b
  letI := T.indexEq b
  exact (sum_indicator (s b) (T.indices b) (T.nodup b)).trans (ite_eq_left (T.covers b (s b)))

def recover (m : T.Config) : T.Selection :=
  fun b => (pickOne (T.copies m.val b) (T.indices b) (m.property.2 b)).val

theorem recover_spec (m : T.Config) (b : B) :
    T.copies m.val b (T.recover m b) = 1 ∧
    ∀ i, i ≠ T.recover m b → T.copies m.val b i = 0 := by
  let p := pickOne (T.copies m.val b) (T.indices b) (m.property.2 b)
  exact ⟨p.property.1, fun i hi => p.property.2 i (T.covers b i) hi⟩

theorem recover_build (s : T.Selection) : T.recover (T.build s) = s := by
  funext b
  letI := T.indexEq b
  have h := (T.recover_spec (T.build s) b).1
  change indicator (s b) (T.recover (T.build s) b) = 1 at h
  by_cases hi : T.recover (T.build s) b = s b
  · exact hi
  · simp [indicator, hi] at h

theorem build_recover (m : T.Config) : T.build (T.recover m) = m := by
  apply Subtype.ext
  funext b i v
  letI := T.indexEq b
  have h := T.recover_spec m b
  change indicator (T.recover m b) i = m.val b i v
  rw [T.multiplicity_eq_copies m.val m.property.1 b i v]
  by_cases hi : i = T.recover m b
  · rw [hi, h.1]
    simp [indicator]
  · simp [indicator, hi, h.2 i hi]

/-- This also separates choices having identical numerical data. -/
theorem build_ne_of_index_ne (s t : T.Selection) (b : B) (hne : s b ≠ t b) :
    T.build s ≠ T.build t := by
  intro h
  have he := congrArg T.recover h
  rw [T.recover_build, T.recover_build] at he
  exact hne (congrFun he b)

theorem empty_index (b : B) (empty : T.Index b → False) :
    (T.Selection → False) ∧ (T.Config → False) :=
  ⟨fun s => empty (s b), fun m => empty (T.recover m b)⟩

end Table
end Recovery87

#print axioms Recovery87.Piece.multiplicity_constant
#print axioms Recovery87.Table.recover_build
#print axioms Recovery87.Table.build_recover
#print axioms Recovery87.Table.empty_index
