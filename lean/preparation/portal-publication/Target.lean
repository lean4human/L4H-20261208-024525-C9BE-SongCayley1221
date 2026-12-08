import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Hom.PowersetCard
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.SetTheory.Cardinal.Finite

open scoped BigOperators


/-- A scattered occurrence has two equal smaller outer letters and two equal larger inner letters. -/
def song1221Avoids {X A : Type*} [LT X] [LT A] (w : X → A) : Prop :=
  ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w d ∧ w b = w c ∧ w a < w b

abbrev Song1221AvoidOn (X : Type*) [LinearOrder X] (k : ℕ) :=
  {w : {f : X → Fin k // Function.Surjective f} // song1221Avoids w.val}

abbrev Song1221AvoidRank (n k : ℕ) := Song1221AvoidOn (Fin n) k

/-- A mask records the positions occupied by new minima. -/
abbrev Song1221Mask (p s : ℕ) := Set.powersetCard (Fin (p + s)) s

noncomputable def song1221MinPosition {p s : ℕ} (m : Song1221Mask p s) : Fin s ↪o Fin (p + s) :=
  Set.powersetCard.ofFinEmbEquiv.symm m

noncomputable def song1221OldOrder {p s : ℕ} (m : Song1221Mask p s) :
    Fin p ≃o (m.valᶜ : Finset (Fin (p + s))) :=
  (Fin.castOrderIso (show m.valᶜ.card = p by
    rw [Finset.card_compl, Fintype.card_fin, m.prop]
    omega).symm).trans (m.valᶜ.orderIsoOfFin rfl)

noncomputable def song1221OldPosition {p s : ℕ} (m : Song1221Mask p s) :
    Fin p ↪o Fin (p + s) :=
  OrderEmbedding.ofStrictMono (fun i => (song1221OldOrder m i).val)
    (fun _ _ h => (song1221OldOrder m).strictMono h)

/-- The gap is the number of old letters before the given minimum. -/
noncomputable def song1221Gap {p s : ℕ} (m : Song1221Mask p s) (a : Fin s) : ℕ :=
  (song1221MinPosition m a).val - a.val

noncomputable def song1221Insert {p s k : ℕ} (m : Song1221Mask p s) (w : Fin p → Fin k)
    (i : Fin (p + s)) : Fin (k + 1) :=
  if hi : i ∈ m.val then 0 else
    (w ((song1221OldOrder m).symm ⟨i, Finset.mem_compl.mpr hi⟩)).succ

def song1221First {s : ℕ} (hs : 0 < s) : Fin s := ⟨0, hs⟩

def song1221Last {s : ℕ} (hs : 0 < s) : Fin s := ⟨s - 1, by omega⟩

noncomputable def song1221Admissible {p s k : ℕ} (h : 0 < s) (m : Song1221Mask p s)
    (w : Fin p → Fin k) : Prop :=
  Set.InjOn w {i | song1221Gap m (song1221First h) ≤ i.val ∧
    i.val < song1221Gap m (song1221Last h)}

abbrev Song1221Positive (n : ℕ) := {s : Fin (n + 1) // 0 < s.val}

abbrev Song1221Parts (p s k : ℕ) (h : 0 < s) :=
  {x : Song1221AvoidRank p k × Song1221Mask p s // song1221Admissible h x.2 x.1.val.val}

abbrev Song1221Decomposition (n k : ℕ) :=
  Σ s : Song1221Positive n, Song1221Parts (n - s.val.val) s.val.val k s.prop

def song1221Relabel {X Y : Type*} [LinearOrder X] [LinearOrder Y] {k : ℕ}
    (e : X ≃o Y) (w : Song1221AvoidOn X k) : Song1221AvoidOn Y k :=
  ⟨⟨w.val.val ∘ e.symm, w.val.prop.comp e.symm.surjective⟩, by
    rintro ⟨a, b, c, d, hab, hbc, hcd, he₁, he₂, hlt⟩
    exact w.prop ⟨e.symm a, e.symm b, e.symm c, e.symm d,
      e.symm.strictMono hab, e.symm.strictMono hbc, e.symm.strictMono hcd, he₁, he₂, hlt⟩⟩

/-- The largest one-based left endpoint of an equal pair before a cut, with default zero. -/
noncomputable def song1221B {n : ℕ} {A : Type*} (w : Fin n → A) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, i < j ∧ j.val < t ∧ w i = w j).sup fun i => i.val + 1

noncomputable def song1221Seen {p s : ℕ} (m : Song1221Mask p s) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin s => (song1221MinPosition m a).val < t).card

noncomputable def song1221Penultimate {p s : ℕ} (m : Song1221Mask p s) (t : ℕ) : ℕ :=
  if h : 2 ≤ song1221Seen m t then
    (song1221MinPosition m ⟨song1221Seen m t - 2, by
      have hle : song1221Seen m t ≤ s := by
        simpa only [song1221Seen, Fintype.card_fin] using Finset.card_le_univ
          (Finset.univ.filter fun a : Fin s => (song1221MinPosition m a).val < t)
      omega⟩).val + 1
  else 0

noncomputable def song1221Relocate {p s : ℕ} (m : Song1221Mask p s) (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x ≤ p then (song1221OldPosition m ⟨x - 1, by omega⟩).val + 1 else 0

noncomputable def song1221OldCut {p s : ℕ} (m : Song1221Mask p s) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin p => (song1221OldPosition m i).val < t).card

noncomputable def song1221Transition {p s : ℕ} (m : Song1221Mask p s) (d : ℕ → ℕ) (t : ℕ) : ℕ :=
  max (song1221Relocate m (d (song1221OldCut m t))) (song1221Penultimate m t)

/-- A profile has cuts zero through n and is extended by zero at larger indices. -/
def Song1221Profile (n : ℕ) :=
  {d : ℕ → ℕ // (∀ t, d t ≤ n) ∧ ∀ t, n < t → d t = 0}

instance {n : ℕ} : Finite (Song1221Profile n) := by
  let f (d : Song1221Profile n) (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨d.val i.val, Nat.lt_succ_of_le (d.prop.1 i.val)⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext t
  by_cases ht : t < n + 1
  · exact congrArg Fin.val (congrFun h ⟨t, ht⟩)
  · rw [x.prop.2 t (by omega), y.prop.2 t (by omega)]

noncomputable instance {n : ℕ} : Fintype (Song1221Profile n) := Fintype.ofFinite _

noncomputable def song1221State {n : ℕ} {A : Type*} (w : Fin n → A) : Song1221Profile n :=
  ⟨fun t => if t ≤ n then song1221B w t else 0, by
    constructor
    · intro t
      change (if t ≤ n then song1221B w t else 0) ≤ n
      split
      · classical
        unfold song1221B
        exact Finset.sup_le fun i _ => i.isLt
      · exact Nat.zero_le _
    · intro t ht
      simp [Nat.not_le_of_gt ht]⟩

abbrev Song1221Eligible {n : ℕ} (s : Song1221Positive n)
    (e : Song1221Profile (n - s.val.val)) (d : Song1221Profile n) :=
  {m : Song1221Mask (n - s.val.val) s.val.val //
    e.val (song1221Gap m (song1221Last s.prop)) ≤ song1221Gap m (song1221First s.prop) ∧
    ∀ t : Fin (n + 1), song1221Transition m e.val t.val = d.val t.val}

abbrev Song1221Fiber {n : ℕ} (k : ℕ) (d : Song1221Profile n) :=
  {w : Song1221AvoidRank n k // song1221State w.val.val = d}

/-- Rank zero contributes one empty word. Each later rank uses the legal transitions. -/
noncomputable def song1221Weight : (n k : ℕ) → Song1221Profile n → ℕ :=
  fun n k => Nat.rec
    (motive := fun _ => (j : ℕ) → Song1221Profile j → ℕ)
    (fun j _ => if j = 0 then 1 else 0)
    (fun _ prev j d => ∑ s : Song1221Positive j, ∑ e : Song1221Profile (j - s.val.val),
      prev (j - s.val.val) e * Nat.card (Song1221Eligible s e d)) k n

noncomputable def song1221RankCount (n k : ℕ) : ℕ :=
  ∑ d : Song1221Profile n, song1221Weight n k d

noncomputable def song1221RankedEGF : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k ((song1221RankCount n k : ℚ) / (n.factorial : ℚ))

noncomputable def song1221EGF : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 1) song1221RankedEGF

/-- A natural minimum-deletion equivalence, specified by its reinsertion map. -/
noncomputable def song1221NaturalDeletion : Prop :=
  ∃ delete : ∀ (X : Type) [LinearOrder X] [Fintype X] (k : ℕ),
      Song1221AvoidOn X (k + 1) ≃ Song1221Decomposition (Fintype.card X) k,
    (∀ (X : Type) [LinearOrder X] [Fintype X] (k : ℕ)
        (q : Song1221Decomposition (Fintype.card X) k)
        (i : Fin (Fintype.card X - q.1.val.val + q.1.val.val)),
      let h := Nat.sub_add_cancel (Nat.le_of_lt_succ q.1.val.isLt)
      ((delete X k).symm q).val.val (Fintype.orderIsoFinOfCardEq X h.symm i) =
        song1221Insert q.2.val.2 q.2.val.1.val.val i) ∧
    (∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] [Fintype X] [Fintype Y]
        (e : X ≃o Y) (k : ℕ) (w : Song1221AvoidOn X (k + 1)),
      delete Y k (song1221Relabel e w) =
        Equiv.cast (congrArg (fun n => Song1221Decomposition n k) (Fintype.card_congr e.toEquiv))
          (delete X k w))

def wishpool_target_prop : Prop :=
    song1221NaturalDeletion ∧
    (∀ {p s k : ℕ} (hs : 0 < s) (m : Song1221Mask p s) (v : Fin p → Fin k),
      song1221Avoids (song1221Insert m v) ↔ song1221Avoids v ∧
        song1221B v (song1221Gap m (song1221Last hs)) ≤ song1221Gap m (song1221First hs)) ∧
    (∀ {p s k : ℕ} (m : Song1221Mask p s) (v : Fin p → Fin k) {t : ℕ}, t ≤ p + s →
      song1221B (song1221Insert m v) t =
        max (song1221Relocate m (song1221B v (t - song1221Seen m t))) (song1221Penultimate m t)) ∧
    (∀ (n k : ℕ) (d : Song1221Profile n),
      Nat.card (Song1221Fiber (k + 1) d) =
        ∑ s : Song1221Positive n, ∑ e : Song1221Profile (n - s.val.val),
          Nat.card (Song1221Fiber k e) * Nat.card (Song1221Eligible s e d)) ∧
    (∀ (n k : ℕ) (d : Song1221Profile n), song1221Weight n k d = Nat.card (Song1221Fiber k d)) ∧
    (∀ n k : ℕ, (PowerSeries.coeff n song1221RankedEGF).coeff k =
      (Nat.card (Song1221AvoidRank n k) : ℚ) / (n.factorial : ℚ)) ∧
    (∀ n : ℕ, PowerSeries.coeff n song1221EGF =
      (Nat.card (Σ k : Fin (n + 1), Song1221AvoidRank n k.val) : ℚ) / (n.factorial : ℚ))
