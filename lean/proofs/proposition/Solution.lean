-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.Combinatorics.Permutation.Cayley.Song1221

open D5.S3.Combinatorics.Permutation.Cayley

private theorem reinsertion_at_fixed_length {p s n k : ℕ} (h : p + s = n) (hs : 0 < s)
    (x : Song1221.Parts p s k hs) (i : Fin (p + s)) :
    let fiber : {w : Song1221.AvoidRank n (k + 1) //
        (Song1212.minSlots w.val.val).card = s} ≃ Song1221.Parts p s k hs :=
      h ▸ Song1221.minimumFiberEquiv hs
    (fiber.symm x).val.val.val (Fin.cast h i) = song1221Insert x.val.2 x.val.1.val.val i := by
  subst n
  rfl

private theorem natural_deletion : song1221NaturalDeletion := by
  refine ⟨Song1221.decomposeOn, ?_, ?_⟩
  · intro X _ _ k q i
    dsimp only
    let h := Nat.sub_add_cancel (Nat.le_of_lt_succ q.1.val.isLt)
    let labels := Fintype.orderIsoFinOfCardEq X rfl
    have he : (Fin.castOrderIso h).trans labels = Fintype.orderIsoFinOfCardEq X h.symm :=
      Subsingleton.elim _ _
    change (Song1221.decompose.symm q).val.val
      (labels.symm (Fintype.orderIsoFinOfCardEq X h.symm i)) = _
    rw [← he, OrderIso.trans_apply, OrderIso.symm_apply_apply]
    exact reinsertion_at_fixed_length h q.1.prop q.2 i
  · intro X Y _ _ _ _ e k w
    exact Song1221.decompose_natural e k w

theorem wishpool_solution : wishpool_target_prop :=
  ⟨natural_deletion, Song1221.result.{0, 0}.2⟩
