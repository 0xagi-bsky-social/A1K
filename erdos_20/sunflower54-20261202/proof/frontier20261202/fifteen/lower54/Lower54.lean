import Extension
import LowerMeaning
import Mathlib.Data.Fintype.Fin

namespace FourSetEndpoint

open VerifiedWitness

/-- The subset represented by the low eighteen bits of a natural number. -/
def rowOfMask (n : Nat) : Row (Fin 18) :=
  Finset.univ.filter (fun i : Fin 18 => n.testBit i.val)

private theorem rowOfMask_and (a b : Nat) :
    rowOfMask (a &&& b) = rowOfMask a ∩ rowOfMask b := by
  ext i
  simp [rowOfMask, Nat.testBit_and]

private theorem mask_injective {a b : Nat} (ha : a < 2^18) (hb : b < 2^18)
    (h : rowOfMask a = rowOfMask b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 18
  · apply Bool.eq_iff_iff.mpr
    simpa [rowOfMask] using Finset.ext_iff.mp h (⟨i,hi⟩ : Fin 18)
  · have hp : 2^18 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]

private theorem acceptable_excludes {a b c : Nat} (ha : a < 2^18) (hb : b < 2^18)
    (safe : acceptable a b c = true) : ¬ Delta (rowOfMask a) (rowOfMask b) (rowOfMask c) := by
  intro ⟨x,y⟩
  rw [← rowOfMask_and, ← rowOfMask_and] at x y
  have ab := mask_injective (lt_of_le_of_lt Nat.and_le_left ha) (lt_of_le_of_lt Nat.and_le_left ha) x
  have bc := mask_injective (lt_of_le_of_lt Nat.and_le_left ha) (lt_of_le_of_lt Nat.and_le_left hb) y
  simp [acceptable,ab,bc] at safe

private theorem either_order {r : Nat → Nat → Prop} {xs : List Nat} (h : xs.Pairwise r)
    {b c : Nat} (hb : b ∈ xs) (hc : c ∈ xs) (different : b ≠ c) : r b c ∨ r c b := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hb with b'|hb
    · subst b
      rcases List.mem_cons.mp hc with c'|hc
      · exact (different c'.symm).elim
      · exact Or.inl (first _ hc)
    · rcases List.mem_cons.mp hc with c'|hc
      · subst c
        exact Or.inr (first _ hb)
      · exact ih rest hb hc

private theorem decode_free (xs : List Nat) (bounded : ∀ a ∈ xs, a < 2^18)
    (safe : OrderedFree xs) : Free (xs.map rowOfMask).toFinset := by
  induction xs with
  | nil => simp [Free]
  | cons a xs ih =>
    have ltA := bounded a (List.mem_cons_self ..)
    have ltXs : ∀ m ∈ xs, m < 2^18 := fun m hm => bounded m (List.mem_cons_of_mem a hm)
    have tail := ih ltXs safe.2
    simp only [List.map_cons, List.toFinset_cons]
    by_cases present : rowOfMask a ∈ (xs.map rowOfMask).toFinset
    · simpa only [Finset.insert_eq_of_mem present] using tail
    · apply (insert_free _ _ tail present).mpr
      rintro ⟨B,hB,C,hC,bc,bad⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
      rcases either_order safe.1 hb hc (fun eq => bc (congrArg rowOfMask eq)) with ok|ok
      · exact acceptable_excludes ltA (ltXs b hb) ok (cycle _ _ _ (cycle _ _ _ bad))
      · exact acceptable_excludes ltA (ltXs c hc) ok (cycle _ _ _ (cycle _ _ _ (swap_first _ _ _ bad)))

def lowerFamily54 : Finset (Row (Fin 18)) := (rows.map rowOfMask).toFinset

set_option maxRecDepth 10000 in
private theorem member_card_check : rows.all (fun m => decide ((rowOfMask m).card = 4)) = true := by decide

set_option maxRecDepth 10000 in
private theorem family_size_check : lowerFamily54.card = 54 := by decide

/-- The 54 explicit four-sets on eighteen points form an ordinary sunflower-free family. -/
theorem exists_family54 : ∃ F : Finset (Finset (Fin 18)), Uniform F ∧ Free F ∧ F.card = 54 := by
  refine ⟨lowerFamily54, ?_, ?_, family_size_check⟩
  · intro R hR
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hR)
    exact of_decide_eq_true (List.all_eq_true.mp member_card_check m hm)
  · apply decode_free rows _ supplied_family.2.2.2
    intro m hm
    have h := supplied_family.2.2.1 m hm
    simp [fourUniform] at h
    exact h.1

#print axioms exists_family54
end FourSetEndpoint
