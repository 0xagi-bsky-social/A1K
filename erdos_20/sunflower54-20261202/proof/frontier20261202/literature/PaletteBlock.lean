import Mathlib.Data.Finset.Card

namespace SunflowerPalette

variable {α : Type*} [DecidableEq α]

/-- Every choice from the two palettes fails to form a sunflower in the color coordinates. -/
def Blocks (U V C : Finset α) : Prop :=
  ∀ a ∈ U, ∀ b ∈ V, (a = b → a ∉ C) ∧ (a ≠ b → a ∈ C ∨ b ∈ C)

private theorem other (U : Finset α) (n : U.card = 2) (x : α) :
    ∃ a ∈ U, a ≠ x := by
  classical
  by_contra! h
  have hsub : U ⊆ {x} := by
    intro a ha
    simpa using h a ha
  have hsmall : U.card ≤ 1 := by simpa using Finset.card_le_card hsub
  omega

/-- Once one chosen color must be absent, the only possible blocker is one fixed pair. -/
theorem fixed_color_blocker (U V : Finset α) (hu : U.card = 2) (hv : V.card = 2)
    (x : α) (hx : x ∈ U) :
    ∃ Q : Finset α, Q.card = 2 ∧
      ∀ C : Finset α, C.card ≤ 2 → x ∉ C → Blocks U V C → C = Q := by
  classical
  by_cases hV : x ∈ V
  · obtain ⟨a, ha, hax⟩ := other U hu x
    obtain ⟨b, hb, hbx⟩ := other V hv x
    by_cases hab : a = b
    · refine ⟨V, hv, ?_⟩
      intro C _ hxc h
      have hac := ((h a ha x hV).2 hax).resolve_right hxc
      exact False.elim ((h a ha b hb).1 hab hac)
    · refine ⟨{a,b}, by simp [hab], ?_⟩
      intro C hcard hxc h
      have hac := ((h a ha x hV).2 hax).resolve_right hxc
      have hbc := ((h x hx b hb).2 (Ne.symm hbx)).resolve_left hxc
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hac
        · exact hbc
      · simpa [hab] using hcard
  · refine ⟨V, hv, ?_⟩
    intro C hcard hxc h
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      have hxb : x ≠ b := fun e => hV (e ▸ hb)
      exact ((h x hx b hb).2 hxb).resolve_left hxc
    · simpa [hv] using hcard

end SunflowerPalette

#print axioms SunflowerPalette.fixed_color_blocker
