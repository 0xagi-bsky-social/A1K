import Extension
import FullShore

namespace FourSetEndpoint

variable {α : Type*} [DecidableEq α]

def HasNineteen (F : Finset (Row α)) : Prop :=
  ∃ A ∈ F, (FourSetShore.nbr F A).card = 19

def No55 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Finset (Row α), Uniform F → Free F → F.card ≠ 55

def AtMost54 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Finset (Row α), Uniform F → Free F → F.card ≤ 54

theorem size55_iff_upper54 : No55 α ↔ AtMost54 α := by
  constructor
  · intro h F hu hf
    by_contra large
    obtain ⟨G,sub,card⟩ := Finset.exists_subset_card_eq (s := F) (n := 55) (by omega)
    exact h G (fun A a => hu A (sub a))
      (fun A a B b C c ab ac bc => hf A (sub a) B (sub b) C (sub c) ab ac bc) card
  · intro h F hu hf
    have bound := h F hu hf
    omega

theorem upper54_of_shore_bounds
    (required : ∀ F : Finset (Row α), Uniform F → Free F → F.card = 55 → HasNineteen F)
    (excluded : ∀ F : Finset (Row α), Uniform F → Free F → F.card = 55 → ¬ HasNineteen F) :
    AtMost54 α := by
  apply size55_iff_upper54.mp
  intro F hu hf hsize
  exact excluded F hu hf hsize (required F hu hf hsize)

#print axioms size55_iff_upper54
#print axioms upper54_of_shore_bounds
end FourSetEndpoint
