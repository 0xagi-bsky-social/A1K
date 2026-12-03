import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

namespace FourSetShore

variable {α : Type*} [DecidableEq α]

def nbr (F : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  F.filter (fun B => Disjoint A B)

theorem same_neighbors (F H : Finset (Finset α)) (Z : Finset α)
    (inside : H ⊆ F) (cap : (nbr F Z).card ≤ H.card) :
    (∀ h ∈ H, Disjoint Z h) ↔ nbr F Z = H := by
  constructor
  · intro misses
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le _ cap
    intro h hh
    exact Finset.mem_filter.mpr ⟨inside hh, misses h hh⟩
  · intro equal h hh
    rw [← equal] at hh
    exact (Finset.mem_filter.mp hh).2

theorem empty_trace_bound (F : Finset (Finset α)) (board occupied : Finset α)
    (cover : ∀ A ∈ F, A ⊆ board) (rank : ℕ) (uniform : ∀ A ∈ F, A.card = rank) :
    (F.filter (fun A => Disjoint A occupied)).card ≤ (board \ occupied).card.choose rank := by
  calc
    _ ≤ ((board \ occupied).powersetCard rank).card := by
      apply Finset.card_le_card
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hF,hd⟩
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, uniform A hF⟩
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨cover A hF hp, Finset.disjoint_left.mp hd hp⟩
    _ = _ := Finset.card_powersetCard _ _

#print axioms same_neighbors
#print axioms empty_trace_bound
end FourSetShore
