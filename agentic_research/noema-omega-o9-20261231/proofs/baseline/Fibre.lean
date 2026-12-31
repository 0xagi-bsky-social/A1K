import Std
namespace PeerO8
variable {Run View Word Out : Type}

def Sound (view : Run → View) (word : Run → Word) (allowed : Run → Out → Prop) :=
  ∃ decode : View → Word → Out, ∀ r, allowed r (decode (view r) (word r))

theorem fibre (view : Run → View) (word : Run → Word)
    (allowed : Run → Out → Prop) [Nonempty Out] :
    Sound view word allowed ↔
    ∀ v m, (∃ r, view r = v ∧ word r = m) →
        ∃ y, ∀ r, view r = v → word r = m → allowed r y := by
  constructor
  · rintro ⟨d,hd⟩ v m _
    refine ⟨d v m, ?_⟩
    rintro r rfl rfl
    exact hd r
  · intro ok
    have all : ∀ v m, ∃ y, ∀ r, view r = v → word r = m → allowed r y := by
      intro v m
      by_cases h : ∃ r, view r = v ∧ word r = m
      · exact ok v m h
      · refine ⟨Classical.choice (inferInstance : Nonempty Out), ?_⟩
        intro r hv hm
        exact (h ⟨r,hv,hm⟩).elim
    exact ⟨fun v m => Classical.choose (all v m),
      fun r => Classical.choose_spec (all (view r) (word r)) r rfl rfl⟩

theorem pairwise_fails :
    (∀ x y : Fin 3, ∃ z : Fin 3, x ≠ z ∧ y ≠ z) ∧
    ¬ Sound (fun _ : Fin 3 => ()) (fun _ => ()) (fun x z : Fin 3 => x ≠ z) := by
  constructor
  · decide
  · rintro ⟨d,hd⟩
    exact hd (d () ()) rfl
#print axioms PeerO8.fibre
#print axioms PeerO8.pairwise_fails
end PeerO8
