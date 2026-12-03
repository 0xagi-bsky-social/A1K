import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

namespace FourSetEndpoint

variable {α : Type*} [DecidableEq α]
abbrev Row (α : Type*) := Finset α

def Delta (A B C : Row α) : Prop :=
  A ∩ B = A ∩ C ∧ A ∩ C = B ∩ C

def Free (F : Finset (Row α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C → ¬ Delta A B C

def Uniform (F : Finset (Row α)) : Prop := ∀ A ∈ F, A.card = 4

def Blocked (F : Finset (Row α)) (X : Row α) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ Delta A B X

def Upper55 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Finset (Row α), Uniform F → Free F → F.card ≤ 55

theorem swap_first (A B C : Row α) : Delta A B C → Delta B A C := by
  simp only [Delta, Finset.inter_comm B A]
  intro h
  exact ⟨h.1.trans h.2, h.2.symm⟩

theorem cycle (A B C : Row α) : Delta A B C → Delta B C A := by
  simp only [Delta, Finset.inter_comm B A, Finset.inter_comm C A]
  intro h
  exact ⟨(h.1.trans h.2).symm, h.1⟩

theorem insert_free (F : Finset (Row α)) (X : Row α) (hF : Free F)
    (outside : X ∉ F) : Free (insert X F) ↔ ¬ Blocked F X := by
  constructor
  · rintro good ⟨A,hA,B,hB,ne,bad⟩
    exact good A (Finset.mem_insert_of_mem hA) B (Finset.mem_insert_of_mem hB)
      X (Finset.mem_insert_self ..) ne (fun e => outside (e ▸ hA))
      (fun e => outside (e ▸ hB)) bad
  · intro safe A hA B hB C hC ab ac bc bad
    rcases Finset.mem_insert.mp hA with rfl|aF
    · rcases Finset.mem_insert.mp hB with rfl|bF
      · exact ab rfl
      rcases Finset.mem_insert.mp hC with rfl|cF
      · exact ac rfl
      exact safe ⟨B,bF,C,cF,bc,cycle _ _ _ bad⟩
    rcases Finset.mem_insert.mp hB with rfl|bF
    · rcases Finset.mem_insert.mp hC with rfl|cF
      · exact bc rfl
      exact safe ⟨C,cF,A,aF,Ne.symm ac,cycle _ _ _ (cycle _ _ _ bad)⟩
    rcases Finset.mem_insert.mp hC with rfl|cF
    · exact safe ⟨A,aF,B,bF,ab,bad⟩
    exact hF A aF B bF C cF ab ac bc bad

theorem outside_blocked (upper : Upper55 α) (F : Finset (Row α)) (size : F.card = 55)
    (uniform : Uniform F) (free : Free F) (X : Row α) (rank : X.card = 4)
    (outside : X ∉ F) : Blocked F X := by
  classical
  by_contra safe
  have uniform' : Uniform (insert X F) := by
    intro A h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact rank
    · exact uniform A h
  have bound := upper (insert X F) uniform' ((insert_free F X free outside).mpr safe)
  rw [Finset.card_insert_of_notMem outside, size] at bound
  omega

/-- Two individually addable four-sets at size 54 must be blocked by one old member together. -/
theorem competing_extensions (upper : Upper55 α) (F : Finset (Row α))
    (size : F.card = 54) (uniform : Uniform F) (free : Free F)
    (X Y : Row α) (rankX : X.card = 4) (rankY : Y.card = 4)
    (outX : X ∉ F) (outY : Y ∉ F) (different : X ≠ Y)
    (canX : ¬ Blocked F X) (canY : ¬ Blocked F Y) : ∃ R ∈ F, Delta X R Y := by
  classical
  have uniform' : Uniform (insert X F) := by
    intro R h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact rankX
    · exact uniform R h
  have size' : (insert X F).card = 55 := by simp [outX,size]
  have outY' : Y ∉ insert X F := by simp [outY, Ne.symm different]
  obtain ⟨A,hA,B,hB,ab,bad⟩ := outside_blocked upper _ size' uniform'
    ((insert_free F X free outX).mpr canX) Y rankY outY'
  rcases Finset.mem_insert.mp hA with rfl|aF
  · rcases Finset.mem_insert.mp hB with rfl|bF
    · exact False.elim (ab rfl)
    · exact ⟨B,bF,bad⟩
  rcases Finset.mem_insert.mp hB with rfl|bF
  · exact ⟨A,aF,swap_first _ _ _ bad⟩
  exact False.elim (canY ⟨A,aF,B,bF,ab,bad⟩)

#print axioms insert_free
#print axioms outside_blocked
#print axioms competing_extensions
end FourSetEndpoint
