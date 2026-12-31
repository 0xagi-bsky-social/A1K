import Std
namespace Noema8
variable {W A : Type}
def common (ok : W → A → Bool) (s : List W) (menu : List A) :=
  menu.filter fun a => s.all fun w => ok w a

inductive Reply (α : Type) where
 | conflict
 | need
 | commit (a : α)
def answer (ok : W → A → Bool) (s : List W) (menu : List A) : Reply A :=
 if s.isEmpty then .conflict else
 match common ok s menu with
 | [] => .need
 | a :: _ => .commit a

theorem mem (ok : W → A → Bool) (s : List W) (m : List A) (a : A) :
 a ∈ common ok s m ↔ a ∈ m ∧ ∀ w ∈ s, ok w a = true := by
 simp [common]

theorem release_sound (ok : W → A → Bool) (s : List W) (m : List A) (a : A)
 (h : answer ok s m = .commit a) : s ≠ [] ∧ a ∈ m ∧ ∀ w ∈ s, ok w a = true := by
 cases s with
 | nil => simp [answer] at h
 | cons w ws =>
  refine ⟨by simp, (mem _ _ _ _).mp ?_⟩
  cases e : common ok (w::ws) m with
  | nil => simp [answer,e] at h
  | cons b bs =>
    have eq : b = a := by simpa [answer,e] using h
    simp [eq]
theorem blocked (ok : W → A → Bool) (s : List W) (m : List A) :
 answer ok s m = .need ↔ s ≠ [] ∧ ¬ ∃ a ∈ m, ∀ w ∈ s, ok w a = true := by
 have aux : (∃ a ∈ m, ∀ w ∈ s, ok w a = true) ↔ (∃ a, a ∈ common ok s m) := by
  exact exists_congr fun a => (mem ok s m a).symm
 rw [aux]
 cases s with
 | nil => simp [answer]
 | cons w ws =>
  cases e : common ok (w::ws) m with
  | nil => simp [answer,e]
  | cons a rest => simp [answer,e]

theorem refine_common (ok : W → A → Bool) (s t : List W) (m : List A)
 (sub : ∀ w ∈ t, w ∈ s) (a : A) (h : a ∈ common ok s m) : a ∈ common ok t m := by
 obtain ⟨ha,h⟩ := (mem _ _ _ _).mp h
 exact (mem _ _ _ _).mpr ⟨ha,fun w hw => h w (sub w hw)⟩

theorem compose {B C : Type} (R : W → A → Prop) (S : W → B → Prop) (T : W → C → Prop)
 (f : B → A) (g : C → B)
 (h : ∀ w b, S w b → R w (f b)) (j : ∀ w c, T w c → S w (g c)) :
 ∀ w c, T w c → R w (f (g c)) := fun w c hc => h w _ (j w c hc)

theorem radix (q t d : Nat) (h : t < d) :
 (t + d * q) / d = q ∧ (t + d * q) % d = t := by
 have hd : 0 < d := by omega
 rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
 simp
theorem weak (x y d : Int) (i j : Nat) (h : i < j) (hd : 0 < d) :
 (0 ≤ y-x) ↔ (x/d < y/d ∨ (x/d=y/d ∧ (x<y ∨ (x=y ∧ i<j)))) := by
 have ha : x ≤ y → x/d ≤ y/d := Int.ediv_le_ediv hd
 have hb : y ≤ x → y/d ≤ x/d := Int.ediv_le_ediv hd
 omega
theorem aligned (x y d : Int) (hd : 0 < d) :
 -(d-1) ≤ (y-x) - (y/d-x/d)*d ∧ (y-x) - (y/d-x/d)*d ≤ d-1 := by
 have a := Int.emod_nonneg x (by omega : d ≠ 0)
 have b := Int.emod_nonneg y (by omega : d ≠ 0)
 have c := Int.emod_lt_of_pos x hd
 have e := Int.emod_lt_of_pos y hd
 have ax := Int.emod_add_mul_ediv x d
 have ay := Int.emod_add_mul_ediv y d
 rw [Int.mul_comm (y/d-x/d), Int.mul_sub]
 omega
#print axioms release_sound
#print axioms blocked
#print axioms refine_common
#print axioms compose
#print axioms radix
#print axioms weak
#print axioms aligned
end Noema8
