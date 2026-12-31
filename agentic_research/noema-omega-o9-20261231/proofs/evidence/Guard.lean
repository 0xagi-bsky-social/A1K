import Std
namespace O9
variable {W Y A : Type}
def Common (ok : W → A → Prop) (seen : W → Y → Prop) (y : Y) (a : A) : Prop :=
 (∃ w, seen w y) ∧ ∀ w, seen w y → ok w a

theorem sound (ok : W → A → Prop) (seen : W → Y → Prop)
 (truth : W) (y : Y) (a : A) (incl : seen truth y) (release : Common ok seen y a) :
 ok truth a := release.2 truth incl

theorem obstruction (ok : W → A → Prop) (seen : W → Y → Prop)
 (y : Y) (w v : W) (p : seen w y) (q : seen v y)
 (separate : ∀ a, ok w a → ¬ ok v a) : ¬ ∃ a, Common ok seen y a := by
 rintro ⟨a,_,h⟩
 exact separate a (h w p) (h v q)

theorem complete (ok : W → A → Prop) (seen : W → Y → Prop) (f : Y → A)
 (valid : ∀ w y, seen w y → ok w (f y)) (y : Y) (nonempty : ∃ w, seen w y) :
 Common ok seen y (f y) := ⟨nonempty,fun w h => valid w y h⟩

def Shifted (live : List Nat) (truth : Nat → Nat) (read : Nat → Nat) (d : Nat) :=
 ∀ j ∈ live, read j = (truth j + d) % 3

theorem ternary (x b d : Nat) (_hx : x < 3) (hb : b < 3) (hd : d < 3)
 (same : (x + d) % 3 = (x + b) % 3) : d = b := by omega

-- A trusted reading of one genuine coordinate rules out false offsets.
theorem oneRead (live : List Nat) (x v y : Nat → Nat) (i d b : Nat)
 (hi : i ∈ live) (hx : ∀ j, x j < 3) (hv : ∀ j, v j < 3) (hd : d < 3) (hb : b < 3)
 (w : Shifted live x y d) (u : Shifted live v y b) (reference : v i = x i) :
 d = b ∧ ∀ j ∈ live, v j = x j := by
 have h := (w i hi).symm.trans (u i hi)
 rw [reference] at h
 have db := ternary (x i) b d (hx i) hb hd h
 refine ⟨db,?_⟩
 intro j hj
 have t := (u j hj).symm.trans (w j hj)
 have r := hv j
 have s := hx j
 omega

theorem paidSet (live : List Nat) (x v y : Nat → Nat) (i d : Nat)
 (hi : i ∈ live) (hx : ∀ j, x j < 3) (hv : ∀ j, v j < 3) (hd : d < 3)
 (w : Shifted live x y d) :
 (v i = x i ∧ ∃ b, b < 3 ∧ Shifted live v y b) ↔ ∀ j ∈ live, v j = x j := by
 constructor
 · rintro ⟨eq, b, hb, u⟩
   exact (oneRead live x v y i d b hi hx hv hd hb w u eq).2
 · intro h
   refine ⟨h i hi,d,hd,?_⟩
   intro j hj
   rw [h j hj]
   exact w j hj

theorem sharedFailure : Shifted [0,1] (fun _ => 0) (fun _ => 1) 1 ∧
 Shifted [0,1] (fun _ => 1) (fun _ => 1) 0 :=
 ⟨fun _ _ => rfl,fun _ _ => rfl⟩
#print axioms sound
#print axioms obstruction
#print axioms complete
#print axioms ternary
#print axioms oneRead
#print axioms paidSet
#print axioms sharedFailure
end O9
